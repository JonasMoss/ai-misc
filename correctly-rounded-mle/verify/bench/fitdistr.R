# The usual R fits on samples given one per line as "model hex hex ...".
# args: input file, then "fitdistr" (MASS::fitdistr) or "nlm" (stats::nlm on
# the negative log-likelihood). Gamma starts where fitdistr does, at
# m^2/var(x) and m/var(x); Beta, which needs a start, at the method of
# moments. Prints the two estimates in hex, NaN on error.
args <- commandArgs(TRUE)
for (ln in readLines(args[1])) {
  p <- strsplit(ln, " ")[[1]]
  x <- as.numeric(p[-1])
  m <- mean(x)
  start <- if (p[1] == "gamma") c(shape = m^2 / var(x), rate = m / var(x)) else {
    k <- m * (1 - m) / mean((x - m)^2) - 1
    c(shape1 = m * k, shape2 = (1 - m) * k)
  }
  nll <- if (p[1] == "gamma") function(q) -sum(dgamma(x, q[1], q[2], log = TRUE))
         else function(q) -sum(dbeta(x, q[1], q[2], log = TRUE))
  est <- tryCatch(suppressWarnings(
    if (args[2] == "nlm") nlm(nll, start)$estimate
    else if (p[1] == "gamma") MASS::fitdistr(x, "gamma")$estimate
    else MASS::fitdistr(x, "beta", start = as.list(start))$estimate),
    error = function(e) c(NaN, NaN))
  cat(sprintf("%a", est[1]), sprintf("%a", est[2]), "\n")
}
