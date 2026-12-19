#ifndef CR_HOOKS_H
#define CR_HOOKS_H
/* Test builds only; product builds define neither macro.
   CR_REFERENCE skips every binary64 shortcut (filter and binary64-output
   prediction), so that only the directed MPFR search decides.
   CR_INJECT_TIES also replaces every nearest decision by the faithful
   answer of the last pass, to exercise that code and its callers. */
#if defined(CR_INJECT_TIES) && !defined(CR_REFERENCE)
#define CR_REFERENCE
#endif
#endif
