#ifndef CR_MLE_H
#define CR_MLE_H
#ifdef _WIN32
#define CR_API __declspec(dllexport)
#else
#define CR_API
#endif
/* Positive finite input. IEEE binary32, round to nearest, gradual underflow. */
CR_API float cr_gamma_shape_f32(float d);
#endif
