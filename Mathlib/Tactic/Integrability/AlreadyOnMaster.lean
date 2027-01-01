-- TODO: delete this file once we rebase on master
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public section

open MeasureTheory

attribute [fun_prop] IntegrableOn LocallyIntegrable

attribute [fun_prop] integrableOn_const IntegrableOn.fun_add IntegrableOn.fun_sub IntegrableOn.fun_neg
  IntegrableOn.continuousOn_mul Integrable.integrableOn Continuous.integrableOn_Icc
  Continuous.integrableOn_Ioc Continuous.integrableOn_uIcc Continuous.integrableOn_uIoc

attribute [to_fun (attr := fun_prop)] LocallyIntegrable.add LocallyIntegrable.sub
  LocallyIntegrable.neg LocallyIntegrable.smul

attribute [fun_prop] locallyIntegrable_const locallyIntegrable_finsetSum
  Continuous.locallyIntegrable Integrable.locallyIntegrable LocallyIntegrable.integrableOn_isCompact
  LocallyIntegrable.indicator Integrable.indicator IntegrableOn.indicator
  Integrable.re Integrable.im

end
