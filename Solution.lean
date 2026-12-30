module

public import FinishCertificate
public import MixedCertificate

/-! Both results follow from the checked, pointwise specifications. -/

public section

namespace KempePalomar
universe u v

theorem reconstruction : HexagonSpec.Statement.{u,v} :=
  Hexagon.certificate.{u,v}

theorem cliqueCriterion : HexagonSpec.MixedStatement.{u,v} :=
  Hexagon.certificate_7_1.{u,v}

end KempePalomar
