import OMAStatements.S_arxiv_2509_23989

open OMA.S_arxiv_2509_23989

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_23989.main := by
  first
   | decide
   | (norm_num [OMA.S_arxiv_2509_23989.Point,OMA.S_arxiv_2509_23989.Gradient,OMA.S_arxiv_2509_23989.BoundedLipschitzDomain,OMA.S_arxiv_2509_23989.SmoothTest,OMA.S_arxiv_2509_23989.coordinateDerivative,OMA.S_arxiv_2509_23989.HasWeakGradient,OMA.S_arxiv_2509_23989.HasConstantTrace,OMA.S_arxiv_2509_23989.HasSchifferEigenfunction]; done)
   | (simp only [OMA.S_arxiv_2509_23989.Point,OMA.S_arxiv_2509_23989.Gradient,OMA.S_arxiv_2509_23989.BoundedLipschitzDomain,OMA.S_arxiv_2509_23989.SmoothTest,OMA.S_arxiv_2509_23989.coordinateDerivative,OMA.S_arxiv_2509_23989.HasWeakGradient,OMA.S_arxiv_2509_23989.HasConstantTrace,OMA.S_arxiv_2509_23989.HasSchifferEigenfunction]; done)
   | (simp [OMA.S_arxiv_2509_23989.Point,OMA.S_arxiv_2509_23989.Gradient,OMA.S_arxiv_2509_23989.BoundedLipschitzDomain,OMA.S_arxiv_2509_23989.SmoothTest,OMA.S_arxiv_2509_23989.coordinateDerivative,OMA.S_arxiv_2509_23989.HasWeakGradient,OMA.S_arxiv_2509_23989.HasConstantTrace,OMA.S_arxiv_2509_23989.HasSchifferEigenfunction]; done)
   | (omega)
   | (norm_num; done)
   | (simp; done)
