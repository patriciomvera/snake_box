import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit112466
namespace Cert112466
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert112466
namespace Q7.Orbit112466
open Cert112466
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s35804 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 1153049059767681072) (lf 90117)) (node (lf 12416524453) (lf 1144039658134208517) (lf 12416524453) (lf 12416524453)) (node (lf 1794251) (lf 9371981937213971415130) (lf 1794251) (lf 1794251)) (node (lf 13355938164704931299370) (lf 6789122473134578204686) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1646725) (lf 3391859) (lf 1153040265822011472) (lf 1646725)) (node (lf 1974449) (lf 9371927869829187059758) (lf 1974449) (lf 1974449)) (node (lf 122610110882003) (lf 1022435872601735188) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 999887088138846228) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 981883683739484212) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 1080966172667134010) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321755) (lf 140754334040102) (lf 6510321755) (lf 6510321755)) (node (lf 9445854497302812360888) (lf 1153030366324899862) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812127759) (lf 126450682986501) (lf 1812127759) (lf 1812127759)) (node (lf 1597507) (lf 1080989262411497550) (lf 1597507) (lf 1597507)) (node (lf 134705812644005) (lf 140753059471464) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227925) (lf 7969849211738563002400) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597573) (lf 3424599) (lf 972881979022753852) (lf 1597573)) (node (lf 11879669925) (lf 1144046255204073479) (lf 11879669925) (lf 11879669925)) (node (lf 12322920481182758518798) (lf 9150666049822886068324) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523751535) (lf 7010591488410552565774) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624369291) (lf 3441021) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 8264979113515059462196) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 140752723296278) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131061) (lf 999917874464882708) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429659287) (lf 1144013270325116980) (lf 14429659287) (lf 14429659287)) (node (lf 34638710399003) (lf 9150548933142830039098) (lf 34638710399003) (lf 34638710399003)) (node (lf 139653010940118) (lf 140754334187576) (lf 139653010940118) (lf 139653010940118)) (node (lf 1720444884563640382) (lf 7969714100451206758426) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1843361) (lf 1035945568885194759) (lf 1843361) (lf 1843361)) (node (lf 13490495683) (lf 1035947767908483156) (lf 13490495683) (lf 13490495683)) (node (lf 131407143297191) (lf 855771894291628044) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 8560262115688654241824) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1220741) (lf 3318163) (lf 17181687868) (lf 1220741)) (node (lf 91277957943850287122169870) (lf 8264979110216524578862) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353737) (lf 124808529051660) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 8560145012202737745934) (lf 1974385) (lf 1974385))) (node (node (lf 95667109314694) (lf 119855827861509) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322458773) (lf 1080962874132299828) (lf 134702322458773) (lf 134702322458773)) (node (lf 103971162662587912732344344) (lf 1022407286104293408) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114800375) (lf 7010483406417541988374) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393367) (lf 1035930177937129530) (lf 12416393367) (lf 12416393367)) (node (lf 173726931304500) (lf 9371972912422530613306) (lf 173726931304500) (lf 173726931304500)) (node (lf 141302345490649) (lf 138003609010238) (lf 141302345490649) (lf 141302345490649)) (node (lf 17249067257) (lf 999903581216161818) (lf 17249067257) (lf 17249067257))) (node (node (lf 12148088997) (lf 1035947767908483077) (lf 12148088997) (lf 12148088997)) (node (lf 8486466154191170060422) (lf 1117024657037197396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 140751447654412) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211569) (lf 999895885439959078) (lf 3211569) (lf 3211569)))) (node (node (node (lf 139269) (lf 3506535) (lf 140752388079678) (lf 139269)) (node (lf 8781442908838841073806) (lf 981880382318870574) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076869) (lf 138003608616974) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011328954544) (lf 1153042460416114702) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14027071633) (lf 1035923580733145134) (lf 14027071633) (lf 14027071633)) (node (lf 12819161239) (lf 8486529193584326639668) (lf 12819161239) (lf 12819161239)) (node (lf 1558296054712647754) (lf 90166597746724) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 13872496542763149099064) (lf 855766396733718550) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805797013) (lf 125353386082382) (lf 10805797013) (lf 10805797013)) (node (lf 12819308721) (lf 1035945568885194830) (lf 12819308721) (lf 12819308721)) (node (lf 9445746397716005126304) (lf 1022435876628267088) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178761) (lf 1153012774809681952) (lf 3178761) (lf 3178761))) (node (node (lf 1384489) (lf 1035951068658057312) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 9150621006130030886998) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063176) (lf 7010438366023221690382) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522875) (lf 8560118009296671146032) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286727) (lf 3440975) (lf 999903583229427768) (lf 286727)) (node (lf 15637881001) (lf 1080990361923141637) (lf 15637881001) (lf 15637881001)) (node (lf 14832722117) (lf 8486529217773582450784) (lf 14832722117) (lf 14832722117)) (node (lf 1958059) (lf 7969714093854136991758) (lf 1958059) (lf 1958059))) (node (node (lf 1384601) (lf 3252619) (lf 140752388227152) (lf 1384601)) (node (lf 1466419) (lf 9371954891426951331886) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1022401787874983958) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 7969786154746709934100) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 1008905279020367879) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622837) (lf 981886979388637242) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 1022431476434206768) (lf 15101305051) (lf 15101305051)) (node (lf 9445854496202495295672) (lf 1153035863883120662) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1288063580436119574) (lf 131950455947348) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 14161584323) (lf 1117019159478976590) (lf 14161584323) (lf 14161584323)) (node (lf 1099005867797004452) (lf 882783596853706764) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162391) (lf 1153025968949411872) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3211609) (lf 140750239547452) (lf 1597575)) (node (lf 1392804) (lf 1144050653854679160) (lf 1392804) (lf 1392804)) (node (lf 62127843434569) (lf 9372026979807314968678) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 855761998687207438) (lf 7449927759) (lf 7449927759))) (node (node (lf 147335430619140) (lf 3359103) (lf 147335430619140) (lf 147335430619140)) (node (lf 29140480991253) (lf 9371783757939645825076) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 1022408385213284378) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564565) (lf 1153049057888632852) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910037) (lf 102263507550266) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455803985946) (lf 8486484160886587736122) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332555800609) (lf 108858295500860) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304358953183) (lf 999890387076431898) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3422855203) (lf 1080981567373705302) (lf 3422855203) (lf 3422855203)) (node (lf 1630279) (lf 1026943867054456916) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 140748226035724) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162407) (lf 1044957170078908448) (lf 3162407) (lf 3162407)))) (node (node (node (lf 122887) (lf 3473761) (lf 999907981678657598) (lf 122887)) (node (lf 97318524510351) (lf 9150422825756193669166) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 16846143500) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 7674737325460087685134) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473615) (lf 810743599364210734) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 8855401024664405458996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930391) (lf 87967574491168) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783975) (lf 999887088273063958) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 1116994971229945914) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 9150666026733141884986) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490593) (lf 1022431477776384068) (lf 141302345490593) (lf 141302345490593)) (node (lf 141303956250849) (lf 1153035864151556122) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1368103) (lf 1080983766396960858) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 8486484176279750525014) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 122060555386892) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522869) (lf 1153022670817132582) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335889) (lf 3359083) (lf 1153042464039993412) (lf 335889)) (node (lf 1450033) (lf 1116988373153251374) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 1022401787740766228) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958515) (lf 5903633724897170210836) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 1080959575597105159) (lf 1812111379) (lf 1812111379)) (node (lf 855785096216887446) (lf 8855473082258443518004) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1558295504352788506) (lf 1022431475628900388) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 136905775456441) (lf 140747555176470) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10738679956) (lf 131950455947342) (lf 10738679956) (lf 10738679956)) (node (lf 17248542897) (lf 1008926169741606990) (lf 17248542897) (lf 17248542897)) (node (lf 811075) (lf 140752723771472) (lf 811075) (lf 811075)) (node (lf 3293449) (lf 7010591498306157215776) (lf 3293449) (lf 3293449))) (node (node (lf 7046766631) (lf 1144037459580928096) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 9372062999808240975958) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 999881590177972238) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3547567) (lf 999903582692556848) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 1153035866164822072) (lf 548875)) (node (lf 1400995) (lf 1117019160351539302) (lf 1400995) (lf 1400995)) (node (lf 14765654218) (lf 8855473106447699329120) (lf 14765654218) (lf 14765654218)) (node (lf 2056363) (lf 1153009475066789902) (lf 2056363) (lf 2056363))) (node (node (lf 1138699) (lf 3449251) (lf 1044957173837004888) (lf 1138699)) (node (lf 1482931) (lf 9371972905825460846638) (lf 1482931) (lf 1482931)) (node (lf 122609976631447) (lf 82470016352278) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 972858889278554132) (lf 1859795) (lf 1859795))) (node (node (lf 10268876947) (lf 1035926879268028468) (lf 10268876947) (lf 10268876947)) (node (lf 16711622825) (lf 1080966172667183162) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195735) (lf 101161714024504) (lf 123710025195735) (lf 123710025195735)) (node (lf 7315628093) (lf 1153042460952985622) (lf 7315628093) (lf 7315628093))) (node (node (lf 1318945) (lf 139646903238740) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1144050653250650190) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 720657306387382284) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293463) (lf 8117459193125526880288) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3342681) (lf 990906273405468732) (lf 1335443)) (node (lf 26941189349391) (lf 8486313017503677579310) (lf 26941189349391) (lf 26941189349391)) (node (lf 12396644407632502259728) (lf 124805307432972) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449731119) (lf 1044913185855340558) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863553039) (lf 3473791) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661720085) (lf 1035926877187457076) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 1022425977399590938) (lf 66526963769431) (lf 66526963769431)) (node (lf 136355885383860) (lf 693636810013884438) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 2214797333) (lf 981886982274367546) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 8412724206189379584058) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401323098144) (lf 14898978876) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 140204310257855) (lf 999900282681229338) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1351717) (lf 1144031961552699399) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1144037459110920276) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 122057602236428) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309863) (lf 1153018272636338212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3391845) (lf 999913479236878398) (lf 1171591)) (node (lf 105015240155279) (lf 981880382318821422) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586579) (lf 1022398488803180558) (lf 6107586579) (lf 6107586579)) (node (lf 141303419314385) (lf 1153030365788028942) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5435957261) (lf 95666437783598) (lf 5435957261) (lf 5435957261)) (node (lf 12416606359) (lf 8855419039062914973748) (lf 12416606359) (lf 12416606359)) (node (lf 136904298930329) (lf 1022435873407041568) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023655) (lf 999890386807996438) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 8926167118) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 119852807913550) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474257) (lf 140752723673156) (lf 141302345474257) (lf 141302345474257)) (node (lf 1157564758855909600) (lf 1044957169676255258) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 10847144907794660253702) (lf 1117012563415990362) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436416069) (lf 8412724221582542372950) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 999880490666328078) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 1153030367398641702) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 999917877820325958) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 8412679163596036030510) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726246480931749908) (lf 1022408384810631188) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811091) (lf 1153003977911222292) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 1116988374160179246) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287171734) (lf 9372026952319524274228) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245001371) (lf 91266109374502) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905641238745) (lf 999903580947726358) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14765211796) (lf 139646433083399) (lf 14765211796) (lf 14765211796)) (node (lf 17248493729) (lf 1117012562409111630) (lf 17248493729) (lf 17248493729)) (node (lf 1859779) (lf 140752723837016) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 1153022670414479392) (lf 3244301) (lf 3244301))) (node (node (lf 3825606697) (lf 1035953267681312868) (lf 3825606697) (lf 3825606697)) (node (lf 8560262142083443769540) (lf 9150593986731289870426) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893003) (lf 6493947546356924235790) (lf 893003) (lf 893003)) (node (lf 3260741) (lf 999907980739133488) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 1153042463234687032) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 1144040758250029158) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 9372026976508780085344) (lf 44535523106831) (lf 44535523106831)) (node (lf 925805) (lf 1153012773601722382) (lf 925805) (lf 925805))) (node (node (lf 10403045515) (lf 3219847) (lf 140753059430504) (lf 10403045515)) (node (lf 1532083) (lf 9150666020136072118318) (lf 1532083) (lf 1532083)) (node (lf 135804116066455) (lf 1022435872735952918) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 1153029266679037972) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1080962874132037639) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 8265105217603160948794) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621479638) (lf 1022431476971077688) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 208914457788476) (lf 6493974574551758274586) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1319065) (lf 1008923973335646294) (lf 1319065) (lf 1319065)) (node (lf 11953868501719538221060) (lf 1117010363385823316) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563297027211302) (lf 122055857192972) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 8117504229121800667168) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3473755) (lf 122060286918716) (lf 106501)) (node (lf 25841409253391) (lf 837765193437495342) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948553) (lf 124806381305868) (lf 16174948553) (lf 16174948553)) (node (lf 17114718439) (lf 7674701296663068655630) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723237347941498886) (lf 98965106622469) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 99517816152213) (lf 963869282075836468) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 138003608715290) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147479) (lf 1153006177068728342) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959257) (lf 1008908577555300359) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998013082) (lf 9371954898024021098554) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025212113) (lf 17181925436) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445881521099197104318) (lf 122056125939738) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10773348927599102173188) (lf 1026940568519524357) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 127008023060679) (lf 1144039658134208596) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755017) (lf 140750239547404) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440943) (lf 1153040262869221412) (lf 3440943) (lf 3440943)))) (node (node (node (lf 139271) (lf 3359079) (lf 1153040264614051902) (lf 139271)) (node (lf 105015105872015) (lf 1080959575597367342) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 1022408384407977998) (lf 14698569923) (lf 14698569923)) (node (lf 1153054011731804368) (lf 999917874062229518) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10805715087) (lf 981880385338818606) (lf 10805715087) (lf 10805715087)) (node (lf 12416508055) (lf 8486511179185817124916) (lf 12416508055) (lf 12416508055)) (node (lf 1117012018962432152) (lf 140752723378208) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466164312) (lf 7010591492808599076886) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627467) (lf 119855827861582) (lf 12550627467) (lf 12550627467)) (node (lf 12819325103) (lf 136347495596110) (lf 12819325103) (lf 12819325103)) (node (lf 141302345441441) (lf 138003609075782) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260675) (lf 1153011675298037792) (lf 3260675) (lf 3260675))) (node (node (lf 127005338427555) (lf 1144034161180262490) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 8855464093750886432854) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 5903633721598635327502) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391803) (lf 1153040263003439142) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646727) (lf 3457393) (lf 1044957172629045318) (lf 1646727)) (node (lf 11879702697) (lf 8265123225404600696878) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788998) (lf 124804502355988) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023669) (lf 720657308266528788) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 98965106835508) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119897) (lf 981886979388588090) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224362949183415074970) (lf 1022431475763118118) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141303956185273) (lf 7674737329858134196246) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228128795) (lf 123154228576340) (lf 4228128795) (lf 4228128795)) (node (lf 140750240546976) (lf 1080987063388209230) (lf 140750240546976) (lf 140750240546976)) (node (lf 107598678076773038304280644) (lf 127558584352872) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 990879885126238240) (lf 3162383) (lf 3162383))) (node (node (lf 11879653543) (lf 1080989263955099748) (lf 11879653543) (lf 11879653543)) (node (lf 5302214667) (lf 9150612001129799385178) (lf 5302214667) (lf 5302214667)) (node (lf 909355) (lf 8117261024846317568014) (lf 909355) (lf 909355)) (node (lf 3211591) (lf 1153040263674527792) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 855785088431390776) (lf 286725)) (node (lf 15637749925) (lf 1144039658604183652) (lf 15637749925) (lf 15637749925)) (node (lf 1663115) (lf 9150666044325327929434) (lf 1663115) (lf 1663115)) (node (lf 1958115) (lf 720654009731645454) (lf 1958115) (lf 1958115))) (node (node (lf 1253521) (lf 3424627) (lf 999920077514702928) (lf 1253521)) (node (lf 16174686353) (lf 8412724199592309817390) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 138003608666132) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056439) (lf 1153009475469443092) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 981883680853491719) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515701) (lf 1116994970222968890) (lf 1515701) (lf 1515701)) (node (lf 6241869909) (lf 1022418282294476848) (lf 6241869909) (lf 6241869909)) (node (lf 9445854497302812229816) (lf 7969930271034297679894) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228079639) (lf 126452763508820) (lf 4228079639) (lf 4228079639)) (node (lf 4765294659) (lf 1117018059967332430) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 720654007852449804) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 8117423164328507850784) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138823) (lf 3473751) (lf 990896377800671292) (lf 1138823)) (node (lf 11812552868) (lf 1144046255808168048) (lf 11812552868) (lf 11812552868)) (node (lf 12322920480632667160590) (lf 9372026978707803340900) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211023) (lf 8117396132835138928654) (lf 7584211023) (lf 7584211023))) (node (node (lf 909820593553129611) (lf 3473789) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1482805) (lf 8486340042399976734772) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 140754333909014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958565) (lf 1153040261795479572) (lf 958565) (lf 958565))) (node (node (lf 14429642899) (lf 1144013270459334708) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487963) (lf 9371909862027747311674) (lf 33539064487963) (lf 33539064487963)) (node (lf 139652943790294) (lf 104460248924220) (lf 139652943790294) (lf 139652943790294)) (node (lf 210015244697662) (lf 999887088541499418) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 15100813465) (lf 1035945571099918422) (lf 15100813465) (lf 15100813465)) (node (lf 15369543875) (lf 1080983764853276756) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 882793492458504204) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227941) (lf 1153040262600785952) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 3375457) (lf 140753058463804) (lf 1351813)) (node (lf 91277957943850287122137102) (lf 8412553062806469427246) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132506252353681) (lf 124809065988108) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 1153025967741452302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 123154362793989) (lf 1187857) (lf 1187857)) (node (lf 828761849185206420) (lf 1116991671688134708) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103972048106303450790821912) (lf 1022408385615937568) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712130791) (lf 7674566193072293806102) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877015) (lf 1080966172666970117) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 8855473085556978401338) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 1044959920871243838) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304358904033) (lf 1153025968546758682) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15369314469) (lf 1035947767908483079) (lf 15369314469) (lf 15369314469)) (node (lf 1035945575462789254) (lf 1144046255204073556) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642281) (lf 122060286918668) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 8560081975002093977638) (lf 3244337) (lf 3244337)))) (node (node (node (lf 204805) (lf 3260777) (lf 1153049060707205182) (lf 204805)) (node (lf 8781505959783715651726) (lf 1008901980485746734) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133264076821) (lf 1044959917650018318) (lf 51133264076821) (lf 51133264076821)) (node (lf 974965) (lf 1044957168870948878) (lf 974965) (lf 974965))) (node (node (lf 14027202705) (lf 1035923580867362862) (lf 14027202705) (lf 14027202705)) (node (lf 16577454247) (lf 8855464075059188760628) (lf 16577454247) (lf 16577454247)) (node (lf 1558296054712647706) (lf 124805576097828) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 141303956300009) (lf 936831191234347030) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14832378011) (lf 126450682937349) (lf 14832378011) (lf 14832378011)) (node (lf 12819308705) (lf 1080981565829988430) (lf 12819308705) (lf 12819308705)) (node (lf 9445746396616225063072) (lf 124809469624400) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211529) (lf 999895885037305888) (lf 3211529) (lf 3211529))) (node (node (lf 2751782949) (lf 1080987064931844192) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 9371981935014948159574) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063144) (lf 7674521152677973508110) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244349) (lf 1153022671488221232) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 548871) (lf 3457359) (lf 1153025970560024632) (lf 548871)) (node (lf 1400875) (lf 1080990363332509798) (lf 1400875) (lf 1400875)) (node (lf 14832771269) (lf 8855464099248444571744) (lf 14832771269) (lf 14832771269)) (node (lf 1859787) (lf 8117288046444081840142) (lf 1859787) (lf 1859787))) (node (node (lf 1646745) (lf 3375481) (lf 1153049061915164752) (lf 1646745)) (node (lf 3959857203) (lf 8486529190285791756334) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1022405086409916438) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 8560081965106489327636) (lf 2056419) (lf 2056419))) (node (node (lf 10182981044251920580612) (lf 1008905281637974068) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515689) (lf 1008908577555513402) (lf 1515689) (lf 1515689)) (node (lf 15101305051) (lf 138003608895536) (lf 15101305051) (lf 15101305051)) (node (lf 2089211) (lf 999917874599100438) (lf 2089211) (lf 2089211))) (node (node (lf 1288063580436119566) (lf 136348368306260) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 13624729795) (lf 1144040757645852750) (lf 13624729795) (lf 13624729795)) (node (lf 1044961022799544484) (lf 990869989521211404) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211543) (lf 7305793446681575456800) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3227993) (lf 140750642249788) (lf 1204363)) (node (lf 1441956) (lf 6862999539014284247086) (lf 1441956) (lf 1441956)) (node (lf 62128917192783) (lf 9372063014101892137072) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 936826793187835918) (lf 7449927727) (lf 7449927727))) (node (node (lf 147335631970308) (lf 3383707) (lf 147335631970308) (lf 147335631970308)) (node (lf 33538930286629) (lf 981883680853704756) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106603593) (lf 1022413882771505178) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712114405) (lf 5903651740395191353366) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214797335) (lf 102263641767994) (lf 2214797335) (lf 2214797335)) (node (lf 11584825526706189451290) (lf 8855419042361449857082) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332555735073) (lf 114355853721660) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358887647) (lf 1153012774407028762) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11208532131) (lf 1117010363385823237) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 1035951066443415636) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 140748494503948) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211559) (lf 140752387833888) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3490145) (lf 1153030369009254462) (lf 188423)) (node (lf 105015240155303) (lf 9371783754641110941742) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 127558583386124) (lf 6107603027) (lf 6107603027)) (node (lf 13577312604388730732592) (lf 8117459183229922230286) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957263) (lf 837765197262700590) (lf 5435957263) (lf 5435957263)) (node (lf 1098977826827436180) (lf 9150548929844295155764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043081) (lf 1022424878290599968) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783959) (lf 8560009908611962896406) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 1144016568389681157) (lf 12416458905) (lf 12416458905)) (node (lf 8523341871) (lf 9372026955618059157562) (lf 8523341871) (lf 8523341871)) (node (lf 123709890961617) (lf 1022435875822960708) (lf 123709890961617) (lf 123709890961617)) (node (lf 17249018097) (lf 999917874867535898) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628003282983) (lf 1117012562409111557) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436416071) (lf 8855419057754612645974) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 17181687820) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178809) (lf 140748628918310) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335897) (lf 3391851) (lf 140752388128836) (lf 335897)) (node (lf 62125695688745) (lf 1144009971320127534) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762089264516544363790356) (lf 1022405086275698708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974947) (lf 6789077440436839301140) (lf 974947) (lf 974947))) (node (node (lf 3422724115) (lf 1080959577141149742) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974287270054) (lf 9150620987438333214772) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610379350227) (lf 1044959919126413348) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905775325369) (lf 7674701301061115166742) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120957017735316) (lf 136348368306254) (lf 120957017735316) (lf 120957017735316)) (node (lf 17248542881) (lf 1026940568519524430) (lf 17248542881) (lf 17248542881)) (node (lf 811043) (lf 124809469689944) (lf 811043) (lf 811043)) (node (lf 3326217) (lf 7969822190140798730272) (lf 3326217) (lf 3326217))) (node (node (lf 3288670245) (lf 1144037459715145824) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 8412724223781565628506) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052578913616040) (lf 8559964868217642598414) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178821) (lf 1153025970023153712) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 999917876880801848) (lf 286739)) (node (lf 1532075) (lf 1117019160485757030) (lf 1532075) (lf 1532075)) (node (lf 14765605060) (lf 9150621011627589025888) (lf 14765605060) (lf 14765605060)) (node (lf 1663147) (lf 8560027918612425900046) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 3473785) (lf 140752388292696) (lf 1006739467)) (node (lf 12550840499) (lf 8855473078959908634670) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 1022424877619511318) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 140747420958740) (lf 1859763) (lf 1859763))) (node (node (lf 12147925139) (lf 1035926879402246196) (lf 12147925139) (lf 12147925139)) (node (lf 12416622761) (lf 1116994970223018042) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 124806918275128) (lf 140202833862875) (lf 140202833862875)) (node (lf 208914994790492) (lf 1044957169407819798) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 6509830169) (lf 139647037456468) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 981902372551442516) (lf 1613893) (lf 1613893)) (node (lf 65427854647335) (lf 81367887151116) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359007) (lf 999907979665391648) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3359067) (lf 122059749982268) (lf 1597587)) (node (lf 34637904994343) (lf 8855247898978539700270) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716465226540187664) (lf 137999446966284) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194343) (lf 140747018305550) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239499) (lf 3506559) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025196665124454420) (lf 1080962874132250676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882121) (lf 1022431474957811738) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023543) (lf 7010456384819777716246) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 981886979388424199) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 8486511182484352008250) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401323032608) (lf 16846143548) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 9445881521099734106334) (lf 1153022670011826202) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10773132748219717271556) (lf 1144031962157006934) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98530627489893313900199942) (lf 1035953265466703956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 140749299908620) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326247) (lf 140748494700580) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3424613) (lf 1153035866567475262) (lf 1237127)) (node (lf 131403519221903) (lf 1008901980485697582) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 1022399588314824718) (lf 14698602707) (lf 14698602707)) (node (lf 141303419314353) (lf 999913476015652878) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288604689) (lf 95666572001326) (lf 3288604689) (lf 3288604689)) (node (lf 12819308711) (lf 9150566944242804670516) (lf 12819308711) (lf 12819308711)) (node (lf 1117015867454570696) (lf 124809469231136) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2023639) (lf 1153012774138593302) (lf 2023639) (lf 2023639))) (node (node (lf 6107389979) (lf 9060384846) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 123151745450062) (lf 1564847) (lf 1564847)) (node (lf 141302345474209) (lf 1022431477910601798) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162371) (lf 140752387784730) (lf 3162371) (lf 3162371))) (node (node (lf 10847144907794593103878) (lf 1144034160575987717) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286981) (lf 8855446079352376918102) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915977) (lf 8559955861018387841038) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309881) (lf 999913477626265638) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187975) (lf 3375473) (lf 1153040265150922822) (lf 1187975)) (node (lf 1369155862660448272) (lf 8855401021365870575662) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 102762974726248130400518164) (lf 1022413882368851988) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811059) (lf 1153006176934510612) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1144009971790233646) (lf 10403094675) (lf 10403094675)) (node (lf 1107989973884518550) (lf 9372062981116543303732) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224371956933029675210) (lf 1022421580158320678) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 8560145016600784257046) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14765260948) (lf 139647037456462) (lf 14765260948) (lf 14765260948)) (node (lf 17248428193) (lf 1144034160575987790) (lf 17248428193) (lf 17248428193)) (node (lf 1859747) (lf 140754334449752) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 855771894291857440) (lf 3260685) (lf 3260685))) (node (node (lf 7046832169) (lf 1080989262411497477) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 9371954915616207143002) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 6789095451536813932558) (lf 892971) (lf 892971)) (node (lf 3293509) (lf 1153030368069730352) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 140752388030520) (lf 1138821)) (node (lf 11745452171) (lf 1117024657909678192) (lf 11745452171) (lf 11745452171)) (node (lf 43435743043599) (lf 9372063005305799114848) (lf 43435743043599) (lf 43435743043599)) (node (lf 893029) (lf 8117360104038119899150) (lf 893029) (lf 893029))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 1466531) (lf 9372026949020989390894) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571270) (lf 124809469149206) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 991349) (lf 999907978860085268) (lf 991349) (lf 991349))) (node (node (lf 5838675991) (lf 1116991672560844852) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 8412679170193105797178) (lf 16711622809) (lf 16711622809)) (node (lf 123160269373654) (lf 1022435875017654328) (lf 123160269373654) (lf 123160269373654)) (node (lf 1711431637323710524) (lf 6789122479731647971354) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15100813465) (lf 1026938371710943318) (lf 15100813465) (lf 15100813465)) (node (lf 11953940559313576148996) (lf 1144031961552699476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 140747554865164) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244321) (lf 999913477223612448) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3490139) (lf 140751984590908) (lf 172037)) (node (lf 34637770711055) (lf 837765193840148526) (lf 34637770711055) (lf 34637770711055)) (node (lf 16175079633) (lf 124806918242316) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 7969849201842958352398) (lf 16040911023) (lf 16040911023))) (node (node (lf 783705509597364358) (lf 9060335621) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973625493) (lf 981883680853753908) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 1044959918455324698) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800679) (lf 6493974572352735019030) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 1008908580172857402) (lf 5973155865) (lf 5973155865)) (node (lf 1126002723126591642) (lf 8486529196882861523002) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 141302345490653) (lf 1022424880303865918) (lf 141302345490653) (lf 141302345490653)) (node (lf 9408965512754617893054) (lf 140747823611930) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12148056227) (lf 1026940570734198874) (lf 12148056227) (lf 12148056227)) (node (lf 127008023044291) (lf 1080990361923141716) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 140750642249740) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457327) (lf 1153042461892509732) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204807) (lf 3408231) (lf 999920076306743358) (lf 204807)) (node (lf 131403384938639) (lf 1116988373153202222) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 78071969841166) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731804336) (lf 1153040261392826382) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 11879456911) (lf 1008901983103090734) (lf 11879456911) (lf 11879456911)) (node (lf 16577405079) (lf 8855446060660679245876) (lf 16577405079) (lf 16577405079)) (node (lf 9150593986187843141784) (lf 140754333990944) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466164280) (lf 7969822184643240591382) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698111115) (lf 123151745400837) (lf 14698111115) (lf 14698111115)) (node (lf 17114325179) (lf 139646433132622) (lf 17114325179) (lf 17114325179)) (node (lf 141302345375905) (lf 1044959921408114758) (lf 141302345375905) (lf 141302345375905)) (node (lf 3416479) (lf 6789149504627947126816) (lf 3416479) (lf 3416479))) (node (node (lf 15503515811) (lf 1026943869269082208) (lf 15503515811) (lf 15503515811)) (node (lf 7047159881) (lf 9150611998930776129622) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899561) (lf 6493929531958414721038) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440955) (lf 1153042462026727462) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187973) (lf 3482023) (lf 140752388145222) (lf 1187973)) (node (lf 16174686383) (lf 8412697177994545545262) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713788950) (lf 1022424877485293588) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056437) (lf 7010483405318030360596) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 98964972666932) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423310975000) (lf 1008908577555464250) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9224371956382669815962) (lf 1022435873809694758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956054201) (lf 7969885235038023893014) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214780943) (lf 123154362794068) (lf 2214780943) (lf 2214780943)) (node (lf 140750240481440) (lf 1117015860944044110) (lf 140750240481440) (lf 140750240481440)) (node (lf 107598678076773038304280612) (lf 138004280361064) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 122056528592928) (lf 3244303) (lf 3244303))) (node (node (lf 12416524455) (lf 1117018060839911524) (lf 12416524455) (lf 12416524455)) (node (lf 6107521091) (lf 9371972930014716657754) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 999883789201260558) (lf 811083) (lf 811083)) (node (lf 3227975) (lf 999920075367219248) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 140749836877880) (lf 90119)) (node (lf 12416589993) (lf 1144039658134208519) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 9372026973210245202010) (lf 14698504387) (lf 14698504387)) (node (lf 2056431) (lf 7010483402019495477262) (lf 2056431) (lf 2056431))) (node (node (lf 1384593) (lf 3473779) (lf 1153042464845299792) (lf 1384593)) (node (lf 16174686377) (lf 8855446057362144362542) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 1044959918052671508) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 1153011674492731412) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1008905279020367877) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 1144016568389845050) (lf 12416622761) (lf 12416622761)) (node (lf 6510321749) (lf 96763667513392) (lf 6510321749) (lf 6510321749)) (node (lf 9187586568371679461560) (lf 8117504223624242528278) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228079631) (lf 126452897726548) (lf 4228079631) (lf 4228079631)) (node (lf 5033730115) (lf 1144039658134208590) (lf 5033730115) (lf 5033730115)) (node (lf 134705543946405) (lf 792711602964119564) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293461) (lf 999903581618815008) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204359) (lf 3490135) (lf 122058541875260) (lf 1204359)) (node (lf 11812552868) (lf 1144050653720461432) (lf 11812552868) (lf 11812552868)) (node (lf 1712209) (lf 9372063007504822370404) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 999900281875922958) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206973497100812292) (lf 3506557) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339638579221) (lf 8855274923874838855732) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 1022405086678351898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958549) (lf 1153042460818767892) (lf 958549) (lf 958549))) (node (node (lf 963853893275631750) (lf 102263507501114) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11584834534455804051498) (lf 8265123232001670463546) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1843297) (lf 107758783856700) (lf 1843297) (lf 1843297)) (node (lf 210015244632126) (lf 1153009475872096282) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 15100813457) (lf 1080981567239487574) (lf 15100813457) (lf 15100813457)) (node (lf 15369576645) (lf 1117012562409111636) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 972865486348091404) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260709) (lf 999920074293477408) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1613957) (lf 3408225) (lf 999906882167013438) (lf 1613957)) (node (lf 91277957943849737030778894) (lf 8486340039101441851438) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080987069898621072) (lf 138003205521420) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510992464) (lf 999906878945787918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973581) (lf 126452897726469) (lf 1140973581) (lf 1140973581)) (node (lf 1098979476296319140) (lf 1144013269855010868) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103972048137830297584074776) (lf 1022413883174158368) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 7969714098252183502870) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780629) (lf 1080966174076698682) (lf 10805780629) (lf 10805780629)) (node (lf 4228341807) (lf 9150620990736868098106) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490641) (lf 140750239850558) (lf 141302345490641) (lf 141302345490641)) (node (lf 17249067249) (lf 999907979262738458) (lf 17249067249) (lf 17249067249))) (node (node (lf 15369412773) (lf 1035947770123173978) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575395639430) (lf 1144050653250650196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 1044953867785797644) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260721) (lf 1153018272770555942) (lf 3260721) (lf 3260721)))) (node (node (node (lf 335877) (lf 3309929) (lf 999907982081310788) (lf 335877)) (node (lf 8781505959783715618958) (lf 1026916379263664174) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 140752723230734) (lf 48933972254741) (lf 48933972254741)) (node (lf 958563) (lf 140752387686414) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 1080959575597105157) (lf 1204243) (lf 1204243)) (node (lf 16577454231) (lf 9150611980239078457396) (lf 16577454231) (lf 16577454231)) (node (lf 1558296054712582170) (lf 1022421580024102948) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 141303956299993) (lf 972859988790181910) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14832328853) (lf 126452897726542) (lf 14832328853) (lf 14832328853)) (node (lf 17248542905) (lf 1117010363385823310) (lf 17248542905) (lf 17248542905)) (node (lf 827491) (lf 138003609157712) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 1153018272367902752) (lf 3227913) (lf 3227913))) (node (node (lf 3288670247) (lf 1117015861816655968) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 9150666042126304673878) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 7969669057857863204878) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309885) (lf 122057602334768) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 999907981276004408) (lf 155659)) (node (lf 3959808043) (lf 1080990363466727526) (lf 3959808043) (lf 3959808043)) (node (lf 120960239354052) (lf 9150612004428334268512) (lf 120960239354052) (lf 120960239354052)) (node (lf 1859755) (lf 999887087736193038) (lf 1859755) (lf 1859755))) (node (node (lf 1646761) (lf 3408249) (lf 999920078051573848) (lf 1646761)) (node (lf 3959840803) (lf 8855464071760653877294) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415255) (lf 1022407285433204758) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 1153018271562596372) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840614172431630340) (lf 1026919677798285319) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515673) (lf 1026922976333430842) (lf 1515673) (lf 1515673)) (node (lf 1810651) (lf 1044959919931719728) (lf 1810651) (lf 1810651)) (node (lf 2056411) (lf 1153040261929697302) (lf 2056411) (lf 2056411))) (node (node (lf 1288063580436086798) (lf 136347495596039) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 14161600707) (lf 1117024657037197390) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 122055320256524) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227927) (lf 999906880153747488) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3277145) (lf 140750776483900) (lf 1335435)) (node (lf 1433647) (lf 810743595673223214) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 16845135932) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 972855590743670798) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 1008905279020580916) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 84669039607834) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114357) (lf 6493947550754970746902) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825410071) (lf 963872583899070522) (lf 3825410071) (lf 3825410071)) (node (lf 11584834533905444192282) (lf 9150566947541339553850) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332287299617) (lf 118753900298300) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304358887615) (lf 999895884634652698) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11476967587) (lf 1117010363385823239) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1080987063388209236) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 122056931065868) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227943) (lf 1153049058693939232) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3514795) (lf 7969930293024530235454) (lf 319495)) (node (lf 97318524477583) (lf 95663149400110) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 17181728780) (lf 5704933395) (lf 5704933395)) (node (lf 132507192074417) (lf 999907978457432078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731789) (lf 95666437734446) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296204436) (lf 9371909858729212428340) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136903762043033) (lf 1022425977802244128) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089207) (lf 1153009475603660822) (lf 2089207) (lf 2089207))) (node (node (lf 14563942553) (lf 1144016568389681159) (lf 14563942553) (lf 14563942553)) (node (lf 1564859) (lf 9372062984415078187066) (lf 1564859) (lf 1564859)) (node (lf 141302345474265) (lf 124809469526084) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249018081) (lf 1153040262198132762) (lf 17249018081) (lf 17249018081))) (node (node (lf 10846892702916925472774) (lf 1117012563281772634) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286983) (lf 9150566962934502342742) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 5534689832924518449166) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211577) (lf 999903582021468198) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598041) (lf 3441003) (lf 999913479773749318) (lf 598041)) (node (lf 62125695688721) (lf 8043744282121173909550) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974726248130400632852) (lf 1130491477332590612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974931) (lf 7010438369321756573716) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 1116988374025961518) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287270038) (lf 9371981916323250487348) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610379350171) (lf 1022413883576811558) (lf 122610379350171) (lf 122610379350171)) (node (lf 141303956283625) (lf 7969849206241004863510) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 120957017735316) (lf 136348502523982) (lf 120957017735316) (lf 120957017735316)) (node (lf 12416589985) (lf 1035947767908483150) (lf 12416589985) (lf 12416589985)) (node (lf 1876195) (lf 138003609223256) (lf 1876195) (lf 1876195)) (node (lf 3178765) (lf 999900283083882528) (lf 3178765) (lf 3178765))) (node (node (lf 3825541157) (lf 1035953265466703877) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 8486511200076538052698) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 1153003977508569102) (lf 909421) (lf 909421)) (node (lf 3195205) (lf 999906881227489328) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 8560262128882793775160) (lf 548883)) (node (lf 1400971) (lf 1144040757645852677) (lf 1400971) (lf 1400971)) (node (lf 14765654212) (lf 9371981940512506298464) (lf 14765654212) (lf 14765654212)) (node (lf 1126030763894587562) (lf 1153011674090078222) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 1812045835) (lf 3506553) (lf 140752388325468) (lf 1812045835)) (node (lf 12148170915) (lf 9150620984139798331438) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 1022425977131155478) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 999903580813508628) (lf 1728691) (lf 1728691))) (node (node (lf 12147957909) (lf 1080962874132037637) (lf 12147957909) (lf 12147957909)) (node (lf 12416622745) (lf 1144016568389894202) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 1022424879901212728) (lf 140202833862871) (lf 140202833862871)) (node (lf 208914994790460) (lf 140752387751958) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6509830161) (lf 981902375571374166) (lf 6509830161) (lf 6509830161)) (node (lf 55531042021443) (lf 1008923970718318676) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 140747420631052) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408159) (lf 8560181050895361425440) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597603) (lf 3391835) (lf 140751447654460) (lf 1597603)) (node (lf 26941189316623) (lf 9150395804158429397038) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716473473078722576) (lf 124805575901196) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114734831) (lf 7231979438893234110478) (lf 17114734831) (lf 17114734831))) (node (node (lf 43433863536651) (lf 3539327) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716973740197) (lf 1116991671688085556) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332425) (lf 1022435873004388378) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523817079) (lf 7969687076654419230742) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893717) (lf 981886982408585274) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078634) (lf 8855446063959214129210) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401054597152) (lf 127550328954940) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9445881521099734106302) (lf 855768595756974106) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10773348921001831055364) (lf 1008926169741606919) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 1080989262411497556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 140749836845068) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359023) (lf 999907979933827108) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1368199) (lf 3457381) (lf 8117540274411494113342) (lf 1368199)) (node (lf 96218744414351) (lf 1026916379263615022) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 1022401787338113038) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 1153035863346249742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436088337) (lf 963865986829303854) (lf 5436088337) (lf 5436088337)) (node (lf 12819308695) (lf 9371927873127721943092) (lf 12819308695) (lf 12819308695)) (node (lf 1008925627905540248) (lf 138003608764448) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2039929) (lf 999895884366217238) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 117656804573262) (lf 12550627475) (lf 12550627475)) (node (lf 2089151) (lf 125351037141070) (lf 2089151) (lf 2089151)) (node (lf 141302345441489) (lf 1022435875957178438) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195139) (lf 6789140497428692369440) (lf 3195139) (lf 3195139))) (node (node (lf 15503532199) (lf 1144034161046044762) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 9150593984532266614870) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915945) (lf 1153002877996924942) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326265) (lf 1153035864956862502) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1253511) (lf 3408241) (lf 999920076843614278) (lf 1253511)) (node (lf 1450159) (lf 9150548926545760272430) (lf 1450159) (lf 1450159)) (node (lf 1761367) (lf 1022418280415428628) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 6051252713483388846100) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 1144009971924451374) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 102260219166778) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1022424878693253158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641107641) (lf 1153025968278323222) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214813719) (lf 117656804573268) (lf 2214813719) (lf 2214813719)) (node (lf 104465954111648) (lf 1026943867054456910) (lf 104465954111648) (lf 104465954111648)) (node (lf 1876069) (lf 138003609256028) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 936836688792485920) (lf 3293453) (lf 3293453))) (node (node (lf 7046897705) (lf 1080989263820882020) (lf 7046897705) (lf 7046897705)) (node (lf 5302214723) (lf 8486529214475047567450) (lf 5302214723) (lf 5302214723)) (node (lf 909411) (lf 7010456380421731205134) (lf 909411) (lf 909411)) (node (lf 3342661) (lf 1153035865627951152) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 891817184522125372) (lf 1204357)) (node (lf 12550758563) (lf 1117024658043895920) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551622) (lf 8855473108646722584676) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1957999) (lf 999895883829346318) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 1466515) (lf 9372062977818008420398) (lf 1466515) (lf 1466515)) (node (lf 8191327264458147414166) (lf 138003608682518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 8560181044298291658772) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838659603) (lf 1116991671687872519) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 8486466146488078221370) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 138003608961080) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089087) (lf 720660606801412122) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 1026938371845161046) (lf 1319057) (lf 1319057)) (node (lf 97926681115941660810297348) (lf 1008926169741606996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 738678302235164684) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277089) (lf 1153035864554209312) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3539291) (lf 140752253059132) (lf 303109)) (node (lf 91276186993368266130636814) (lf 7896044228741662457902) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101206673) (lf 6644269068) (lf 15101206673) (lf 15101206673)) (node (lf 17114718383) (lf 8117423154432903200782) (lf 17114718383) (lf 17114718383))) (node (node (lf 79174434898054) (lf 9060384773) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702591025317) (lf 1008905279020630068) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426865689) (lf 140752723329050) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800663) (lf 6789122477532624715798) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 1026922978682372154) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 8855464078357723643962) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025212065) (lf 1022431477373730878) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358969585) (lf 7674701303260138422298) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15369281699) (lf 1026940568519524359) (lf 15369281699) (lf 15369281699)) (node (lf 963880284776317062) (lf 1117019159478976596) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642341) (lf 122059078811660) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506479) (lf 1153049058962374692) (lf 3506479) (lf 3506479)))) (node (node (node (lf 335879) (lf 3424615) (lf 1153042463637340222) (lf 335879)) (node (lf 7010555477762724118670) (lf 1144009971320078382) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 981902380672499858) (lf 1022424877082640398) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367650955440) (lf 999920073085517838) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14026940559) (lf 1026916381612605486) (lf 14026940559) (lf 14026940559)) (node (lf 12819259543) (lf 9150593965840568942644) (lf 12819259543) (lf 12819259543)) (node (lf 1117015867454455960) (lf 1022408385884373028) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543863466033208) (lf 999900282412793878) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698373275) (lf 123154362794062) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866543) (lf 981902372551442510) (lf 140200551866543) (lf 140200551866543)) (node (lf 8302034753247350751392) (lf 140752723689542) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3514795) (lf 999890387479085088) (lf 3514795) (lf 3514795))) (node (node (lf 15503581351) (lf 1026943869403299936) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 9371972927815693402198) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 6789077437138304417806) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473723) (lf 140752387883046) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253509) (lf 3506545) (lf 1153049061244076102) (lf 1253509)) (node (lf 1450153) (lf 8855419035764380090414) (lf 1450153) (lf 1450153)) (node (lf 103367511405016791359471638) (lf 1022425976996937748) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007267) (lf 7231844334202947633172) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 98961684070407) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 1026922976333381690) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810525) (lf 1044959919260631078) (lf 1810525) (lf 1810525)) (node (lf 136904835801273) (lf 8117459187627968741398) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228128791) (lf 125353251864660) (lf 4228128791) (lf 4228128791)) (node (lf 1153025970560958624) (lf 1144037459110920270) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 107598678076771388835266596) (lf 17181728990) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178773) (lf 140748226265120) (lf 3178773) (lf 3178773))) (node (node (lf 15637749927) (lf 1117018059967332359) (lf 15637749927) (lf 15637749927)) (node (lf 12175256455500754599946) (lf 8855473103149164445786) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811051) (lf 1153006176531857422) (lf 811051) (lf 811051)) (node (lf 3293511) (lf 1153042462697816112) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 7969849224932702535736) (lf 155655)) (node (lf 15637815465) (lf 1144039658738401380) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 9372063002007264231514) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 7674566188674247294990) (lf 1958091) (lf 1958091))) (node (node (lf 1646737) (lf 3506547) (lf 1044957173300133968) (lf 1646737)) (node (lf 16174686353) (lf 9150593962542034059310) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 140754333892628) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 1153012774004375572) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122323) (lf 1008905281503756340) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622745) (lf 963872580610719802) (lf 12416622745) (lf 12416622745)) (node (lf 1567305453124927572) (lf 1022424879364341808) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 9445854497302006923448) (lf 999913476552523798) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 4228046863) (lf 131950321729620) (lf 4228046863) (lf 4228046863)) (node (lf 13356277955) (lf 1080990361923141710) (lf 13356277955) (lf 13356277955)) (node (lf 1099005867797004484) (lf 855761998686830604) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3326229) (lf 8560145022098342395936) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3178841) (lf 1044939574134423612) (lf 1335431)) (node (lf 1441962) (lf 1144050653250650119) (lf 1441962) (lf 1441962)) (node (lf 53331750412361) (lf 9150666050922397696102) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735143) (lf 1153022669206519822) (lf 8523735143) (lf 8523735143))) (node (node (lf 1206973497100812292) (lf 3539325) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538661834773) (lf 9150422829054728552500) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777753) (lf 1022407285701640218) (lf 1777753) (lf 1777753)) (node (lf 958517) (lf 140752387735572) (lf 958517) (lf 958517))) (node (node (lf 1253401) (lf 102263641718842) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 8412697184591615311930) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332555800657) (lf 124807723647036) (lf 53332555800657) (lf 53332555800657)) (node (lf 1720444884563640382) (lf 1153011674895384602) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2617548835) (lf 1080981565829988359) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 1144034160575987796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 122056528363532) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 1153042461624074272) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3440993) (lf 7674737351848366751806) (lf 1105927)) (node (lf 97318524510375) (lf 8855274920576303972398) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 138003473989644) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 1153029266276384782) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731791) (lf 131950455947269) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296319124) (lf 8265105214304626065460) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103972048137830297449857048) (lf 1022418281220735008) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2040055) (lf 8117288050842128351254) (lf 2040055) (lf 2040055))) (node (node (lf 12416393365) (lf 1080966174210916410) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705583) (lf 9371981919621785370682) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025113761) (lf 1022425980218163268) (lf 123710025113761) (lf 123710025113761)) (node (lf 17249067233) (lf 999913476820959258) (lf 17249067233) (lf 17249067233))) (node (node (lf 8412526037914533249156) (lf 1080983766262743130) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 8265123247394833252438) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 140751984590860) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309873) (lf 8560118003799113007142) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204817) (lf 3342697) (lf 1153030369411907652) (lf 204817)) (node (lf 8781505959233624260750) (lf 1080959575597416494) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 140754333843470) (lf 51132995510293) (lf 51132995510293)) (node (lf 958547) (lf 1153049057485979662) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 1080959577006932014) (lf 1543675923) (lf 1543675923)) (node (lf 16577257623) (lf 9371972909123995729972) (lf 16577257623) (lf 16577257623)) (node (lf 12765561280206010400794) (lf 1022424878559035428) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 136905775456473) (lf 122055857504278) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14832378005) (lf 131950321729614) (lf 14832378005) (lf 14832378005)) (node (lf 12819243169) (lf 1144031961552699470) (lf 12819243169) (lf 12819243169)) (node (lf 843875) (lf 1044959922079203408) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 828750296393383968) (lf 3260681) (lf 3260681))) (node (node (lf 3825541159) (lf 1117015861950873696) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 9372026971011221946454) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 8117243010447808053262) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3350935) (lf 140749300006960) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 1153030368606601272) (lf 286731)) (node (lf 1433771) (lf 1117019159478976517) (lf 1433771) (lf 1433771)) (node (lf 13960298692) (lf 9371972933313251541088) (lf 13960298692) (lf 13960298692)) (node (lf 2056395) (lf 8560009904213916385294) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793767374980) (lf 3424633) (lf 1153042465382170712) (lf 7379454317793767374980)) (node (lf 3959840787) (lf 9150611976940543574062) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631495) (lf 1022408384944848918) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 1153022669609173012) (lf 2056371) (lf 2056371))) (node (node (lf 10182981059645284720644) (lf 1035926877187244037) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 2039993) (lf 1035930175722389562) (lf 2039993) (lf 2039993)) (node (lf 1843421) (lf 140754334122032) (lf 1843421) (lf 1843421)) (node (lf 2056379) (lf 999920073622388758) (lf 2056379) (lf 2056379))) (node (node (lf 1288063580033433614) (lf 136348502523988) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14161633475) (lf 1144046255204073550) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 140747017928716) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 8560172043696106668064) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3293529) (lf 972891874627551292) (lf 1597579)) (node (lf 26941189349415) (lf 8264952088618760306734) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192777) (lf 124804502028300) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735087) (lf 122055320633358) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154255887) (lf 3441023) (lf 3154255887) (lf 3154255887)) (node (lf 31339638464533) (lf 1026919677798498356) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603545) (lf 1022424877887946778) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547829) (lf 6789095455934860443670) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893719) (lf 981886979388424197) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276715) (lf 9371927876426256826426) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401323098192) (lf 120952923586620) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358756543) (lf 1153018271965249562) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8338730055520019054755) (lf 1117010364392734806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1117015860944044116) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 140748628738060) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 1153012775078117412) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3375461) (lf 8117504245614475083838) (lf 581639)) (node (lf 131403519221927) (lf 963865983540903982) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 17181925388) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363537) (lf 8560181040999756775438) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3288473613) (lf 95666571952174) (lf 3288473613) (lf 3288473613)) (node (lf 12819308723) (lf 8265123228703135580212) (lf 12819308723) (lf 12819308723)) (node (lf 136904298930377) (lf 1022431475360464928) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781975) (lf 1153011674626949142) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139161) (lf 1144016568994218042) (lf 14564139161) (lf 14564139161)) (node (lf 12819325103) (lf 117653516222542) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961569) (lf 1044959921273897028) (lf 123709890961569) (lf 123709890961569)) (node (lf 17248952545) (lf 1153042461221421082) (lf 17248952545) (lf 17248952545))) (node (node (lf 10847144904496058220550) (lf 1117012562409111559) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028807) (lf 9371927891819419615318) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 7010429358823966933006) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227961) (lf 999907980068044838) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598057) (lf 3457387) (lf 1153035867104346182) (lf 598057)) (node (lf 1369121227842846736) (lf 8265105211006091182126) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 102762974708232082422267924) (lf 1022407285298987028) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974899) (lf 999881590580625428) (lf 974899) (lf 974899))) (node (node (lf 3422740499) (lf 1116988373152940039) (lf 3422740499) (lf 3422740499)) (node (lf 1107986675349635222) (lf 9150666023434607001652) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245066907) (lf 1022418281623388198) (lf 122610245066907) (lf 122610245066907)) (node (lf 141303956283609) (lf 8117423158830949711894) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14765260954) (lf 139646903238734) (lf 14765260954) (lf 14765260954)) (node (lf 17248493745) (lf 1080983764853276750) (lf 17248493745) (lf 17248493745)) (node (lf 1892579) (lf 1044959922616074328) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 8560118000500578123808) (lf 3195149) (lf 3195149))) (node (node (lf 7046766629) (lf 1035953267547095140) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 8855446081551400173658) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 5903651735997144842254) (lf 893027) (lf 893027)) (node (lf 3227973) (lf 1153029268558086192) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 1153040264211398712) (lf 548899)) (node (lf 11745452195) (lf 1144040757645852679) (lf 11745452195) (lf 11745452195)) (node (lf 44535523139599) (lf 9150666047623862812768) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194661) (lf 999890386271125518) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812062219) (lf 3187075) (lf 1153049062720471132) (lf 1812062219)) (node (lf 12148170899) (lf 9371981913024715604014) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 1022431474689376278) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056518695862450) (lf 1153025968144105492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810731505810817156) (lf 1080962875541815348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622837) (lf 8043744288718243676218) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612375) (lf 1022425979412856888) (lf 140202699612375) (lf 140202699612375)) (node (lf 208914994659388) (lf 1153049058022850582) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1297089471455625232) (lf 1008923973201428566) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55531042054213) (lf 1080981565829988436) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 855766396733407244) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490079) (lf 1153030366995988512) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 990910671452045372) (lf 7158066364012550996100)) (node (lf 34637904994319) (lf 9371756733043346669614) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 124805710135308) (lf 15101206729) (lf 15101206729)) (node (lf 16175194287) (lf 7305766415188206534670) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 95666571689989) (lf 5301985295) (lf 5301985295)) (node (lf 101716973740181) (lf 1144013269854961716) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769429) (lf 124809469181978) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 999883789738131478) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825475609) (lf 1008908580038639674) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998078618) (lf 9150593969139103825978) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212121) (lf 17180680252) (lf 123710025212121) (lf 123710025212121)) (node (lf 9445881521099733975230) (lf 936833390257602586) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274414891845003001860) (lf 1008926172358901850) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1117018059967332436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 17180360716) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 8560181053094384680996) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1630343) (lf 3506533) (lf 999917877283455038) (lf 1630343)) (node (lf 105015105904783) (lf 1035923578652573742) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 1022405085873045518) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 8117540248023215046670) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5436219409) (lf 981880382318559239) (lf 5436219409) (lf 5436219409)) (node (lf 16577454265) (lf 8412724202890844700724) (lf 16577454265) (lf 16577454265)) (node (lf 1117015867454570648) (lf 1044959918857977888) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66527500640313) (lf 1153018271696814102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 119855693643854) (lf 14698111123) (lf 14698111123)) (node (lf 17114325167) (lf 131948912214094) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 124809469542470) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227907) (lf 738678303845810208) (lf 3227907) (lf 3227907))) (node (node (lf 11745419427) (lf 1144034160575987719) (lf 11745419427) (lf 11745419427)) (node (lf 5973352521) (lf 9371954913417183887446) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803301) (lf 5682272792713718054926) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359035) (lf 999917875672842278) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384583) (lf 3441009) (lf 1153042464174211142) (lf 1384583)) (node (lf 16174686383) (lf 9371909855430677545006) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 81370504724500) (lf 48934106488855) (lf 48934106488855)) (node (lf 13651122103079349665842) (lf 6789122476433113088020) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161191059) (lf 98964972617780) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 963872580610670650) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029609626) (lf 1022425978204897318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185305) (lf 999906879482658838) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214813711) (lf 119855827861588) (lf 2214813711) (lf 2214813711)) (node (lf 140750240546992) (lf 1035951066443415630) (lf 140750240546992) (lf 140750240546992)) (node (lf 57731139018789) (lf 140754334482524) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 972865486348320800) (lf 3326221) (lf 3326221))) (node (node (lf 11342766245) (lf 1080989262411497479) (lf 11342766245) (lf 11342766245)) (node (lf 6107553867) (lf 8855464095949909688410) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 7969687072256372719630) (lf 909387) (lf 909387)) (node (lf 3162439) (lf 999917876343930928) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 936853181466918972) (lf 1335429)) (node (lf 12550758539) (lf 1144046255673950320) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551566) (lf 9371981942711529554020) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211047) (lf 1153018271159943182) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 837768492375031860) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 1044959918186889238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131093) (lf 999913476418306068) (lf 8121131093) (lf 8121131093))) (node (node (lf 10256777027746147745798) (lf 1116991672695062580) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399027) (lf 8855401027962940342330) (lf 34638710399027) (lf 34638710399027)) (node (lf 139653010940122) (lf 1044959920468590648) (lf 139653010940122) (lf 139653010940122)) (node (lf 210015244697710) (lf 7010483408616565243930) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 15100813457) (lf 1035945568885194757) (lf 15100813457) (lf 15100813457)) (node (lf 11953940565910645915652) (lf 1026940568519524436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608413863) (lf 792721498568917004) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178789) (lf 999917875270189088) (lf 3178789) (lf 3178789)))) (node (node (node (lf 565253) (lf 3277149) (lf 127558247841852) (lf 565253)) (node (lf 91277957943850287122169894) (lf 8043618181331607306286) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948497) (lf 124807723646988) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788341934) (lf 999903580410855438) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95667176464518) (lf 117656804573189) (lf 95667176464518) (lf 95667176464518)) (node (lf 134702591025301) (lf 1026919677798547508) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769417) (lf 140754333941786) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798679) (lf 720658407778156566) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 1035930177802911802) (lf 10805780631) (lf 10805780631)) (node (lf 4094124085) (lf 9150611983537613340730) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179345) (lf 972881979761164350) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304358969569) (lf 7969849208440028119066) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125906229436579) (lf 1026940570868416602) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 1144040757645852756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738633) (lf 1044943972181000204) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178801) (lf 6789194543922755797030) (lf 3178801) (lf 3178801)))) (node (node (node (lf 598023) (lf 3457383) (lf 1044957172092174398) (lf 598023)) (node (lf 8781505959783715651750) (lf 963865983540953134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369477) (lf 1022431474152505358) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011731607728) (lf 8560280120191559106574) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 11879587985) (lf 1035923578652311557) (lf 11879587985) (lf 11879587985)) (node (lf 12013854871) (lf 9371954894725486215220) (lf 12013854871) (lf 12013854871)) (node (lf 1794139) (lf 1022418281489170468) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 1153022669743390742) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 981886983751221386) (lf 125353251864654) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325167) (lf 1008923970718318670) (lf 17114325167) (lf 17114325167)) (node (lf 9445746397716005191840) (lf 140754334302278) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3383707) (lf 8560036935707285307424) (lf 3383707) (lf 3383707))) (node (node (lf 8486285992611741450374) (lf 1035951066443415557) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 8855473100950141190230) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803241) (lf 675618013457858574) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506491) (lf 1153049059096592422) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384581) (lf 3359091) (lf 999917878491414608) (lf 1384581)) (node (lf 1450129) (lf 9150566940944269787182) (lf 1450129) (lf 1450129)) (node (lf 12618104419007622332438) (lf 1022431474555158548) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007251) (lf 7969714097152671875092) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 963869285229969460) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058262794264) (lf 1035930175722340410) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332555817045) (lf 140752723427366) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360920) (lf 999907978994302998) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4228128783) (lf 125353386082388) (lf 4228128783) (lf 4228128783)) (node (lf 140749837828256) (lf 1035953265466703950) (lf 140749837828256) (lf 140749837828256)) (node (lf 134705812644037) (lf 17181925598) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195157) (lf 7674701306558673305632) (lf 3195157) (lf 3195157))) (node (node (lf 11879653541) (lf 1117018060974129252) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 9150621008329054142554) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 6493974567954688507918) (lf 614443) (lf 614443)) (node (lf 3342663) (lf 140752387964976) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p35804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224441048698c0219148a48868a38b213440651c381c6023a8e0c7e90fc146fe13a825ea37b09d4131485f90f6217a454c8a90fae46ee39091b98cde0c928dbc8450a6146d686e889aa367191c134825ea363113c27051af82a613928d6c89f108946ae0ae8338900b22ac40251398ace44e28d4c6bb0c4e1c7a8d3c60b0d2213e28d2c3b10b29455e4259156a347036c05e51a1892a0bca897c119031d1d6e85b81512282467c3ad8835225e138a8cfc34b0c5e22b439250a187d2023a19dc70f213e0cec850829f0542458288cd11900e1427e3878613043a087c84f519d8f361f3e44487ce905f20bc3e9c8410fa5466e227847aa333167c2f351978c42461219ac68906694656310871ea32718dc32f486f90de18028c8c6350e65463e3658732a31b1c3c27a86950679462e3ad889ca313143c0d0816e8ebf1d7c44d871486731c3c10c834f06714616425918522ad461e1098226a30b20cc38f875f0cc6460e44d8712a30322ac419515789ca138c2fb9156a2ff18b439250b7869a42da8bec6a5158542de38790b6a2f702dc71f484b915222b43af875b113620d48bd475d8eba212a8bdc4e522f3138c2f891778cce1c4a8bac6a50e2545ce387833889af12a423d44d389a6022c26b44a384d2192224ec4a30d0e12728b8c713228645be35d86270e4116662b38598a2db15bc2b981dea2d71d7c4348600a2d3180444d88ab10d120ee3ae883aa2cf1c3c19d515b8e1e456a8b2d1650e26226c3af88331152429a8b2c3f70c5a198c333871f21b343642705163913e20d28b0c407080a00da8afc40307fe00da86cd0d910694576310834b0e49456e0aa833aa2b3217445751578cda1c7a8aac5710ae600da8a9c70f069a0ce28a8c6bd0e3d453e323914d913a227c43a514ba15621ca8a4c8ab10e5451e3108720a28b15b48825143a25222a28a0c50315852176448885ca27f083411f513d8c12088a89dc6090c0a0cd2435c86b0c0144e61d88598a2471c9c891823ea26f180441c887b10dd08c62f985ff0c9208c420f5135885609142ff841ea267112423c513186961c9a897c44b158544b63048226a25720cc894c8ab1135449e393912304851eee43d87baa24b08341a382450e4e448e3dd887b1161448606080bf0056020c092511f81e2045a88ec6c7061e1c1288dc2ff00e21f4488cc8710ecd445e14e869701fa0bb288ac387077d093e02a859d049e077a166c04303ee06ac0e342c385861a0416640f581ee03d434b40a580d2019404a80a4a2270a4c19a51118da60492887c29105d94276368909ca21b12042438696a2170404277845c8b4315bc2d08614a213015c8844f9580aa083c10881de9f1f07e40fb82229f173e2c7ca83c91f1d3e2e1e783d51f1544261c583bca137426c1e1910787ba0f7c20651058e1e084c30a510383e20bea880c4f10c2943fe10784010c2943f644c87c0a1f70f7c22250f980ae0f8c04750f786ca0d847b250f587da1be432885e8a1e70d8c1b683711fd51e8644c87a080030044002800100e20ecc3b087f7912e1fda878c70b0d8243a2877c437011d43b6196818f0fb31f6444f8794a1d71f5c3ef875f0eba226c41d84e309ca199c2f8871aa1d318f41ab8734a1cf0d1405b818aa1cb0c6418d808ea1c70fb404750e18bde17cc33b8325110622443ed50df8106135286ec8ab0fad436e5c3852ea1b31d6c45650d5895214ba864c56d0b0d43163698696a1871c3486250a78c5a0fdc38f866d09c142960a9832c970f42ac421432fa14a309c614832f16862e1c3af889b214e283450590c30e2e1c4c19f861b15d2307418b86ad0ada071411482c5059a1634108821501ea0e8c01b50c7833207040474b87869222a45c3432fa1924334197889b0ebe22a4392862f06b22a4a197d0cd065e435c863815121aa198c3338723115a05743ad8bfd106a138a86bc70f04260cea86ac151218e1c4c2f685f10e4a22b40ae875b17fa20d4272432f94161a0434482a105260cc4197822706d20d9c1b0870302d2052408b50cd842642fa863c501218d432638790c8a18343343af889b21821f643ad90d3915a1c8c39286630bda1c52860c3270cd24302868c8ad219f227c3ec50cd8fae22a4193866f0e452e1e5c38724a1970a2c19250c986860d2c549829904320cd2863c15d17f9431620084f8a14b4294861c5051775430619490a98be61c52852cc290d6a42a444d875f1152429285fc299217b1c3c19a50a98d361b5438987170c3630742b690a916860cfc57486af038a08ac2c4858d04fa42d61f485e8a1531c3c854821317fa10040ae850d214142a634d8c290d6a42a428090b5217720cc41a875f0eb6226c45690b98e2617b438f50b58e1e42d4454875f11361c4c2f884e502a242de1098338a16b1c3c38f82990bee18bc2728a9302a2086419e50a998520d0c35a8723115a1d6c3ec8835215242d454990b3069a2d0a859c153041a42cc27150b598521ad41a18723115a1d6c41a87d9069e2d0c0a984e509c617fc859c675065921ae44f886aa163112c28184e0a15f0e1c1ee86ab074d42b60a98328a15722ac45450a989fe2eea853c6a51775429638f8b878c5a2e1a851c75d1165428627c86950675427e27c845908b600da84ec56f0c7607742d6509b87160f122f1c6cd0e7517862f0808d0bc5) (ReplayFast.packedGroup 6 0x48ee13f827d011d48c62349219903220da906d181216147fe34f84b70db147be06b91cb8ec61f1c13951a58a22114c279512789621b62892c20d0659448606d80bea217140c8e950f79fb2164483950b3a0361b5c849509b895a1b62455c0392435227e38691ca846318c41184899868a42ca44bc05124a522462b6923a911f11048ff48898c5e449a443c6bf23490cd63858334910b18bc892487f80ae426a406c567101921ee343923090f3159c906424b80aa092a438c20523dd21be14c921890db014c89048638902442a42cc36321ed15e62b28578821300ec08445958ace16520dac03d036906de01e81b6836700f40d9439f807e0e7a1cdc03f07350e6601f8398873b00fc1ce40a9807202a2053c039014d02ae01c80aa823f012c08f410d8076043205cc0490171073e02681ce839b01340e641d3809a074a087c03b021d06e601e81b883a301340e8410b8076042a1dac04f07690ede02783b68767013c1d945978ace165a40bc89f102d214644f88508ed722ac3b5484d9156216240ec8ab10391e4e4558792803321c400c47f190e21fc23d7c8710f5d1e9643887a48ee721c43b9481390e2218a3e2c8710f891fee43888128eaf22243ab47ef91121fba3d6c8890f591e36444878c8f0322243c047e991121fea3e4c7e90f91209642688249037213440d4797909a1e5a433c87b10dd219643d887890a722444474819912220623fac89110a51f9e3f387f490831f9c43348318fce20c240ac7e710291ffe3f387fe9007210443247e590821f923e3c8410f8d1ec642087b08f4f21043d3475591321d523f6c8990fd90ff644b83fc8ea7225c3a947a9912e1ea233bc8870ced200644286768ed721fc33b460190da18021fec80107f91da640183fc80e31dac03847638ed201c23b0c76300e11d663b0807080331d6400c47578eae00623aac755003122d60d8857c8fc31f843f488b50e4149661a48153064e19d419485ff0cde17e43908835915a227c41a84e88af715942bd457d8aca15f2921c057248549060289240a45b1c2c91652178e16485a8d1c0512345484e2b79212a39b015c8e651d5841e47528c8c70b2321463e385918ea223014c888424f83f2093a88fc041223d445602b9114a4af18b48a851138e1e444a87ac20921e943a638590e883bf01540ef43c180ae0f021e2c05707890efe02b83be877b015c1de43c380ae0f0a39bc70b0e6d1cd638587348e731c2c39c47338e161cca39dc70b0e75178e38585e289ef1c3427b44f58e1a13d219ec70f067913ee38684fa89e71c3427944f98e1a13e20d7c573035d0e462b883908183014406045ad8ade16b2092c053024902fe02880be8177014405d40bd80a202f208bc041022d16262b685888b5715bc2d545a98ade16a22d3c56f0b4d16962b785a4838f010c0e343a7808a0e9a19bc70f066d162e2b6858a8b1b15b42c6524580a2491291cc0432471469e38691a6a2db01548b650f18e8243c2857c045215d495605b83b11ca11d4e3a98018a4a702ec04d9251813a1852927c07102121dfc3b14f2b9e563d840bb8e18a49b0f042b8838d0d2d492e306821f043a1a5c924c45508ae00da923cf7d206a14b481d50a38c1a182c0519154901b189c2cb47278c5a107c39390a31019491606e9240a4870e2c1df5241813a02f291fc05100aa0982384c709247b015c24e523b8ae618340e382248e131b1424e849f071a0efa383c7070cf21c22188c6c70bbe0c44380523980ee009c0e34e9f9d3e374420c8e9aa46f38fc8288419209146b61068347246d22768d6889ca46f18bc45452358266446a919c043244948c633f84830e0548be351861b0e29489e2b79226a45b1b0490b416b8a7205aa915cfb31d260abc802522987ee42c2865c20d2195489e2e686c3242544a60e48269047d22a638a91291151202e43d880a8faf13b40af475f8ebe1f5a912c2810455488e304865ea4430f5c902521f909e1ed645587b4a43b078c67e5205a40a01c290dc071240a02aa90cc30f069a0baa90bc6350e69485621d8658a42718cc2d34833906622ac421852ea42318dc13d865aa41f0c3c36387008b0f15b435585d70b0d215643d88548c1f183c207520d8c4e16523b2c8890eca01c28eed1dd00e1478603891e10365482e4298891114148260a0808e8497092c0ef4789912e1e2289bc20d226d47be0a591ee9103227c4408676a40f14048b2491392820cfc48947678ece01c28fcd1f90f1943f6414877f91321dfa3b7c76f21fa09ca902d1f30ec520ae415888924071e6c0cb52018f9e1f0a8ffc4d10887110c04751fd80a6015417948839122220c33b51fb911220aa3bcc8970ef147e6444879aa3ef183c20851f5901e47ce44c876ea3e305348f7c0df011d47b6140865aa3d7038404751e9811e03841bf51e78c2247961408226a3c732fc0ba8ca293bb26fc4dd808e93b7276c4ee808ea3c31e843b147678ece042c4388782a3bb47743b251df90564776444881085070a0c04747a391121e8a8edca03140e023a8ecc1c905dd475e0a7808e850b0a1c142808ea3ab09dc31b8262a3a742c435291d18be21c4a8e7c329238e13a28e6c453071a0ef28e5d1a709f2185422d8459042a4726108803685430a8414f915ea38f1f843f4883ca2931c2c36486390e690cd619a87349043)) (q (ReplayFast.packedGroup 6 0x50d6a1a8758a7ef050c9fb410d88ca039c08654418c0e103a9a5c5e5269617aaa1fc015073550f6084943b85f650e63e98784a86f0f241c1810b28220e62a1ac7a9039a50ce11680baa86300e40688758a85f184c208542d80de01ac034882b098150ae15d8116a8531194a13c38307315096027804b1dfd508e31c873aa84314b4849541f873250763f38776a8370f5445554198106136aa0bc50d261550561f183c2a827181c20854118fce1e1aa07c6432131503604680850889453e30c914ea8170f3c3b2540985224f4aa03c6d10c7607742d342f18c26088a174c2f10d120ba2a02c20907de1bf42f55403826a039c23b811ea803217c40053ff81fe1a5a9fec0e702154fee2c081c6a7f3160c2f553e5a7ca04229fbc48b02494fd63d1877101554fce16d82d10d2d1e9e16f86968eeb1e9c3ba53f18ee2029a9f7d3a302154fb62c183a6a7d703a408553e9892a0ef29f3c77f02154f9600680a6a7c706dc3cfc1cf0f521e7a9f0c1a7039d4f7e9d180a6a7bb47cc05351bba15643748dd53db8d261a1417753d98e424f5e8688324a7ab07fc0e3514fa29e1c4a9e9c6c705d54d062809340a7a31a942828716a143011485053cf8a1e10429e6c8530db54f2e4128894a79317b4390476b8ed6222a9e3d20b0af14f160f281d0a7870f5c6b353c18d7645bc8ac8878a77f1a5424f53bd841a09029ddc853115d4ee60d381b2a76f1c945c38532a76b0ea421053b3889211b29d8c0d9017d4ebe084877f0f154c1e14c834d260d4eb63178720a757060470253a98d361c5a9d3c29906b64e2c9c653a5895214c29d1c7730f054e8688c93a086bb1ad4391433586ba0cd29d0c82d09854e7e9ce8b97096e2f929cec4b109522f029cdc6c726894e6614c9282a72f0774179539581f204929c9c66d0bee13829c8c61b26a14e3e39287230bda198c389538d8d9a0d6c39a538b8c120cf2856c20d21594e268ab9387907a20ec8e088b32705448e3179122a17b0a641a690bca70b054c9ab538386921c9439185f90cde0cb29bfc34b26fd4b7e22586b525bd4e0619f90caa6ff18bc392537d86060de29bdc5af0af54de636690e8a6ef0a6c0ef50a5868a08348525375868a083441e91c121494dce148830905894dc61078226a6df1abc34b536d84d24dae0c88374a6d3083c30a5367819a02aa9b2c15306554d8e0fc81df26c306ac114535f8376077a9aec33f14654d6e14c835b260d4d6623484250726103a990c35b05321b3499053578896138a9aac3f70c62108a9a9c57507354a36357928ca6a31c4c8a18722a69313249a4513b86a21cdc39c868922754d3e3608736a62318f4988534d838a08aa9a5c6c30b594cee1a7933aa6931b149a25347895a11ea9a2c6ad062e1c0a85dd0bb22ad4d0e0e28588a683212c391533f8c6245aa99ec269266d4cee10c9112a6731a9c38b5337816e18c41205335841e09d41134eed82ea05e477653338d361a945e053318ed6226a997c08d0112137226bc44909ad4cb63098226a64f4c9c5ab532b87ee02dc318841ea65343ac193532787ee46ba992c4e526470fdc5c65321a2761cd219ac63d04320cd298fc21d21794c7617d9201a40209ca98dc293058d4c660828168a62f0da439d53138aaa4c4c98acf0b02f63962989c55b0aaa3e7a988c3570e754af622492bca61f07142c6530d81061372985c40108214c260ae9304a60f084c85e53058802143427c530385261a5a980c89d0a614bfe40c8853110611b415286dca5fb0f640fa91dd08654bee35a869b25cd4be68c58712a5ef186c3518712a5eb026c06052f38426444a978c1bb04454bbe22592dea5db1a9435e84a925d74b8429852e98d9218e43995283869e4a0a973d0bb09c217c42fb871322861c7a96fc6a50a06474c85d84e1115a4b7a972c3170e014b8e0bc8530a5c32114421918b215642e296fc5f70e3d4b762d783a90b49459e109815d22cd4b6e05b8e42a5b3450c38a52d782ba0cea96ac81b11494ad6145833f25694b4e1c383bca5a3498445252b58e2a46d419352958d361ae494a84ad21620ea441b92b50b494b3e31c86c90b5a1694966c1fd0bd54b2e281861b22c94b260ba8ef4a58f3e747cb84191c214b164528712a58703e488852c187324afe3f38070a57b12b423c52bb8d3a15e295cc8870db24ade426888aa56b214c2d786d8a5673e8c7cb84771d994ac68c5881ea55f06842b152ad874a4322955c34905161c8444088aca5530bd41624677907619da953c09901754a968c5888ca54702dc72652a1829e137294fc2090bc94a7634e85b30db54a6e28084a9236f474c8db52998d36140425b91d3111a1b7294bc3f7089e216c4309163238a20942748423030211fa94ac44f095a42c423c8821106d1f1e3e38762a527026406052919f5a3e8c36b8f70a51f1d8c3e38270a51b071416250b3a1664262945c60724bd4a263f68398a50f44ac38d52858a1e158a941c21921794a060fa81e71019474e8b1918b23a549fe08f87890eb149f6284927b880213ca93cc099234549de04c80bca4eb16cc82f527383420df2938c28b065949be8958716a4db44ac389526b81ba02fa934c80b1071499e25b84ff0a5d49960bb8532a4c7121426d52618eba14ba86ac50521a9497e28584f2a4bb38440be8deca4b7112c929c3f709c1) (q (ReplayFast.packedGroup 6 0x551e1f183bc91df23bc3fc536f85224dbaaa2c3e709a9550e06880a687670f2c1d955418412023aa9fc0bf06ae1482a9ec0d9017954ee02283e7011d54e62eb865aaa6f5114092553585ba0b9434b522d8e7a48b2a99c3e1077954c63cc819685af03c409242cf85ae0b3c34b552f840643e2a96c6cd0e6d502e027940aaa570074012808e857b006c011808e856b0af415a8696a7cb47cc9f2552985fe50f43e6800d27b950e6a1c810eaa4f0054006941f014d549636286c30781548e10485e6aa43045c15b82bf0d2d547e2449518aa3b0fac0a1848909a94fb61f493ec8ecf00ec3b3551b8126029aa8cc14327291dd634d8714849309241298614815302a43ba93b8aa2f0224045859f0bd154561f1859f24854fe61f493f8aa271604166551182861224092550f809a1d8e3b187d305f5543602683cf0b221d8ca85c7b1039d54261d38033022d541e01a8031074e022c08b550581d204d423190fd821643f42605503892203f4092550183da0beaa7fc3c3078a021c01780baa1bf021c86f54fd83420d5429054fb83c6069c0db52d387ba4b4a871c0e321c553e612681df005a02eaa7bc03f07a64462a7acf8f04960bb2a79c09922a953c665a852d196553be30694ee9a270c24a684c7580a601549ed4833889620ca637cc6f19be344c1588c74a9df08a49ea8226a9db190c6674bb38b6e2eca90ec0d101552b8e156813302112b862b6856f15c22b942db8ae299bb337490e8ceaa9d70ac49dc54e98ca61782640c13902623202a73c783021553960218228a9c7446436b87d10601538606694df812a029a9eac56d0ae64f52671c14909b931e606b80c918bd31be6718c79055631ba671c2ad055e338a66ec1ef03d23372a6ec1a723c1536e06680d5188153663b287610ee24f963bf93e4a9af0aeca6854c59ace14b46b74d6b8c865312676cced1a1a079467e4ced83e607a46764d639ac614b46b5544d8c2e5132a6acbb70b622ef2a69c0c5223153462b6857326853026a688c090b7a3042a68c5b30b6e302a64ac04f009632528e5c0d32395533e34286910ade15c41df84a0a99b15b42b98203038d532e22784e2a99315b42b883a6912301ec04280e31121531e4018762a98b08d494754c39ae235a42968cd8a9830f941d354bf808a104a3e3c7c704dd52f6166825ea9771ea43ac53438402071a6abcd571ad611dc64d519987ee13924fec0e3088926360ad8157006d243631086b50e4123f63579342905f03fc0af45a38096168c6f647a785fe20bc26146f18ec61f4c88145a3809a38640278e510b460b6471386f10d5a1abc3d38e5b121a0f8c1ee8e6711fa391a486c6af0d5a013470c804f1ca252e472391991cce23f636b89fd131a385423282c11ba91e9e0a1848b07c21362378c04d1c320b6471385a3009e3944a5a8dd511fa396c0a1848b07c2136485786ab0de2391c16687a71ccd23f6a5a8dd5009a386416c8e270b46013c72888fd08ca391c1ee890c91fb013470c88fd055e385416685810d56399c36b898c921b52d46ea85a3009e39448578387297215fc4868e66a33307f48cc49fd8dae15dc4fe54b9870e0e9a48ec7f1105924362d1804d1c320b6471386d7131a247423282af1c8e38542c283a68f4f385415785771219168e0268e19009e394463385a30286122c1f084d900a60b9c16f82d90e02167c92644998926126434b45a3809a38640278e5118ce31942d1849309321e9a513c79911df1dfc08445a39cb6013470c804f1ca252e42cf85a31cce0b8416c81dd1c86452471386d711de0d2c51354b9809a38640278e5118ce319417382df0d2e1bfe1c683c48b47167c2d186fea96f44443d354b5827a447aa59c1c7059a080c2d3531f853e4c7aa58c3a30b19518e34e9462a92b1b04a4a54af81c2038c1bd54ad88720e84207433b82ba143419d4b87896e1ad45c38530a957036495354a98802142427b54a7889e13a2a2ad4551115529601881c6a6f719840d8937aa947186c2d992a8a36f140425b91b6a9431b1c17652e78d7a113c973549fa5b21c7a973c50125cd52761428660a937159c4435499830e380a84fc13f024913ae34a84eb09de427c19e54978e2644ac929549586a2524e3a08734906720cc92954918e264a9436c526588560fdc31186190a021c4c451889b114a202c8c0875d083e4994272548f8b2a1b641d484a70935523628b873aa573188c2b385b72571522e426889aa913114c24d548783b60bba901c765240552162de86d8a907140c8b25481915e214c36c547f83be0baaa3ec51124f91f06067826f014e47cc3e052b78db24adc2ca547b8b8e18cc32c54798c6a463a399c5130e6551de2e48704a8eb202c20e54738e161b34a38c2910d2d51be2d7946d84d2191aa26c6210d6a16f4a268720a8d70e4c20952a9916222bc42a88530af61b6c0d892a8a8d31a24162545ba8b622c2a33c1c5044551964288874a79b4f3445754638b7a15e2a30d0ab0e41517e14b8113058d517611582270376085401b545b90ca191aa2cc6870e09515e3638309221d5156855871ea8a71a9c19f8714970f2e1c38f48b5872622d284bc591212d51460ae944f88a64c12a26d14b0c89512e2829174a8930cbc60845df8bbe48cc04746e78de21b9c34b544784760732a22c0fd01f61a5aa21c63b04bd) (ReplayFast.packedGroup 6 0x3fee28781729fdb3fec7fb84611fd95926225964787ee13a2b22c5b70c8d590e26c855cac83185c2de946328ca191ab1fc3e7074d58f60388815086158ee35c84ad0db9531e1ec94c6ac73052408b563780ae0eec01b484d909a21cab1ac143024958ce0ee9442a72f1b449cb563181421042b17c44b09cd0e3e1c7845ca31b463430984f6ac5b097c8d18266ac5700bc05e50bfa17e18242f15629882a1044022915eac4f18a41d892970b314ae6017845ca2a31a7c95c50d9a2a2113c86c56258502197a894c6330cba44a490954698cf251a2978c21125e1581e0ee960705e60bac019962382820492a37c63b04be51bc2d356218c6e09dc32d82230b5e587e0d89160835f085c0eb81aeac3b501c84e83e3239a442427c51618c361a8c2bd42978d2a0a5c8b084faac37142c27ad617131a13d427b845b2c33101c01b561788b2101427956158802104a882c4012209435e14990d6ac2710eca178415116a08a2877c43d21dd583eb09869509e509aea2d890d04d609b4458960f0f7601340248244ac2713dc279867f08b20b140dd898cac23433c196560f921a22c442a9463115e214ca2d85bd0d6a583436c813b29ee1f44881560d8b7a4f34486545b8c42185c48685bd28b546ce31d940703ba16bc8d9560b8c6e083c13b825f059a088ab04d2d92bef226c2fc95f6a39f054c39287230bf217dc33691ceac0f4274aa39406a5af142c96b55978c5e02dcacb8720a8fb114ca3e56058c4a18bc5e152d9a5b21c82221c4410885580ea2991b527012ece2de8bb28f4f04ec3d345df8bba177aaa8c3d32aa14f9e09a93e68153078c054550d83d25432a90c1472a4150f6099943ca6271514989524b8e1e492a926c057249924761e6891cabc304ecaf055cb87b6572aab2c1e92ac9527e35a949ea3d7014c8f555ad860656b2a0cc20528314dbe2b6936e8b3b07f42ce56018196546aa75c1e329d553e606d94f8abff04c40855429879a50a2086c12f0219474e28191d2a53b1adc94e55cd840657329fdc20327f557f609e82d6aa3b14fca8e53f984064fe29dcc1e3277152b61ff94aca8c7185ca31542b828e50aaa04c3092811526e314949aa7d30f7c9f452818d764a029a4c74d2691203635d880c90f31aec43c424b83f2092a437c6c710dd218e1c488628b4701242d154b987ba52e2adcc3e72991508e3649422a61f1abc987511587ba44528e4c17b1c49456e14b95b88543457c150915aa1fb04d487e489f8ada100444f84130c2a055c0ad83a323914dc613b9370abf747044538716a3231b048c855f7a1ba0c92a58c6af038a08a4a588215042200dc14b811305954e36200850d09ed221e30c8bad2bee2ec431a8745110e4e345854887910e1f7430d8ba90c322eb414095f717621d1431a85f32bf657f419283430d9a1cd2443c619175a186c5d482812bee2ec43a286350cb6171c5d58b530b5e197c21285ef0bda202c42f8887172a1b2ca3c851721d22e749958a62abfb0a2cafa8abcabf70cfc9a68abcabf30a048c355f78c362ea430c8bad260e2c2caf98baf0d6a57d455e828b067e0d249ecc5ed0be64f62afac29106064a32af9c5d70e961aac90755f18da216b2af7c0b70c620d2c39088b10f76202c12285ff084557b61f784dca34342740ee91a0a3af08148eb55eb8c7616a2af4c3ed0caa081c2f5491d825e0e0c23b839d123a130a2c4c589074d579e1eb80d70eb157961f584d8abc70f7c1e155e18dae0bfaaefc6cf0b555776025812f0ec9576e0d381b4abb31aac2c455d780de01a4055941da83a0e6aaeac0110171574e10d825b24a1574606e9276ab9f132424e55cd8b06071aae5c1f52b9304ec3b255c7807e1fbc3b2800b0731571606d92a6907f1dcc41f55c38f8a1e72ae0c14d01c24282adfc6c5094956f606e80baa1c7081c87155bb8142027c30a55b9852a00da8f5c13f23d55546aa88398ab6f1b2c90b51918e7a4642981c70f260556d686b910502b205548aa55b381b6225aad8c4b70a0a1b743368468ab5f453432455ad85220b12ad5c67f0d0e1c0a43dc49d0d8a21ec24d55a987be0efaa0cc20104550996043941884bb0994304825cab4f18f431c8a56ab071b1cac155a589ee13e42298520ab47396423b8e4cab431d2c2e68706ab3f0d14810559da2aa42bc1c38697053e00daacdc8a310aa15f2accc299069a560aacbd58f0315565606c9276ab27540c9ca84f8ab23114c28b84f2ab1f1e5c459558d8d0e0bb2ac5c303221d56162159584ab131a04176558786e61972ac2c0b71ca94ae635f84ad2571560e18782ecab031864a29549f8d36527aabfce5920fe1064838557d8c6616929fec12927f955ee88895030d2d55e624a8124aaef1d1490b482da23220b42625575a3e6537aa63d4c70b894ffe08093feaae7024cab9556584765592ab9c0c5014d55c601f83d1223155be1f0808eaadb1bac37a80f4aad7013c90155698ffe01c2ab3c72f0a3d55962c881d0aac71bbc3729444aac30f840a684850a861352aafd40b27e1557604a80d1240a550aaadc02b0179556606e80bcaaaf1e143e983008a9f153c0a684dcaaab00cc9f655538da2179a2cec59d03be18dc2f453e789864f9c4144a278a5a289c0cb5551923a1302aa7c59f07c60efaaa6c3e9074d552e1ef83bcaa93053c37e83ef09b1)))) (q (q (ReplayFast.packedGroup 6 0x567c281844b263d567e5f98acf0d6a4b3e1a4833f05164f64b04945296d31b4c148830305d6072423d869f16d24b3c225815325f64e46b52883b114a4bdcafa8c0ea59f57d49674b6988f6140c5b48bf30d6a4cd453c80b711094c7e0a992fb16ef5a945bb8adea59f2fcc5f586b506924e427c7d399263e077a5e9c15d216d11ee9ad847a8de307c43784a6f90da4d7a23dc35508f524de31a889e903b1004ac8447b88f620747c786cd266a55dc385869f0daa567c31c969914de24dc59a8b190c324b74450871309fa1004208889f2c2a0f9496992ce94df1b54269869f17a6186453784ad25ba2284a298713145e2ab427e8345016e1004208926b1c754b7635c84ad08922084429847925ba426aacfc6cd2aee5b9c3669577266a2f4c30c8a6f2b3e2284a2996d11559567e36a84d310425aec19f828b2c652f4e36a84d315b62f4c542833f095a567a537cac72e0e29bab19c69f089212b435c8d2d11053e3ea4686072dd12d7e2db914e903b11ec36682911f1e0c0cac5957705d604640e482d70586010c0d881c1037657ec85686cd16be11249a3881d1116426c2d796c325a6487e286961496bf2c645e98b5f14de59ec31285bd041a0d1405b9161243e0912afdd33503bd4d7e1a280b71c753e3e14886cd0a2e5c14a4694230606182430382eb2b225bfc0b282c31f1e4d7a23dc35508f54f2e19f95faa15b083c13a963288f71a7c23d9709215949be8c09228a15b49bc2819335215a1864389889b230248a4b52815315f542b659a8adb150a0cfc0a990eb215949be5f78619266a5c2a5bbc33f24dd11ee3668b772e1257d4ac5811908f6112c28191d3103e4d1c5e89711225f4bdc71ad12b2d4911ee5f78bc717d6112425686b90b7a11ec9e5909a96ef0a44366869f0daa5c245bb86392846468418195f52b160bac24a848903924b3c2d2808707d202fc366912f0c3238d4281871311364604b6b4e35964a2da453c820d068a18c405b8e35048a38ec2308beda5f21eda5bbd709266a1b34148869f225e18645f6850323a65c34389885b05ea226c175918103922dda5f6c6d5164a2da453c8bed2bea0d1405b85b70bc2390489092f5044d44be5f78b3516f22a148e9958b02a60d1405b8795225d5c4e074943cae23054c58c4b77ad1e48a45bb570fa1ba4d92b86c6190d3e1c4c450889b10a64604b428bed24b62ddab85cb2514f25c1c56754f983f253e2b83c3452c055b5eb8396d6ae131b341aa9576a15b0d14856570782a65a92b82c5172ca959ce14d9672ac43083cb1056dbab22181cb6d5703a076410c36b9004a9cb184c202840729ca00dab80c51728f15b9eb738b34adff114c28b84fa8597010c02082caadfb18f4a46c6cb29194e1e0a9938709c55bee54285bd15055be63689212adef07dc0ef4a538c5e294ab7ac5bd28c6118436c5461a8c2226a529c62d14a557eeafd90caade740ec81584651d255bc659292df16714da631b9368addf0f9c26e56edab76057ab75c4012dd31434ac856e796322bec8a88b32adcb1b2c28b8736adc71c2c31e90feadc3396c0bd8f0cadbf140cb6ed26d24515b6e28b918ea3b304648ec56d98b8e1972b5dcac7155a2b6422484ad0d725aeab6bcb2524522beab6ac0b71cb159ee4cc94b117a156d698291a708b2116cb3d8614854338f4777817b1f050a4e14982132b6a08a40dd82a0ada70724b4756d1a2a22b62b67c4ad2d755b36b2d8412ad9709a4b64c1b104555b1e1078228ad8b13fc92d43078522045418382c6ad8718e42d2476b8d721dac84d56c1808a010c2c656bf82861292b5ec43b2d69598e2249662ad770ec423c56b988924d1ab5bc20f2c5a06ac11256b588024f3a22bc6d908c215e2081c12308ae040ab59c5c7280d5ac6256909b2d4211a23e4c7c9114d492e369924aaca744ac97b42978822594c2094295852a182c34b4295852a0a5ab57c4a72d515ab654081dd18010b5e08a82d6ad57190c82f546f8232072417941af805a0a6c0d781d7035a181cb1641d983b251bab54c6c70d5a0c2438256a78aee0e6ab52c50326ad58be281962ea8b319fca2c56a387b21d92b50c5af07264322b4fc6c30b495a76099846c8f5b1eb40e7569b8c62219ab4cc05500ae16b2b22c61f2c895a5ea588aeead2b02340ef51f5a3ea10c2b49c1ab05dd5a460d581dead1f187c2db86b70b2d52263659488ad1b05440c7568b81d20422b44c03b007e11c2b43c8110fde0e6ab42c5b70d6e1b6a85fc35b217d5a0e0a99648ad034e5c1df567f8c46191ab3ec545086e585c1d356678ace599ab3dc21b042e00dab3cc407080a456c01b81bb05894dce3569372a85f50bc113567788a61a5ab3ac511291159ce14e8036a1371a7c84d56718da216aab37c4e70bfe0ca2b1dc69f2c7551ae1f9946aacdb0e9c20a566b83ba0baa84dc6b9213559a630b85bd0c895196a3194650c89599e35f8882accb072417a82eaacbb143cb2f965cacc712b4236483d81e6045a2fec837107a220c8e085fd065959860de8222a52f0ec494b949aacbf066c08a8ffaacbb1824a09822929ca0704877565b8c2608a295cd2b902bd5966021822aacaf057c0798172acab18f41af85e2a68f1ae49a35653886e0e9ab28c03302bd593e9ff815eac9b3b9c0bd8e2ea39347247b6564b83820b0a8e4d1c91db9) (ReplayFast.packedGroup 6 0x518438954658b7a5192acfd12d113d522632d82810a1a089cb0a922528d30844ae653c98a1a05ba9b7c7452e014d1eb1b85aca4df49bc44d53318d3e598a8dec63d23794be630c8712a59f504c20983e5088949ee03a8116a4330c541898285011e10fc32f43b38aca4cc497b42178fee0eca0ecc21703b1476628b9422a3274be444650cbaba210427f6c151289d34fe28b838096fb145ca444b759102220c45688a116d12c662db8594955b1ad48ca476b8d3e11243b54a83868a432a529c4492d6128be31986d125b9265e13d919292b712b4224869f1032214c23796a12135242699a8a82920b4cd4542488988da486427047698c26098a388c29106060baa23dd48d0c0e56421fcc83907eb0fdcb4d43298d9a146c39b42d784f60972146c44b270d09ae16b834d05ae09ac23d83290d3e1c4435a83430d3e1b541a9828d14822a843178721116222bc459880b1032214c3cb850d080258542088393084a0fd42698b19089212b4b1d846f054a0ab4b1943f58a1a18bc22986d3260a2bec0a88157016e34fa146c6b50d3e4b3c517862f0e4222c445788ad11661eec40c882110a6433c3cb850d080258542088393084a0a34b5d8449095a58ec84d934708de07d408ec11d28790a361068909120a114c9828aad02a202dc99b9597065a063c39380d3051e0a3409583f907ea065c00c879c8e230d0c38689eb13d22ce456f835315125c1c9e586190c3613f4acf432988f609ac16b8b7d0d6a0a8c1a1869f0daa0ca423a8449095a134c39188af103220844298479268e58ec84d804f023604740fa8521079e0beca1e90930fa211b4237836909fa0e4c01f836b1fda44640698f9e865311ec1358303065226644cb93c8865311ec13582d716fa1ad452988ad06a60c0c34f88b30f2e22c43dd885505220d0c38684530da64dbca34862f06524c140a88afb016e063c08c82ef0392222412282690416089a1c0c50d24f50ca631786d308a6462c405832925ee1c4c5ba85f10a1a100420880b7084a107a194d0cf09fa083431784df08024c14208961502a20f94194832d074e1c44339828f051a0e0443391d9009202dc059895b0eae1da28ecd1d9110951a634f8a830a1a186cb0a83930afa15e40d892252df5294e1a1872106a6294a5bec34313d627a459c830306a62a245be93c98a1a1004b044b7d841a0c0c148870d0d3e114c369936f181e186c9e4871309fa4c14b0a815116fa0e4c05b863128d2213c3da8793048a47668ec818ea8d315f4a3181b1244a30629e4c29111361e4c45187bb0da6114c5be80b70c6209140e482ef02325a349824b778d2a59cc20284fa96d34f2438942d784d62f4c36a8b7709a62da435a826b0d3e51a416b96bb095a5b9c286905485af2ddc135847b2da2143416b56d184d61434b68546996d22ddc35a869f28d25aecb6b96e786920d2c99a8a40adaf12b436a8b7709a611ec2909056ad772c649678ac6a8d313f423d8b7704d65b4416bc303052219e4a3482c705960b5c174805503565aeab68c30305222ddc135847b23fa562c16b82c3008606ecb5dc52109e90be634f84bd05f21b72b0cd6172c3213cab3dc1c917ad2dde1358bd316ed599e0ad840709f5075e0eb962ca63f18b438f4bd78b6620325bbc26b0a1a09ac5b4869f16ee1b4c22986b517ae4b3c57d8401260a18b40a881570e3e22c4459880b0f2e4cd42088a41084a02dc1a58d3fab2e063c210819102320ea40b9963909412f5e36984530d6a2ddc5508aad06924c148bf8151115a22cc8678797266a28bc10680b7065a22140c7828928dd2dde36982910606562c8fe812108025854208804507ca48ec1ba822b038247aa5b4c26b08f62da45e98b3896d311ec5b48bd70daa134c5bb869f263e2b7c19f828b0e2e34fc450531f895a112434f82a32bea303c97b88a11032214c69f846d2c76426c14785c12879408e0fa943c96d32ddc23d8b6915be0cfc13586d50a1a408c81e83450ea24dc45444b698da609ac2298b7708f61c349b7958b181e114c9828b7d25ee226c08c8b6896ef11ec36a8b7709a62f5cb3d8adf05160cfc98f8d3f0fb60c941a28bc69a7f1ae425684490d3e214cb3388832136305469f85af068a501c544567b88f60c0c5bb826b080213f44f489eb2c131484b074b7788f64c7c27e89e913d609ac3868453260a05445bb8adf067e0a2c19591c1114e514c91786192b3f303c60c889f27230a04896531f841a2f1e99a8a8896ef09ac23d840109fa114c2798b7d260a1b4c386869f0606562c9b781190912303c30d8b69109e4cd4b0a8a8925260e4c05b83450af238ec36b8e2096d305443c99335151202dc1a2818e84d709ac1a690cd04d522d6313859884d711ecb78869f116a0d0c1a9826b2b3e112c28193870a06054c5bb48b5978e22d423d8b6908964e1c23d88b516d22f1c34f815327222dda5b4c6d509a62da25e3c6d5116a134c23d8503164a2da65e384ad17e614741a49056916b11ec5b4834306a65bc498f826b88f609ac45a844b270e11ec13588b52723054c9c848b597e629e435a862f0e4222b48c592f72bea2faa135c2a308f61a7c27e850317e629e435a862f041a1c8445888552bea2fac2b2861b10ce09ac1f98bef082622d49124b7796ee2ce28e8d16323164744b174b6988f65bc45b4931f8d3e)) (q (ReplayFast.packedGroup 6 0x4c3c35c92ff15452bfe522834b2ed1291649f89412a7249cc5998b0f148a2d0c5948b4725d62d14bb9889b215645fc57f4b43aa722c3c9398b330a0a417458e929b2edd2ca6adb977c948b25049398b33148a2d1c57f842b168618d44a084252a725892522c93f161e49cc59992eb168a5dcc44d90ab148924fe4a09539161e49cc5998505127e14b44568b290a1a423c84a8f4f20ba29141aa8b46948b4dfc1a98a449e9f05e40be8f4f2a3e3c42594c93f115a2c3c9398b330a0a2ca42259765168e4bec5a297731136460485893570bee05e4392576596522bfc5878941084a54e49398b330d4a49945a186352c49250658792731666141449f88450a5e12dc5a29773113646044a08b292d8a2bfa4a0cb0f24e62cccbb2893f108a435458e88ad2a721414200850d08a65644842930515fe2d1cae8917f02fe398249fd273166654e458785050d4a24fc4a0918b23a61c4c594861924322d0abb2cb0f24e62ccc28286a50a6621148c587132ee617b430c8b4516862e1cb848b46a5d7141435284b70d6a4baaa9cd765168e2c3ca9c84252eee1d2c5a286b525de505c5945777aa7249ccbbe8b32aa7349cc5999765168e2c3ca9c9773113642ac9bf9769a66a2912a9cd27316665d945a38b0f0a0a2d143a884b70d6a54e42975765961e49cc59985050e8a1d045a18b450c3212dca2588a50eba14bc59987452ef959861c9921ea4e75ddc5a1861924e62c74bb497910d7a2c3c9778b292eca1c7c45888650a1224fc4a096b5243e10942a284370c92585cb0d8269074e0844b3057778e9e5da2b3ec5092d6a487ca58967caed30684bb48b4724e62c7458786bd25de2ca4a0b9769168e49cc58e8aff24ae22c4432862d127e2504212843b16861864324826906fe0c34bc45769aed22ca4bb5c5132f095da65879273163a1124352850323a6223457f94970c32186c5a18b3b087618d432c85af0bae426c5a25273961e1a94a3e97691652112c9398b4728f22bfc5a18619292d49cebb5947d16522c3cbb486a52eee474c5a288ad09924dfc522830f2e2e0d4c3838b430b5e18848a7826924e55daea3e8b29161e5e44bbb976aaf231d1c5a356cb884a505a325c6190b7a4584b65864aaf1f0d54194564f8d4e4992962d5bb2c9d455e425915726821c9441d86630bda4b12bc6c0f92f1702640af5789861643babc3c4191e115e161aa952caa830fb4aa057839cca05ec78a57818c5a4362bbfc6bd23295df65a1842b15fd54e642192e121561a6c351871f168a2cec30e862f0e9654e413d8a44aef710ac30c852f113a1c4abbcc30f0d8e1c0abbbc44b2ed24beabbac6b50e3d5dce282944b25ee186459d95f316855dc628092f6aedf1434594576d8e4a474c456576b8e9a2d12bb4c50328fa2ca2bb3c4012dfd5d963168afea3271a7c30c85032326426aa6ec1e329b95d8e1f3804500a2036c8eb57618dea120c34b575f9ff23a342328feeaebb112c234575b889e494ab88d1612417482c97b546781ce1d9a13bc20f04ee519a868c34921a15a9e1ea96a6a1ff1c3487f55e183ea5782a51c6bd2e2142b61a990ac916b1aec45a5435809a50d2954c6a329451a7634e92a8a5ff1a8497f559d80ae5672a87c03d2a1d5d660988766aeaf1a1c27957558c0e13cab76c1a10a1e3fec0b780f32dd95b0e36496c2a82710ec208841528260ffcaa69214aea710ec32f575187ce1362ba7c0b71cc15d362898380ae9718d490a52af8a1e4aba23ec04f009611f2b9ec7130e2e186419f973cae875d0c97b53b5841a4ed2ba4c5bd2e89486614082270c124862acfd6590e1a1434acf57438b665d0a986c08726195d1e43297458c4610ac32251c58c3e19123dec6390b4e5b0c0e483a9048a10848e287bcae874a948ff53b58c4a10ac05b97430a5e072442485ad10164ed2ba1c0b70a5e09143da8842a8f31d0ca3c5741a66a2a42b9fc7e70f0e0422b9ecc231446287ca588af0ae77188c5b954798a2a51e2b34c623085659a2b9ccb9d09622e4ab9bc42b0c915cd625b852eae67188432257318b5e1b5cb96865cae5f1c342b7863b21fd5b6631996d896d34b84297488b911a222c8c590ab16d15cb6212852eae571434970852f084a4c2ab94c50126a15c9e1348226921b24344578853289a149ca425725a66a2992b91c1b30af95c5e3a79716ae432ed4287971f88761d3ca099624ae3b181c209571b8c5e08344335719a66a28caa42c69d290949663168b86a39f12c429750d1a4b243448e757178876265ab8ac5b729355c463168720ae0306841bc564b8442185291fc1612c96023a908c20f2cb218dc4cb9211044648fcb80570d8c8e1914af386d8ae1706841bf57018406110ab7dc0f32c715bd631985a8ade3173c367863307721692b73c7c304dd5b5e2018410ad77457cb5d8036ada316dc43c56bb87461032529c69f14a55ac6451914f10aa09a4b649160ad431004286960e8647462c8e883230e2d4d5605b9354a5b34f6496c560988965822b4dc105058546d610691b4ad1b4a4c73084ed1cc9171e31986cf0b8e1692b31c69f2de958ce200850d2b4949ee012927aa18f18d486354898502089c30490c6a4330a048639488a36b0c948da871aa18f0a0432d962507da10fc90c9225218e0dfab04c50316e9518608b8089038d2dd65ba85ef0bea) (q (ReplayFast.packedGroup 6 0x8be3578217047e27cc5fa862b0d6e4c1c593948b17f60d1c39088b30eba22bc4298699137a26e4151874f04d6141425b8e88842f1a6435789f3291608fc983832303962dd43a7929904d5072e31586b70ace140c22586190b6e2f3c4fb8713229e464c02681cb097a228c450822f10be21941fa88671032214c2ca864507f65a2410b970c96eb308c5ba8b3c96bf00ec01f847292bf19fc984423f847e0d344af4afd9c6a512a4afc23f0cf21c441818f8f03f20dda11fd48b13e61abc33c8b5f12be307c59d86b50c5e0d1c106872111621c4418187bb039208fc134837692bf522c4f986af0d321adc4af8b4115fa09ac28284b713ee0d2c44586dd05ea3a2a57ed48b0d5e257c5a092ff16be27cc1a5822d0d5e19fc99e84fd21862bf494992daa67b142482e495f8d5e257ca458b5f0d3219e43888303267a07242828bcf18460a041bb495f93e6083435b8b5f0d5e1a641a3916f115e214c5a1826b0a0a12dc4fb895f0db94cf65a1826aa5ff4bfc1358b5f16852dd61a396088647140c2258c1f16761ad4317834716ea0c8c39052ff96be522c357964125fe4a6496f8c1ea5330a8c35b92ef25314bfea4589f30d5e19e45fd8bf50c5e0d1c8b78711060622c40e483770f762e06134913e96bf522c357869916be09ac28284b71702590497f933ca53328145009298a67b4cf4225968713ee5a3a99ecbf513ee2fda97fd2590d6a4bbc4df89bb291149665018a0729112e065af826b096e1414a4586af0d322e0460f8a03140e27dc90c8c2297032d7c13584b70a0a0d0c4f986af0d321ad43178721111622b436e918b289617cc30c895fa4b2257c4b094891701496617a862f0d6a1c8445887bb24b2064499e837e9d172cf4140837f15fa064492c4b5f8686522c3578b5f1d162d042f786b522de22bc41092fe9d172d7c1a1948b13e61abc1068e8b183e1ad4317973b0e413a2e4f9820d16be0d0ca4586af0cfe5d0418186b703420dfc1348b85266e1ee4410927d0a223a2c5ee574193e618ac1068b5f068645bcb9dc8b10f760d0c18186810cf20684285837f04d251f411f81c916520bba5afd48b13e61abc34c867d0cf659045af89bf2d9f5974b764b5f8686112c281968f0c56582418181a106fe09a41408b5f1845582635b960922de0c8e19188acad1f4e1c60f56878a06112c9c38c22ac832d0496f8b26ab6f0d5439a55398e8e2d0a94cc6b7096e141494c91d3108a22348ff85bb0b725356298852f026e03543b1548b93e608b433c83551f2b1c447ca92f1045607040ef4f9584fa077c7ca9360a87f0d44979540586a2444c304873aa79b112c28293d122160d0441b87e310321e043f7846d08d204241e8943ea74b112c450889b10324604234925321620f4421983fb2d0d40562879412951713ec9498e6693e71abc4f9826b202a4e9454593cd15214a2e33f86790a264a2c39953cd8cf21abc3a38a5506aa5c2439b8a8d0a2a454453853a593e609ac9d2874726f14e961a9901513e609ac35786990cf2307c38881c9274a308c5e782bf16854e963a78b42a6d71d1c39a52ffa8fa2c6c22484ad08f20ec457e5015a66a4052191c503064540564f9826b0d5e2a2c35786b525de46a453d88af104251f45388a551d171124b6749f38d5e27cc7458a8b15221abc35b92ef14f612dc28291a91f4322cc3ae8f4fae5a505a745c9f30d5e5d0429286ad06a63a2c3a892eb03224df2745c35306064bac13d936a983b0d243914b7f8c321c4c44d90ab232927ce25b85050d5e1a644f99709183a186438988a50eba14bc2158b7e9b8b122426949f78d6e18642db949093e7141435786990d0219e418183552e120bac0e48bcf151a1abcb8486990a0a1a041aa867906060bac0e48bcf13e627dc35b84b705463714422888d1d1314c429791ff0dba04dc06a85b90b761d8a6e2c67d23a65b8c5fb4bcf8c325a3ca4587129767064c0ca8762968f0fdcbc04b4586aa1cda5a1c1a126f924fe45888af10aa214c49f42bf8cfe0afc93e82bf09fa1444599c1a10cf2562c594d5fd02e52c7635a93cd15592c3e311862514b90afe28184fd0d5e19e458785af165216dc2de89bb137e2fd459982bf0582045458e8a44966706840b94b29961e16bc28186ad09fa1abc5fc85b117fe0c0c0d08a4502e61ab44e689d10cf20b0408a8b1dacba48ecb2d91070b492c3e30c85030e8e1ab432084fd0d5e1a6458789cf17f2301c4e889cd0342188458e864710ee1fd42bc9161072611841cb846703622ca41b782c3022a10542aa95e921de40546e28fa103c2033409b88aa96531abc52282bf1d1650147444b1d84d20c0c5224b0f8e8e2c3c35a8621163a515434c8b0f0c421ad430c86db05ea2914134864710e642ac98f4b1d8e8e2c3c31086b50a0613f43578699163a1b6c36c82f508c22914134964116d52c76310861916392c3e281973b0a06186427e8b0f163b224c43286470c8a09a4212942e961f1abc5fd86990cf2426c5e78b0f0db61b6417a8461148a09a4b204b0f93b2275435b8c010e22562c0ed81d50242048c57fd0ef22be4f3a551cbb329a929160d0837492830a042eb8660927f1ad4b3145efaa722c3c9398b330a0a1a944a0893f148a0d0c57f8b4716522c7422484a9274a211c4228819231611a438992f72ee60e4c2f78b3b168a) (ReplayFast.packedGroup 6 0x5ba46014a658a0a149410b861b11161ab423a84a909a6299453d8a99068a0d5482a9057151b143428d4a7b8856512c44e90d494cb11d4292888b0cfa18f4b2a90ff0a35281635f929693ff0fec534488b8d5a222c9838b4c91171ab418e82171856185c5148a25178a19f433d8849180e054c57e96cf1835212633f867d0cf619e490f9305282e21241f282b5062a222a4cdc5b12389211e2b2850307ea228c97b45998a06085c225861b0d32525a10bc2170d5a1abc42382170d5e1ab42cc8c252e12308430c8bb70d32140c389889b2302496c5c145998d5a085c3578599108f2fe418189fb13fe19fc42493048b33085c35686af176e166454791d3233d166635686af042e2edc281844b26764e1c59f443d8e8e4a2a10bc6af042e2814586843d1772266c5cf835b2226182435786990cf25c244238bb5175249945aa443d842e1abc21e8a650696085c35786b513362e7c5028b0d0b3225fc4be86992e5208fc5d44a718cfe4c12502c2170d5e10f45328599063a25fc4be869913362e7c4f98ba90a021c4c500c89b137f460486e8898933719fc9828303042e1abc4bf897d10931434a0b921f07ca21240b982c1022a222e91d822a909306640ce923e8b33085c357843d14ca25fc4be867f0c322ed41819709260e2ee458686b5068e5c845d49489244a0b040e0859926822e7c982850d02ae05cc1b58a008b3305449828153173d138645088531146217c35b86990d0219e42cb96650db510f63578217045a5c921fdc74721d10a4e1ab9576842f085c14986b5087a09ac97784b70a0a1abc34c83fb2e5629ea10bc2930d6a10f413592ef096e141410b86af0d3219e431784e111161c848ff88b1115a22cc2d787bb23161d74a2585f30c3214bc2129129282e2fda270c34b052510f610b86af0cf2138421bd6b5243e597c21b843d008a52e41d380292cba023c2d681fd0b4913862cc82930d6a4bbc35789bf2cba13822ccc2930d6a1abc340916725de26ec4df823e87f7085c196c30306a62122149c217065a0fec13582930e8e4ba2149c3fb04d619e410b832d0c721abc28985990526140c593884786a24daa149c599065a0fec13585130cf2085c31c96990d5e211c59389bb0525211e2cc83fb04d60cb428a8679042e18e4b4c86af108e2c6c4cd8292908f1a6433c929525ba17c445087128b330c7419683fb04d6144c10b863909c319f433d96ec87f71abc10b832d0b320fec27088471409291630c944a940b141425b8a050a4a18e4340867916d60d5428d91a12e1229ec5fb83452769211e27086af042e0cb42cc83fb140a141429286ad0a2e134c28b84b70c721a0433f8679260a1434847872f20aa0d14522884725ba581c5384a45896e415434086790a6205fc72b96072525281625b85050c7219e4593851716364b744238f4e89c30cb410b835528450fee25b82a30d3246dc270889b23020fea270c6af042e0cb425b850523a6211429791b703221edc22582a30d3219e4a25910b0bda186441b881908da04c49e69709215a0d541818711151a0dd40e4834517010fee282844b23a6442cb5284e1108a22841fd852f103211a423683d101d204c4b9f839a8b3350fc196c5990d5e19fc1a68b41065a05440a98a04865b1abc34c8599069a2d041a18353152208341518a4504d6141425b828f289617c4b9e925923ca48941b58613058205cc2868bfb089658bc8e88837108a20649ac852e851f12dc450889b1032214c86e832d0cea19bc147846d23fe408c36e4a458d5e281c50189f3834219f433d965d2cbe3fecb7682c12d6a26f6115827d21dd212634086792cd516663578a071406085c34c8679109216649798b4106061c44ac581c903ba075454889f3137a1d3c319826b0a0a12dc52287130bda28045e7812325ba2f72522c5050cfe226c8c090dd113228169828bfa937b1abc356869918461d444de8619057e2fb24f9c6af25e6085c33c871103aa562c1818b411092281c50186ad0d3203e44f98a0118461d4415f973c94030a041ba945d03320674a56808e93e71abc2cc92f31682054433c82170e220774548820d03920c0c42486ad0d32228c450889b114a1eec42990dd0eba0cb433789bd0e9e18cc140826b096e47fc36e85052e6126f661187510c4a2e0452245998d5e085c33c859890931abc10b8679109216669838599168121263578a071406085c33c871116864df40ea826b0332067425b808f20b20fac1f783e107ce51042d24599868a1c440ee8a908647140c8e8423facba0a4a10bd48b13e61abc11f9307042e0c8c60f89f113de2cec35a862f068e1c84459875d282e59f4212826b0a0a5cd2191d307047e522c4f986af05461a6433c86b70c560c8c3a7826b0a0a12dc4de8a0514022d04181820d16ea1c440e48345179e217442985990b2e1b741e785bb29aa21243dd8245016e2e125e7c7b9108e44fc9b6853096eb1abc4f9823f042e0c8c3a7826b2916190428289bd06d20dac181822d054619fc2869305170a4a4c05b8e0b1c36388c09b819503e24c724dec62b0d6e44c425b85050d6e0a8c34c88b1115e22cc42f881910a61d748ff86dd0b7616e44dc8b5f29a926e6027804d11690c8e11f948b0d5a1d4410b867f045f49f42a296b4842f4c1c11f948b0d5e1ab433e867b042e26fc11796cf0ea1))))) (q (q (q (ReplayFast.packedGroup 6 0x484498f8a3b017e22c405b88551cca151c5c0438586065c2a059c6b5155a4eeca4240afa60e03bc10b86810cf212bc45888ad10be462c42692f7015e02cc51d830306a60cb4175967b0bdd02ce28080ef0d6a085c1a4890d09fa02cc5309371174502ce20094bf109226249b888d2815f12bc456918b042e03bc97b850109fa2134457885311622a5405785b313062e844c28848815f03bc10b84af116222bc429884d115a462c97b84fd0a021ad41a5890d152a17042d7861b10aa149438e856516fa5c6c05789871746262442440af841a0d2c07786b5042e0a8c34c86790c66484c2d281c90752448c44295ef016602bc13987c30f7e1e8c1fe8017070a5c8a5bec67f0cf224a45848b110802430c27986332426056c0ab85a503b658dc2904a95842e186c42a80ef0d6a159415186990db61b648b08579027612fc0f6839314b658545844a5bae360bec1c292890f99262ea5d81d0909b12bc456918b17b912be07786b523521c7c391937f263e17b41a485ef01de12bc1968a3a895f12bc450944a895f17bc42991ff0b5e501c51c44aba1ba42ac1a48b7c81df03bc25782170c362a544c5944b113642ac42686ad09560d24392917f0c5e296a255c4af042e186ca25889b215612ac54a40efa6e203ba4c5c84d152a03bc3568b131316226c8558bf526e229a25fac62f1709262e356898b131e12bc10b92f70a0221245d2484d895e2a5410b86ad0cfe0c745fa884d14d24dfc456918b25ee14049848ba497eb12bc10b861b152a512c44d90ab23021414356933b26fe2f4c85b8a7f02a24d5a5f6d1430e492a563568a95095e2f145f68b9111364604b628c07145228944244bed952a1ab42578bc517bb085c5e7c61b28952ef625493b2895f1ab454a84af183603bc3a78a29144a52225c2c3470e4912be25780ef17071abc3a79014895f1ab44f289e7042e186c4248bf116aa45945bd44418d5e1ab433f867d0cf619e4140965906fe0ad41898315095e44f422184410cb65a642f34b8185024dec2574b7d8e4a1c8c2fc91b896eb51bc23f4b6b841a0fd25aac5010a062eba59dc50f2c2517f62fe84e8954710ec9424a95ae1203ba4ffc74f0cc11e56b088794939b22c49bf44afa27a197a1afc0e702524eba19bc34922fd062e3d287d081df1ab40778337174a262c4c7884881df062c07782171546185c356835f2896279c4f2884886bf0d7c5518621113642ac392818b06922f4c255d1a90d5a17bc9bf832d1491062e077835f1546188410b8617066e1ab45f8944b113642ac0c5872481df0cdc35680ef139a2744136c67d0cf608fcb67418b866e0d7c356937f069229fc9cc8b2c81df0d7c551867f0d5a12ac4ff80ef266a51f453a40ef8a4a18849bf834b016e22c445688b30f76433c3cb930502a205740c7818b025612bc9de912504da03bc0cb91f9023d12bea3e8b20895727fc25583b116aa1ab45098a11109112ae35689ff24ae22b48c5821725ee22bc41088b11016215434c86170d7a1124151847f08f2012c25784ab08c215e42be85b103622cec5aa96c715292d563578679086d2cee01e86212bde02dca6e842d08412c9e1b282ee95471ab419b8c03143a286c424496ba60e2d2219bc35f042e1ab430d83371782140c8b28b8c866f0cdc1af86ad12d6085c30d8baf0a0245945ac433786be1ab431091d3115a1c941a182170c36140c8c281510d325b7c225868115460cdc58149bd8d7a4bba4b5c35f042e1ab44b5898f13162d6430d916509fa06847fd965f0582596c4de841092d7112c281896b15474e1c1af496b842e186c1af86ad29064c1c581488b8c421c921afc88b06aa1ab41af888b12d654e45bd496b86be085c44586ad0d022d644b6896b0a0a4bdc44d918106aa2a8c581833702a25a9419d8b709547085c3568b590a0a4bdc44d918113fe4e145b849ff8d5a25ac4b6884886bf085c30d86ad0d3227fc5e0835f2dbe300a1afc35f0d5a27fc4af8b4893ff0d7c10b861b11161ab434c867f13fe2c4c551974d166e29ec69f8b209547186cb6f8b2c93ff50fc445484da6762c4a1afc2170c36222c2b286ad0cfe0d7c4268bc1182e1d1cba6937918062a6491483f70c6244da426c35f11161abc3568679109a08b405b834513fe2ebc1aa958b0e8e1cdc8a485150bc22a8c58dc86d1c8127fe10b884d041a0d7c30d856513fe0fe61fc922893ff222c4ff8a6586060d543a3970093ff1ab44f389e510922fc2426c35f042e186c44586ad0d3219fc33e884d2dbe27fc31e8a6521fe2fc2547c5b12935299633c83fa93ff2a1cba68a7e909b1ab433c89ff175d0d7e10b861b11161abc35686990d0219e45328bc124ca2e945478a6906be5c14b038b99177a2a8ca4d884d2e892a3e2158623042e1abc35686990cf202dc1a2820d151e16bc3de8aa2951f49945d2861b2e8a21dc3fa96610af1299610b861b11161ab434c86790a0a2994547862324ca10aca2588a3114a202c432875d2e8a14bc2d785b1094e2c6c05b8345041a10843de83a917fe2df45f04b1b96362c9c54a8a7506aa4762593c6810cf20d7cb82960717c12c6e53f940717fd2a3e5328505042e186c44586ad0d322f945478a992e0a5b746014a8f94ca1ab45f282170c36222c2b286790c6202dc1a2820d06aa1c440e482450f6e458c435922907e6) (ReplayFast.packedGroup 6 0x19820d1c6172e8a10ac43b887d0fea214c3ae85790af61b8429a839703da2eca0c6c217031a2a54077861b289609ac0d180af13aa276413641a392be085c0c692f709fa03bc30d944b0345063610b861b108e02cc05780ef05461a6445188a11136229442a885323021d748b08579213600f41cb818d1442138460c83fd0a0a1b8449894d4831b03bc0d4866d031a085c05986991142214c84d889b2302115c311845f0b2a113222bc8a310ca02cc10b861b08ae215434c857901de02ccba2826b07261914212850f0829115e07781a90cda02cc450885321362064451886510aa02bc10b82a30d32117c25e89710c36191c32280d722c207ac2bc8397007a1d944088431096e115c37044bd897a5a74370445f815e03bc281850504d62d9c057947d16e5115e30d86470c8a035c8b081eb130615e20d4c2170c3602cc34c88a310aa15e41cb9161007a03bc450885310ca226c05782a308ae1b6436d91ff097a117c49883b3035217dc2cb914f0c8a035c3c986d9097a0ff484d8c1d17c651f44d84983aae21f444c14c1d8db212f48c08be32452275a5f1c64501ae00f48f04793886225c48ee45f781de2284429869901661b641fe909b1136460442384e08b2f211c4518855042e186c05986990af2063407788a110a61b6422b845f07fa426c44d918109c2165631280af0b2a2f8c1968a768b2b51f431185f7015e2c3c5b9939909ce054c58244e1815e13820c6c847015e063430f8629171d063634c821701de228442980b31146215430d86b708ae15e436c84bd182a09ac1cb909b113646044328847015e063432284e197ce51f460e8c04831b03bc35b80b31146217c2ca83a90b2e228442986990db2129c10b8855253a24c48b0889b0f2602bc151867f0cf2543c06580d701aa453c5f384a109c204641a1818c982b1adc282974297af10ec2084b838c364f1c54a49f38c365b7a4e9c6b7291d211e34c821701de02cc5c1844d87fa09ac30d944b0a0a228c45088551032214c8b091ff0dc206c433682f52d3611b2059c44d042e03bc2de80af0166211c5e18c0518322f3c44d91812d8a2e3a423c0b3089a085c30d80ef0b6602bc4238c01177e3054a25889b23025b145c548478166113410b861b01de17042d985bd0b7e16bc05786ad054619f433d86790c66484c42389d7174e274c5f983fd17ae512cb569407060622943ae8b730a3e02dca6a90131c4a4c3444b48478cf216bc31985a50752085c30d80af01de211c13585032896226c8c090dd2d8a501c52e930711322c12423cbb10a02501c97b8a6b1146202c9aa8b5a816716bc4f980b313e603bc05782170b7a16bca038a9b260e2d2c10680af01de085c2de85af1786501c54d844d180a186c4238b8e983b48a45c74a719fde15dc7d849f3889a085c07785b3015e30045df85032ca6496c5c5444d81de085c2d985bd015e27cc61496bd0cfe0e0410b861b01de16cc05789f3177e3054a2588a50eba228442988190a0a0ff460e8a15142e10042e085bf05461a64297842501aa29c4276840d072656c42348473026e11349274c1d81de085c05785b313e62efc30d8c25182a0ff42828c1c984b03bc10b85bd015e16cc4f996bd1851307e70585431cad27ce33f930501de085c2de80af0cf216bc60f85a50c662f0c5c7863b0c361ab433f89f318321d441fe8505289622943ae838109da14bc83b84192d1927ce05780ef042e16f433c85af183e16943198a1f0b56015433f930913e5307e35794b9243d3076980944a97bb1ae495e4bd78a06141460280b304d51dd695287749703141425b8bcf114220645af88a50eba214c45188550c3647fc2bc91610dc219b41cb81ed08da5354003943c96fb1d1c5a1c355229121e62d98878952b140c97b4a5b8b664ada4c1c93105f524fe27e92f692631704486c1ed22c112be25785550aae3eaa257d0890ab23e6a1fec4b704d50afe1b08660816718cc3a79214815f0afc05980ef0d6a085c30d83fd015e09ac34c84af26a21c8c45888af10aa214c22b85b3121912be15f80b301de0ff4057826b068624348d484af115d24369839272886f51f458f42bf81de02bc059826b0d5e19e41968437057d213638f87bf8c5a18bc51c42bf816603bc35a92ef07fa085c15f92f7113642ac38f862f260e28fa15fc0b301de1ad497780af04d61efc5a1874f057e0ff49838b2a8f7f02cc07786b525de0ff4057826b069a24c449a89f2895f214c42e80ef042e1a0433c8bd72cca4a72220c137032e467417d43fd869203bc05980af04d62e0c07780b30d321ad410b861b26a21c8c49f92ef015e09ac1fe89c9138e09b21fec0ef01661a6435a82170c364d4427e831d015e068e13586af243e100414b8045005227ca059c699042e03bc0d183fd260e02bc151834901662eb44c4898713e502ce35a87231162215430d85650166516cb06944d28c604ec0f880d707ae571c52d96e687fb068c34c821701de02bc14083fd1016186c35a834926a213f4220897b12f24dc4a17884914c610945ce932b16a511063a7838487fb1ad44588c1c834703bc10b930707fa068c58843fd8c362ab431085bd116222b442a886523160696a3191610c8a191c97b83930362109413484fd05e210320d1d307015e2c2c07782170c361ad434c874f050211040d281a315ea)) (q (ReplayFast.packedGroup 6 0x306c25e847d182e306c9838b370b4e08345438277113642ac8b7859484ef4c1c59b820d150e514c13b45a79152169c33493d68b4f1c8433188a888fb306c30c9307166e169c56e9581067e1a9c44d91ad215611f454345a78c821d442d3889b2156306c3109307166e4cd45c28a868b4f02bc4f389e50b2e0c1c60692f709fa2d5418195ad17e2517cb3c81c10822487c1f2923b23d1165e4f389e5296111369838b370b2e0cfc56e80af089a305c30c88a510ae56b4afa8baf036230343528a950afa59845f84599a292077a2cbc44d182e22949838b37245e560460695f515b916568568c128af74c1c1a48b3689c3186438a427795ba09dc9178c0c889b4cd454388b30fbe4c1c59b9709183618bc1a384e117e215ec226912489c34c1c59b970918360d1c31788b309c215ee337872089c34c1c59b970918360d1c3ef912502a25c2460d88b3289e2f54a518b7a897b18b45bd447da15a304c1a4916e88af16b42d3838b2a8d11369838153166d0cb6107832c853f0a7c10e833c876738a47b9817b1dc10e8e774817b1c650e5e1d18412872b18a489c432d8c7a46fa147c4fd26a1085e3869676834b19d433683470fc244920d1c3490e4103be9ec92d92bee1c52075c3fd183612a45f440b3815e010c02082c8815f0a8c34c821701de068c0d286b9089212b4057861b0a062a541d988a31142226c42a88191042214c8c0839708d211b436e86d9072a03ac09985b32452112423c88ef076902be05981a3015e19fcba680ef034a09ac10b869905460a3a059c0ef034a068c10b8699054602cc147826a84db0d54ac540b3816625644ab826c816703bc0d281a3095a112435c80af042e1a6433f82a3051e09ac059832d1042214c23c86d9290a0ea42d796c32e9a2ff43a1974a865b069410b861b0d3203bc15181a3051e09ac450871309fa11d4057835516650a3e22486b9095a186c5e7850511462284452885510322084429875d072e2d7c23e909b2c761704a6a41cb9c4e3b7c0bd8f70801307ac13787c30f461d9400481b2834702bc1aa80ef034a068c13580af0e8e19e405780ef034a068c135823f042e1abc35693790e6e452428a85130bc2072c5ae8a6d179202dc2d98e6720c64a4c1a293a7162d072e10b80af01de06940d1826b0cf21cdc28a914926f208fc34c89f3149e2d8c0e58b60847f1d0c90b41a3815e5c240d186ad0a4a08fc226828f09a603bc0d284b7042e0a8c34c861b0a0a2f3c45188a1114a215440c875d072e2d7c1819307170216f42e089a714e62c7ca6a8345200d068e11f844d051e0694077821708ae0cb460a81a501de085c151869917be26844cf81a316c10a3e05780ef034a085c15186990cf20a3ca118b810b5e5b0c24a958a851f085c07781a5179e22943ae88a310ca3054282861b015e12dc15186990cf2138425e85e30c0e18d4a0285ef0af65bfc0a8828f2b4e5d24549428f868a0a3a2bdcb6d2e922ff225ec5170a5e2db421584bc89c35c145b69749097b5c245fe428f841a14141474397872e16fc2bc445f8c6a19620d1c4b70b7a068a226c355015d08fe0d28599047e0694077821705461a6427f84b708962064234839708da2a548db91d3113604c4422918124ce4d5c06a80e902121e0c3fd84330b7a2e0211fc1a5042e22845e741a5889a069411f9307042e115c5d68b110a024bdc44d9181264d115eb8480ae889b0694057844d2e122e8a226c0af2e12115c0d280af01de085c35786ad06aa11345cb948d0a2e5c1431c8a670bc22eec1a29274889b19e405781a506aa1a0418182ed16ae115c077844d047e085c356869908ea12c426980b317760cb45378a6688af069498380af2e122c42226c0af047e0694b848bac887b054c9b2867509c5069699a80ef047e085c983843d034a2d4c10b80ef260e08fc21e81a50b7a113497b88a310aa2194a3191610c960e4c0d884252cb6103a226c50116a106962de861b034a5d1443b88750fea462ca31916125ee0e4c0d884fd2d99069631185bd0c3615945ce8b0b14c60fdc5b5820d10d6180445188750fea069221ec43d01de08fc10b861b089a25ec4bc8848889b16f4ba288770fea5984a31443d81de085c2de823f015e1a642008b53087a21dc43a88532316113497b8b4f09fa564221ec0ef042e16f430d8a4d0c4a5b2c32242c1889e054c274423f815e5c2433c80af07f608fc46988d1058209b211fc0af047e115c21e8b5088af25444a98456847f18c40578747260e03bc10b8679047e0d0c1a2873722922c4428a85130bde16f45838b090d6e4a5a11fc0b70cf202bc3a383fb260e03bc10b86af0d5a19fc11f8b110b7a117c58485130e664ba430385e11515117e983823f125224ac22bc4df04d908fe05787470cf208fc5a242c1887a02ba11fc0b70cf202bc10b861b01de159435786ad0a2a144c0c68ba30b7a08fa0c6c15307ee2dac3ee8839031a429211fc3fb16fa0d54ac585e11635063633a84e881671ae41d8862914b502be057818d1326264405982170d324cd44248a6b174e115c5e19605047e2ec428096b125ed08fe0c680af266a29ac10b80b3132626444248ba708ae58145e1861b0aca068411f8b5b1ff62c541fb82c1041a45ac115887328d9115e4c98991291248943a781b117624584280920a889b1ae489341a98502) (q (ReplayFast.packedGroup 6 0x15c02a84a70526253c2d6845f12921ad42bc88af10a61b642d785b32bbe17ba22fc0730e4201e422f8445127a015491387930bdd16b63908520852724f430d86a300e61c8403c845f088a109402b80510e8617bc2d686c10e7a1ee449683b11ca202dc14988ca8f73145c49596df126916b63a185ef0d461c8449d807500f2129c4a484db0d6e16cc28b86d9126a2254280926088bf1c8403a807908be13722bcc62d2ee9117e49e85ad00aa489c2f787930e7a1a8c390893b08be16bc2bc885b293624b428b893513e624aa2bcc61b0d4621448c5857925ee0e4c27e8501081a100449a47938c361c8449d894f235222b48c5944b125516b649e861b0aca1c8449d805700aa01444a3862308561e4c4a787b90bde1b0c2d585ad0b5e1bdc31d97451caa41bc7ea88cb10ea106c11c886a8f73186c8d485b12e8e22c23c9c7211276251c215893d00ee01e43a185ef0bca16c43a0908a8ef701d403c84dc8e4314fc39096b512691c86390850312551d7e03a807909b11d0e31c86c92d311c86493853f0a6e1d0c2a0854300ae0154012802300a2129c3af8e4b183e05d46fc815f0a2224b41d885ef0e4257c23afc17b1f2210647cc474380ae01440298efd1e0a10646f3472180a218ecba788ca8b9b1734b4f42b38f920aca337c0432a5d141e23180a7107e141a331c05300ae1292325c96912ce00da279c34b2b2d0a5623b8f148487015cab741a392d62f040d1889b2156090c61583490c95068e0d18a1d14362f3c9e88c21067e5a5a121c4f302a2090c6018b8d0cde2a6431e8357291a2f9414a87212c3a309c35f83b103462f0433192b127a11c86121850d180519be1218c0309e605441aa85e1045a0d1405b82951c5202fc43680d91dc205d47b945e1adfe181ca46429589e605441218c03143a286c19f8743052a2bba279c4f30486300c2f08a990cde1c8428b872f25262e341a280b70e8638a2390c66f0bc20d545c68a9925260d148bd466f8cde178454c84f30486300c0d185250a2e1cbc5c68345016e37d493580bf1e7a03641328f1f0a5a3cfa337c243180610041218c0303461494b7f8be509a64e747a545e18cde17841218c03196e5b8a2f0c24318062e3428b8be509e61cbc19681c90bc21afc1d8839510c22094331466f89e659541218c0309e213b4397820f219646f2279c4f30cdd1786b978c2689e713cc5a18c2689e70d14106822d034614942c78b8d016e17840e484f317ca1c84411885f2936134c9ce8e5b29fe43da390cb8d17ca1afc1d8866383462f049ce913289e7090c2798c028bc3090c6018b8d016e18ac11682450f7221741ca8be509e75b6cbb384fd2d1913960a093948487090c57784e5185617843908b4889cb139419f896a89cb068c28086631692084c1a8917302a24c8c27984e48cc7068c280828b02a64ca41a2866287eb19c41fa466fa6f22a622f0c66f0c9622b48e98bc08487090c0a890d702a62d22121c5e10346140450e8a1b2962308435193250346140493641a3943a286c13b93071692068c57780af060656b4a2f83070376070457f41a3848609dc0d18c030e430cfc8684601a3f6131a2dfc0710eca1ffc3bd95d50769090e13b8c2b06aa16fa11ec2430bf208f22f0ca1d1436186c3af45a78c5e169a279d12b0e41068e28584f3185617842888b8d03462d2450e8a1b25ad068e5f2862d0d7a068c30088ac8ebf52c461045e1a95213cc615815d16920d24a3e8be50c0222b4a518b8c89ef02bc0dd95ac89e71d1c27986070d9a1cca279c5132c2e13cc8d284f70d0e2f943a3873325d22e3431e8c27078a0ec454c8b8d25264a8a2dfc7470e3a1b342df8839101617845f28b8d26f21cdc39a91491532144c30e8c2718060ec405b83f70845178628a85e08e871b3419f8aef015e0a4413683032bfa0b1a390d3330e2d1abe1fb975b24d2108a356c1771c7d19be9cc834b1531192e8bf8b8c8c034ccc300918b215218048c590cf0c962bbc1458325068e198e99a8a988c97287450d94b1245e3082300d18b10a2287450d833f15de0c0c05782912bea517c1628c21036206ec30d857d22be17de1c9893f082517863a3952c8b7f30ac2f08b490b7e17dc2898153180516fe2df8c2a8bc330ac2f081510b7f16fc2fbc7470e6d17863a393a68b7f14542898be518062e342279646889b45bc8ac880c87f31af439043958d7e0e5213bc44d17e21c344f389e504ee14341fc861b0c32303449b8c1687f327944f3844d17e214342df90c302b6055c8aa8277260e0fe459b45bf84ee11345f89307166e1a441fcc3f92dc62b74b838a86852b02bc38684530a2e1b2c14a96fe8b2f076caf8444d96f64c1c59b844d10765a0c5d745958aca186c8b4922e8af71d7c19543f9a66a09dc543857b17e2487c1fc8bae8af727944f394b1181a186c2b29307166e06345bd43f993ca279ca588c0d0c3615949838b37150e08342bd83e5282e2fc41fc8b7a8af702bc1d394c9071251ca25ec56f0ada179a23ed19d032d09de13b861b181a11f460b8c1b260e2cdc4f382810b2e2b7435393712b3e2a1c5f8834716aa4f2a13bc47d182e09dc9838b37067e2b7414092f1015e279c4f283032bea56b41838baf28be30340e086a523ca457c304945d295a023c21f865d282e103c2d78bf107262e0a13bcc1b0af6) (ReplayFast.packedGroup 6 0x11d408f478b840a35240e88d15026600ec4d38a4f0f061e2c4488c5d00921d843d08b5f19ce0abc084801303652d7e1028d490f16269c0e8889118ba0414349867d058e07440828b171a0e012468a8133007615b416694cd19ea35ac6a74891949e1e0c02981d11a2a04cc5af8ce7008624a465780e9112204225afca4f0f0608146a4878b134e074468a813300760abc084800700264782527c2051196293a5aac1f9163709348b64a4f840a35244d381d11a2a04cc01d86850c0619f488c804f009a01246a38cf518ba293c04683e107c645b46a58d4f0e0a093436b8d070cba190c0d14a4f807608146a489a703a234540999119009e293c6a349a7878e0f5c1e589a71a9508160e88205195e03a468a8a5b0caa50f252dc1d111223452102c2051996182c0b18412840b08140638a5a840b074468a8655040a22461568d268cab15b42b781e103ea07c46a78d070caa0fb42f24205840a34ec58d87c31122088c1b48d5084471834111489183a204142b68b171a0e2d54166889119ea09bc1168235254e31725aac1d1020a25e258dc1d11a2a1f3c09982fa8df304cc0f682af05f508160bf8a5a83a31be46838b1b040a07448f98c3f019e029c0498a5baba2317237ccc3f0df2296c0e8836d199604c49f246f9819a1be252dc2a329a2296a5a7c251254d2c6e58d8ccb03a247cc6578c3f16920db46834b49819e537a58dccaf0262349c07481d10efe042415182b129a2339a52dcce70562349a102c1d1119647cc1028c5d2a3630fa102c20519ea07443d088cb14b601440e891f3008653441518c3f27ca537c0948caf1252324a52dcce729d6349a465c78b1a9108161698d3b05b2324c0fd916d0c06183410288ca83a3180c30681d103f60b64169820522da324c69d88cb84c605f40c18ccb2b2a32ba37cc36d19951a2e29f84d48507039c094811e83a333d43458d4d05aa34ec3d5856d0ade0a0c0358131026a332c6a595612a22351c01581d11a9e1bf41f7952283a355942c88c5d03a20364a19428385aa34ec3d5803b05061be44658d4f14b62d1458d81a719ce010ca6892f31a4e2d2462e80c5187d2d26029856f0ae224a465783210bde16446a38b37892a0f1258dd447039a317411680be91970a0c16a8d3b0282014c02687ab0412232c67381a7288e073462e822d046602ec683801b057a30fc1e38b370ec1232e10480431a26023c46583c71a921d843c5c0d1187d1be60f281e91a0e1be46a742838282014c2b6856f010e1e2c0f181e503d2339c6838d4f05064a7a3c5c0c3010e0b5469d804d0f5615b42b7876114b6353ca918d130dfa339c6a581a707ae511c6a480dd18b91a2e67a804d0f561e2c01d86850d261a2c2b7867d19260bcc09480e7023e11d41b08d0703ca2d2404380c3163649343b08c5d1a8e08d41d793c496932d241b18c5d02f6332a58dc6850d261a2c2b7867d010e030c06e924d16361d825a4c363199605d493b8cae840b0814169916d05b2093469d8c93030e31725a2c04d03d21d8237cc56d0ade354437c94e8966f03440628d4918ba01448714b33801e029a58dcd490796351a52dc3c714b60f3c4d3c9a71a8d2c5e349867d058e4f5257fc1e703992bbe3a6920e95bb16cc2d881a295332a640ba817718a52a66645818118ad254602085730ae20264079803681671a4c33e80b312a20b1a545ca6f1aa52a1e54383db07b23582543d3c31add29be6b3859119f128865108d8094db186c351959b25ed296e1ea83db1a95293e2b78571077d20b623b882c944333fc2c88d5c927b5324287893c943b327c0ba8cba8eeb1dd436d4a1b991231540bd8ca493ef07f40ef49e78d0a19f438286510e0526c60f880d304e50a0e02181ff0505269e2b7857109160f024d0c4ed0a3d267e36b911a84971a14349856f0ae60bb412593da93070abca1e49798d2619f4163496b8c16104a4afc0d30881255e351914e92a303c4851493f99ae53b4662493d8c1624de1f2841092630034aff492981f253ca477d30d11a30fac222486190c209da465c3ed097922d65798ae70b662bb2454c6090cb521f628a873690c309ac5d848518c324592424d1a922b222d2423c26b04ed20fe7d3908f0a5a42120edc03503b60efa411c26b12f1203629585292101171e1fe86dc88bf59cc86242938b8e24ec2538293099251f44a4892b126a117c34d850325de253c3a194790bde27dc4a344afa106397420c9074852701d403c84d90526171c49d84af00a2015c493874d0f9112be2e3893b0aaa1094028829300a612ba3fdc69b13ed1f26844907b08323992257d783095d171e292829300ea015c02980790b8e24d43e48453094a1f8636284dc8f9314943dcc07500f21352390c6cb08a6198a2e3c9270a0214941498057094e0fdc390852f0856251c3bd894f0c5a43648b2892d0c3624f42e385ef0d761e4e977892a8ef701d403c919109b91c861fb805700a6211442191632156494c8d890a7088e24b44a786cb09490a4e14989268b5b46a42f7429385261a9449542938e420a4c49d850512550a4e2538721127616b4149857500ea015c02a80790ef6226c45290ab0eba14c429780d50856251c2eb96f509aa24ac2f793a5235224d428b894e8ef71c4c30c95f3128d16b6390877a88bf1ad435b894f0e8617ba149c93d0d46)))) (q (q (ReplayFast.packedGroup 6 0x31f40b28cb0955f102c5578ae902ca10d43218cbd06de32aa557cc7f18d210d420c864318a249e46394a8b9122088c09c82f512a201c440a8a8a92f31e8c0e8840b150e02cc5708891044604e401d87650f3625e2545c1d10816310421a8643189a0dbc61c4979832e088a000c891044604e417a81d108160114a64807929b625443b0807123e620542188d531882537c65980a72ae6000462f84771252325a4a8c03b007a00e45578c2e9123254416c8c948f1707442b79115044607443d1840b1ace035409c8a871ab6013c62580390ec247cca648087014e55cc04880bd18c502ce3d180b30f162244625493f81d21d9a448c1d10f4602cc3c586850cfa1c14111840b1886310461d86d70a5a2a2a059c6850c1a1a4c2b6856f0ae6078444881f303ea07bc0f48d0319be33bc0e38b1700aa2d5405994f4912307842b685731a3e07c40f381ed1a1a33f4675805516aa071c58b824b01670594059478b9122088c49f81d10f46102c543878b0446033401c81d10ada52e4ab58d5a8f1707443d1840b12f2224411180cd007224fc543878b2ad6345a574cc7f02ca32ca545c50f04ed25e644882230d0a19f4382893f03a21e8c2058a870f1625e436b893d04ed25e64bc8d549123088c49f81d10f46102c543856d298a224468d8979297235524bcc1f5044603344bc4891844607443d1840b298a358c29280cd00721a1433e8705127e2a1c02286910ade14b468c86d703ea1ddc2768ae11aa6013ca0580710ee220c457484a91706532462f8079011a24a444884a115162f82574c4c308ea146a570c78b03a11dde11181d10f46102c066856f29e21ddc04a80392abd2ac62b6856f097a279c2f24aaf986a535c61d4a6f87ae10c48ef84c084df065cae1826e94af013c518c3cd24052546027804d19ed24fe09c81371a351e8e3d181d0926f2eac2d98ba891231a14349856f0ae6077c12c82ec8f47182c49b94c88b7f07c4a1e4223844616fc306857186e6089a11bc6510889088e2df823703a215b42b88c572a9a2cdc66b8951198207bc01e8ccf07b2088cadc8cd11462331449f80d711221e8caee8c8b05b2330c9dc8a4f854652d2448c891194a1dc45a48c309463333c51880d1186128c64a88b55044622446188cc3009a329466b8ccf07b233040f7803d012a28c49ee8760946356e4668813b06de331a111ccd7199e0f646358c3101a2088c5188133026a331cbb18cd0946325446608b551986069c0268cd703de00f43b091f31462537c6524a3196aa330c06d80992869088e4a88222927f331c66b86850cfa129c36b8705127d254666b8951198e07d459b8ccf07b215b4adc8cd1027630c4a5c80d1199a25e602788aa927f180c49f865d0345254666b8b37199e0804a6894d7054631acadc8cd1026a00ec1ec860d1862089c06893e5168a2c6c66145bf846e33646328d7d0342036405f92770d0a16fc874851e8b7f14348d3423783a208dc4a881a103a253241f2856f222a15c42b6954d149e0234adc80ad0b7e357420c8d688b7f16fc34286030cfa0dc438295870c0618342b6856f0ae60dcc1b5897904c6071c6378ae115ba2ba45758a3115b210ac3128a558c2e5192527cd670832356a4a8c56f222a333420c8b60846f07442b7823712a24454666495183a22cdc5274777a22a354a11bc1d10eee2d8459b82370b7f059c4a8423796be2cdc1d48603015a18342b78b811a7a08dc2df8a8b19f2099c11d8a568b7f0b640c38c96846f34f463f803b1ace0f3c30180ad009218342b68d1903ea04cc5378d0904c631e411b85bf251e16c452a4a6f9a3231fc6b380450d0a1a4c2b6856f0cfa2c5c67482c9055e2ac455788f914de16cc0fc8ab50e0a0f9c8f84b83aae631025c0c36b1ad12dee094946696c70f34ae44b61999e2cde1f294c88eef07441e58b3716be1094adc8cd919ae33440658049186200e404980a70ee21ddcae58815198e10cc1b7893e96bf15b42b8954c966f1094527c95102ce1834349867d29de089c1b682c692a3182c208478b8ade445232ac13f272907466a68b61195e074462e878b0caa150ca8f8ccb02f6324a0e8cb37192601440e88c7b12a2293a59bc1d118f61e2c4658d4c949f32bc5af817519951e2e3c586551a9a15146a8478b9a962d7c665878b0caa14940e88c7b0ade15c46a4855d07ae03545b08caf1122317461f95730eee20542188419149e351c59b8c9296c305445af878b02dd2d7e0d086548f1719543c58d4c8cab074463d856f1a9a2d7c23a8b631a962d8424a8d47009e0f344b5816502ce32bc6658c3f027200e406694e10ee247ec3b282050a5a35246a886551a2a535c16c90f519b92d865af8b630d0a182c3488c9309422d8488394ce96e71a143488b6780a6015c2504b6396be35342448c9316c225aa4d3c9a704ed2d7e0e88c7b2bfa324c5b08b63234e05845af4b638a3635325b0c1d118f6059c5afca4f19952bfe0a48a5b87d6136a527c1d118f605d40bd8caf112231724d3c56d0ade30223d7c12d15fe0bfc3d787d0919703c4a88489180a22542102c4c107fa13120e8c1d104091e2e29d8d5083a3074468a810503e207b46838b1719cd081610281d11a2a04cc3c58c9301ce296c08488cb01ce012c6a481d11a2a04cc01d856f0ae21df43c1878922320f1c1e58d470782) (ReplayFast.packedGroup 6 0x27d430d8565003e006c00e80210c962b84473807d0aee01fc04085950a4a2df41df85e51416208c0d180b1134a02d6365893081631adc46486a7003601ec57080bb0082010ca4d83b110b6217c6df8e9d1c9e3edc8c5889305520ac405a80b1055e1b7c400871b089e141a411d2330aee01f42ca8b7d141601fc17880810bca00841df801f003600743258ae111ce01ec05d8bf1134a0ec405b8e4e8b2b48cc17889f5003e006c00e80210c962b84473863100f6020422285948dc30cfc8da42f1a46601f42bb807f01022d0c58d407d8aee2324919807b008a02043a38741088a01f40d186a7082a13f41788987081e0ff41f98401138e112c85891d3106e20ec4468819114a1b8423682ad0e2d1656022923315c2239c4648be3128a103c19f820d07e61652178d23300fa2b8447388c90b5e162c4fa861b2e0e2f7a03ec8cd00f6020491985770e8e11143a088c900860114311807d04ee1a9c30c842b05e101f62bb8747119a186441185bd0b5e2324350807b010248cc222807d0042011403f94410b16276c4f796c3077a0d54a4692651375208e46486a1119a01ec04092330aee1d1c2228741008a105427e871311462194ba28822919b48cc4648ae1119a259c30c93072e0e249234cc043008a01fc0408ae88aef2324919869900f6020450f896f0d4e15dc4f4844508561a6430c8ae111e61894021804505e3105427e92f911462194324826905e11636309840e8aef1a6402289910aee140c90f89d48aef143c34c9233143e232447f8907144a01f403d8043008a01fc040858d23b61d3483485771f75241e34c85af0b7a162c50148ff8d321a9c57088f30c4a23fc8a749018d4e4be247fc2692cb123ee30c970691ef1b04a4948c9a466245c57088c90d32248403d801b010224443a087471236241c05d844511ee10ac05b926511f6394c480851711fd23ee34c892112221d1c4839233122e186453d88fa922324444839233122e2b84464807b0036020405d84452b0a23da488cc030d322484498891098071a643668920922323fc57088c90d32248403d801b0042020405d88f716fa0ef492a891097e31b0449849e58d9a56da411c82313c927be4f78be58b7a16cc5054b8585560ab4742458b808601142c54699970a1a64310861900860114115965b04d2104c20784fd084a56bc97c497d867e169a178c2f1081d1a6634c86a50d465b044be4be38086084c11445a7868e169a5c2d2331709173631985cc970b2e144c345a7841a169a48dc69b0d4e246a5c2d233170a226c86e8ae111ce0b2c48b8bc117bf4c1c4a24bc1868e4e025c2cbdf17822a545c289c697bf068c35a8b8525de271a5ead14325f12f262858172978316344fa4baf815e4b925c6c6210c8d163602180450b192dee0258b7a970b011490f4b83809649fa4f7c5b713dd26ee4e385bd13751dd634d82b1055e1dd25c0c6190e3110f68d785ff08792d860c08ec896bf3d541588f6696ab3c7c9d58ec0969f1a9430c96de968b186453d458d8d56163259bc3b122652c6e021804515d35b042c586ab0bd1085e36980af0522085a570c2752cb10b2e057829105952abe02a80530d2a1a1c1794a8b80aa0144309860704cd2a1eab9841923e909560fe83e30b3e17920edc0491bd201347689425193a326c543808703b6095412d86152a2a501c92141db809237a45438085010e01347689425193a076c02492f51bd1076e0ed81df0b4202740604a87809237a40268ed1284a327454380bb005e00b404d809d0b425a541df4a87809237a40268ed1193a326cae980bc943b00e402494d2934f190c1ec928e92d707e41b382e892bf07c44af493d8a0a5dea498c35510f91e9e36b87a6925300041c9860b081d069e000839312d501a60d380692a151e8e12880ba8f1747cc3bf8931014d1dde06981968ae74e8ca6f4223879644620e8c3cf223102ce087877f2a6100060e895b903a22d7c2b78573000207840598d6f03d257ec67d40b380021e2c0f48777016607443d1840b044624f467c852d125124f611180010f1607bc05981e112a207443d1840b03220b6449e836f298525463068226927b15bc2b981df05a6088c0e8893d19ca05f4646493d9a264dc449e89a6925324a46768c8f02ea32a40bd817d18b22244679492980d601a416c8c71186e3374a6882a312511e2e3bb800100d601a405981d10f46102c11194c5190a1e2ca6882a3189624a69f295309123036c5a7478b8446337416982d91a8605f464f4777800202cc3d1822329ae33740b282d9143a535c66e82d903de32340ba8ca6800307442b694b901660bd44a880011886088c0e887a30816358406a8a8711221ddc65a817529be32643b8876519020c0ca5a477783a21e8c2058a870002310c05982f512a222441118d6101aa0594640921a800302cc0e887a30816088c0c88001298614b43bb80d306de34223bbc223000202cc0e887a308162a1c57088910f1604e4545803b0ec247cc0e887a308162b84111852d1ac6149409c80450d0a1a4462087772ae613b462f80511252128428d4a8b8446000429680b303a21e8c2058a8715c2224409c82f515d225446208979aaea1d82000c1d10f46102c11194db0f4607442058a8701661e2c57080011122088c09c82f512f22544545876100e247cc40a94df155e)) (q (ReplayFast.packedGroup 6 0x1fd43858a0911be258c05b8631118a00fc01c887314aa27b4a0b926b10ee36246c6840b0e56227a43bc0391b1d21ce4b1842508565ad44ef47f59412186434d88df142a18fc35a834b26a21fd443996cb13811fd630c896322ba22c442a8c6513da21941a580b70c621c9c32283f30b5e451447e85ef2e0e243a03ec8df00fa223c3fa842518d213f498589c110e7140c4c047f58e9a282430c896311be18c443989ed18ca213c3fa90ab100a21dc9958649138209a48ae8a150d8244b43994873941218644b188df0c622bbc2d7864510e642ac402932b138231ac8ae8a1498d71d342898c6386aa4d3a577c6ab15dd223e50488df12c602dc4ef842b111e1d0450a937f115a462c5228980911f00e46e0865b807249ac6c7407d80fa186caf989ec80fb01f44ef865b1136512c4c0407d8e96231401e803f00fa223c631465ba1561d2c8f3828112c602dc462803f000200ec9bf8a150c6a48b432d94952c4a0d0c2ee85ef087e216cb0185df1baa04544874c6991be258c05b80390342143c0b792931b15223e27e971e80fb0a0403e85d703861984447844306361c1a632c03d007e1a8c2be4c6394da27b262fc0cf03ca48145a44c5da9d60ac43d287830211090e156943c8037006c121445f8036117a62cc01b2939315e00d967c98ab006c90c4c5380365222628c01b268d313600d90c69897006cb5d4c4380365a82620c01b2ce530fe00d961896ef006c5bb4c3b803656d261cc01b249530de00d961a986b006cb3c4c31803643ba27ac01b09e930be00d92d68887006c2214c2b8036583a613c01b23d5309600d94b09843006c8ad489f8036227a60fc01b2b390cee00d833a931b006c4c64c1d8036438a275c01b09d5306e00d945c982f006c9244c138036428a606c01b2475302600d91f090e3006c438488f8036223a142c01b0509300e00d915e97db006c87c4037803600da047c01b011d17e62f985f917da1c4a5f8c45908a60f125f2c63d0c72077a2ccd3790b312f8e00d83eb23852f7e92e818702fe3b325b1c6c52ec1088e02782228f1703343c54045851601125a1c04f16c51ebe0f387ae93e71aa44f94b1b8d4a5b7a22ad5b908a92ac61f68ab088af181c22b41a58c5e0692502c62914090c8e3528322821304a40844b0f81d22b8a3d1c0db0f4521f6365887c84db1b34136432d86ae0cb214ec621161d040e14e8102860f02bc1834ae9815e4c6a570c0af260529ee05795ac944f02bca2f4a25815e51ca163c0af058d1ac605786b083b7012c0ed47218a2e1c8250fc0af27f51ef633d867d0cfe19e4a9046c98d921ef2508c0af25511a76057869c941700b4b5b4a038c0e4b3a4fdc6d12c0d27d61fe973893df0d2c8bd49e98d4e4f2a4edc50525d9275600d83ef040e47c2084c0e702110086ae38771014e00140088020938f167c92649bbaa0652da4d2c0af2a25088e06a822293233eac830817f1cc90c968c590cf0516514c2f98324930f0bcc17580fd2c4525be7888e6102f63e9a4b3c6cf2d312516280850512ed161e2c38a22926305fc0c38ec2924b19e433f84a08f93505c3e44917827204dc36e49078d6a520498f48ed88ee55fa473c05700a6114cadf47c980a2014c28f87c911da239c4db895d120e23dc48b917f115a458c4908de902ea59244bd492180ae014c0bd891b9dfe1064783491780a2014c488c17f02fa37a2483c05700aa01441b9836b246e09741a588da91cf015402988e700a2014c4ac85011cba3c3c0bd81871f4a0dac82d48e791ce241c47b836b06e20ba2483c05100a614ac47fce5302f63c1a47bc05700a23e6c70684191f2523ce2938f9a91db147c4f589d912e6239c27f89928f93147c02b805111da1f2484a850112b123b628f805700a21f244ae48e780ae014425748e185ba1a5a164c0af0591233605794b491930504a8193f29127006c872485ba48a02fc05e8445013618dc30a4823803655022cbc03912f116061c183c907390ad61008697056a4fec2c085eb2a4618cc2cb46f584020aeca52942a88ab05241f384dd09aa1bd437586fd2ada5484a1584550b1120060a6854309ba1354375956d090254823bac0390dc31d9436fc7712ae51a662ab940c8bcb0ca428e45958d8e1c122c5c6d30a3e126a2bbc087010a17a2283c2e926ee0bb2273c69b0d4a2e92239c69b0d4e45f2235c03b00723642162c0af0589100e1e98398877f04d406a8a2685e30ff442384a916410b2e239866708d506b63ef91c11076229c27385f10e3102c61158227035a071a040c01b21de104203fc01b01c6438c8eb870080fb175caec407b8036014c90440438d4a140c943962e808300bc20196d72982104a010c03f07a24b0200dc2cb0035007e3048228803b0aa4733401b8aee23245708041008601f400e80b1229202042c5807b0036238430c802111da1adc75487751f79006e040801f00fe2b8403e8577016245240ef82a90035020603e857701624524919807f01021a642f242a9a0c608ec7ef407b80fa15dc0589149003a48cc4f78021142216c44fd4021816201f42bb92330041006e570801b00f602ec46480410086384c6e982b11c6102c61aa8576808b1a9c370401d8aee0d54919801d05e227d42bb807d16862f940d1802180f60114040934f11ee181ca2084130a72111200ed23305e2) (q (ReplayFast.packedGroup 6 0xf641e5907c99d306740d088d099cf55cc70f419f833e37fc0628d9e99c7338c7034ce59e4a38440c08ecc99c724c47bf4cdf82f6387266ece5502f63c2266cc137025639aa641c2d51321311e6238e828c1f320c3078dcc833f03340638d848337066c0cf808e99af14ac7fa4cd39c3e3d940bd8ed699a3140444e449b86fe053424d4ccf826650e41804ccd843649441304ccb8192381a0f5c1eb1155331e06480cf1b05331678b817b1ccd330e1ed9072998305ec7894cbd82f639ba65dc17b1b31323e18b8750990705ec0bf8e6c98db05f46f54c5f82f605fc7794c479ce205ec6ea41d1809e0742059c131016530ce1ed94e28d071904222467baac60492307c17d1b9d043e099943b021d129635590c88003183c00084a51afe14946b28c8301aa14b42958d6d1aea0f840a481651866338c65c84d518921bdc37d848b1af63474a7081db026e1f943b8460f800212946bf85250cf635942968d6d0df6183c1b28c9d02fa350233dcd1d000212946bf85251aca14b46b68d33055a19ec64e860f27ee1bdc07290231af519ee69982ad0262269c0be817b02ea1e146a08c6119721f4c44891031a15194e0ba8cb88003000466a460f87c2122c0a184da894b183c33d80011afe1c2c2928cd51aca356429580d5009e0f2c6ba84a506de347409b86531af607d434186d5223630ce01c8c488d071a3434184dd2d7e134a329c6530dee1d42252cd651a16129468e86fb254112966ac83cb009e0354346868303e204dc61984a50286137436a8c471906059465c85971891311e0f880d50d1d30ce06a81f11ab20f2c02784d309aa1b540a48c830d1f00ec91a460f8cf60f9c307467b800233546b2852d1ad9181623b89a2800335fc0008d650a4a183c24f8d6d0a4e35d40b181671972320c6248d3301d2034404a80a70ee21e0457183711a39127e0a69544800334cc0008c3302c61c3438780f92c62057a24dc19d011d00060008d7f06e20dac68e8cb9190635041568133064100066bf8c331aca0644292800106e6127c34686830cc6126c1b8868f0d060bac0788117033a0b140fb808e89371c2c34186050cf6126c32e875106e2132c3824c458616023a24dc68d0d060fbc1f1849a986735fc1b583710d1e1a0c176449f8d1a1a0c09f814d093d243e1e8955c891b1c2c386851c88d70f441c1890e80031234000846b19a60b9447095fc891b11ac66a4001800211ac1b48faa80030004235848d02ca0b541708f9f1b4e3d747b18f231eda0f5c026813b18bd12366478fa488d711ac1b581672126149c84a446b81e204f4888909f02ce0dac2358d7d11c111ae21291f6800300ec01f803908d612340008c3311960dac6e548e1a96a02bc4704c3380760dac753848929f90006000836b1d45000609f800101e20b746228cbd1b8512362358039007e14946238da31b4a03c4439848d090658e4057803f000200e401e8c3318da367265bc0af18db0ae434b4c4788d600fc000803b0a4a31b473e8e7f02860f9c7408e8309125444ab184da88d7149c65b8c4708d600fc0008039027a30cc6d388cd05ba55ea623ccbb027e0b7401f80010072059c6e48c47197b2334abd4cbb807200ec65d4cb7807200ec0788cb719770dac6ca4cb781e211aa65accb5196e07cc0f28fc6996f32d47df81e91fc132d60f381f503e23f0a659cfc903ca3f8a658c1e903ea3d6a657cf5f03ce3dba278c61509e24b12655d4110b0132a60a1801a8fcb07d4b514321ad160c843c287e5068130e614c8c38994f1b3c2504ca59d663c7c0bd8df4993f327c0c281790306376264fcb5502ee05d46f048e1890623825b0cc9b16c205d46f44c9b9e462d847064c999c3e10647f94c9783da07c47d8402187a2008264acdd51ce606047384823829603844114c93841e15b430a4c8f8a4e3e7a646c099013e098a645c03b29b10ef606c962b077908de1f68236991306ac12780551806592a642d445213d32060a684d496c305dc5b04c7f9be23c640bd8eac91030ec4440881f226531f606d808e98f73dc480b852d202131e6029805505d131ce02a81fd011d1c9e05b872698e350848444c6f83ea04dc23ec47d060131ae1d886ae98d33adc0bd8dfa84af095c922861498cb0d1451b4bd586924302577c34902a6455a50ac3251159283e28a8747231d28260f89202913b14cc44e87188b8f058c7b243fba8ea20e21acc6cb07f5099e34f85c6843318ec10c835903ba0ce4b16809904cd005e00b81ce93db2f54bbf49df87d227061c483a6930703a44c149a781ce2b8a4c0c039019e4462192c33f0649258e06a86dd0db2245c97e490fa83e550a486c56d0d561a5a3e1c7c30e461c9441d939291bf07d448648c585220b12447c03b0262034c3ac487783e6269a439c1492a89172636185c90feb1aac38047c391662294280938e8ceb19d419340b58e8e02d23d6c13b0ec519de08282f5058d17460fb969083ab07542e896f88cb7596c2084635833a06642ef42cba936456492b427381ea58e2120c44b0cee48a203ec6c52ce90196187870680c300fc01d83fd0595000e99a88df12c602dc03e8a0f0fea18d450a834b0c82258c05b863100060184032857911621eec8f2820b0482091413987ad0f8518d63a286350cb658923fac963141218643fa89c1163626023fac07d141e) (ReplayFast.packedGroup 6 0x13d41c08751037e051c6478116837f1a54a06945907da08dc8e68083022e0b140d581bf27da5c749a54f1382fa05fc6f24c33827630ca788c12d1d89297e52f84b7095229d252fca690962297a787d18b179d3c2635a84b716d13b462908ed11de53116782904d0a563e02186c30d188923ce29088f29e0b4154827852d1f053bbe35a94550db523ce4798f0497373bbc784483f9f0a415c294905a81d703ac5cd84b109522f12406c80d107d3bce77990949e1340dc7bc852d20613c167828fa4887310fc21c808e9ddf3bbc294852b205d3c1e10880369e0b420c296908c9dff07cc88c4efda7e61652406c80d1f46149c7ce48f39dfa23cc7cf4ed188021c3427a82111da13bf6294852b20fd3bd6254957e9de73eac29490929ddf3ddc2938f749dd714ac71c817b1dd53b7670681871d91197e303865e9dab0d548a48d1b05d207e41be4e9d86923a72768c4110c9e185242dc0dd10b53abe83d90990b223f72689ccf71a6603e46894df39d5e37cc0bd8f1a9bcf379c0be817b1c79379e777817f1bcd3b2e6f682351da536c606980cd1b613b1e0a496ee9d870fbc1f586609b7f0f9c6df4ebb868a27a275cc2bd18d1222622588889d6b41dc84b8fda9d67450c3e14ead97420864530483389fe20ca755c44b24625b12022c34500893a761a58a469d1f14042974e8b96960d1454d4e898a022e8a73fd24104910ffe1ff841084a7094c89043ff87fe59b273ec17920c139e684a90890a563eaa73bc619232d39d630c95af170139be1f5864113f939b67368e6f030606146f64e6f9bfa061c75c4e6d9c863bd40c08f429cd70e0c1e483b699371904a064c6996c231a464d4cb999aa32e40bb8c6096ef599c5bb4e1b9c363352734d7831f5523be32088ee9cbb31041764c9f993e37ba010c0d10041261e34a8986950f0f2c5434e4fac9a3dea725c0cf01552d860a88b609c6b140457749418e962502718c6192e8925ae185896a9c531afcb134e2383c64f82665c0d3199538860f195da80fb132403e4ddb8bb6376a5f2c1f717c91dd606287748d9318c4364407f87d601fa004c03d0011284635b8a108b2f03342cb4a8781a22a1a43bc0d710ed31363a28c4c986b02bc61a4c1f8e1e307a628c6cf18a1386e6a081791971384e35d92ee994b3d84769817b1c3131b66528c5f18d937e63208df89c171aac2ed8700928b25144bd8503136d381e37b95ec89c31a6c2704df981ba23422b9c0d10ae530ee844940f1ffd1da63b48c3a971b451c8a58b8c9beb04dc0958edc9be34144b558fe89bdf3ea47b186431f3537ae06a80c71ca5378e06980c71c39377e7f2903f0c8640ca377c6ef0ea1376e0e195d89baf3eac7a981751e29374e18b837e9aa300cc1d3440d9aa21034bc24dcf8196035c70f460b8c163ea212bc257112d373606780d11fe9372639b87390d124e2a66fc1ed03ce3eba3fad63f27da1fd2663ccdf1ec5067e663819e9b8309fc13e82bc99bf337c76a4d8587aa0f3c8334d83826204dc7474c7d98fa3d8a206cd831b0a05940a4840d1b471364af28da2881b360c6c2816501e6052408b840d10e613546dfc3eb0829103636085130a7e1054b6b840d10c62b840af43a387463df26d2c50f09a5368e1f38414998b33147d64d9d9dae05f47f54d859b3a36126cfc53702e5367629b854302e5366612c92929b0b361432090df11a1365606380cd1b1d364627792b89b1705ec7884d859b0a360c28d8d8989da05ca66eccdd1f3936166c18163093e10526c1cd750a8614dc0b74d81abfa2d526bac64121be2344a0b851a953304a40998ede94372a6450d4cc781a6331a6b7c12b026e3b7a6b5c30f06aa346a6b4c70101ea54826b3ce551e9206047844d6584a2448268dd3791a35358e6b18f4302fa3ae26b1c1792591136e03c807509b535867fe8e8d08ce3fba672cce51ac237f40bd8eb89ac305dc0ba8dec98ff31fc6b0817702ea376a6b0cdff03023aea2eac5d5011d356e0be817f1bbd355676381871c15330601d92028c173304731440dab72182c2064d5398420b1a6a8c7410e8e134a693c08d1a4d353e043808309b1349e04484d8993f349c64f8c7c9a9b585c6994be583562f926a5cf8b115531f676a81751e59081e1038c7c9a9318341144cd9aa4e50da658ccd91961351e1f083c2857b54ac15e4d439dc638ac0c3901e96bf2d7c73a8e77055639e269fcc0d06e924fe098893e9a7b05f40bd8e38996332c4734812d1ced34ee28b815e9a6700bcb284d279ea205d47894c9f8c86327a652ce0f194a3b2a68fc3e124c532960c38f8696ab32945aa4d1b8d9a141a68cc1831e39327e7a381751e0d24c66f189311dd52d565aa8c9f1bde061c7554d1782ea05f47a0426f81a609ba66cc13119b1332e06b8cca9a2b01243ba4011807e1d943b880a700224b02689d5bb006d333e1568cce9a1b1e840db4d0980aa07e40474b5f96be0ab41578f569a0f38840be8ddc99ff33fc7974d039c3e3cbc0c08ed699ff3d940ba8ed699fb2f7c7218f8902f63bd267dc0d1018a3952619c1f5186533e675a817d1e7d33de016803102bd32c6099813102523af2657ccb1195d0af615e815e99eb3704a8d8e5498fb014463e4cf380aa023a652cc9f194a05fc0be8dd699df06742224ced83820c4c1614ceb99d6422c1e7906e99d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44844a8c1a701b639fa30fc61f163124a698a8f9e921f2a741a28b4c913f11cc97c477583e61f1a39ac1a71df91ab60d3822704ea56ca349c6930d5a3c8c0c28e0c8d271ab47c246918606345a344c6810d111a161ec8e888af70cfc2bd44eb89d64632075c52501d503de07b8f4e8cfb13fc755460d8d2a2dda2b7c70d0add12f609684bc8c0b1a1c4c3460380921dd22b8c03b121d090635282408103143c040456f8a1a227a2b6c7411ad5136e8a48d1a897b079c17e424b83da260a0d3c1a70c06136c25e824b00f2153a25ec4db0c1a15c425e44db8c06143c125807500f21374301850f097a24a426d87450a3301cc03c844489b7143c30184db16e615b427685188adb286c30144bd8c062dcc12584bd00ae0154029856f1ae2328451086051ab9136e12584bd00ae014c34286910ada15bc33184db1aae26bc4ce89a30b6635e2301c67d0d0a2544287824b0c0624a46be8657262e1d4233ec9510cfa059c1b68b168cfb254449486930cfa05946a493d5144e09d49358c128cfb19f4349cf870d0a25441b7860306c21cd428789a102d119f634982c729dd092e6fd8c750cfa3e640a48dfb12a21a4c12582c503fe2f8c494424b9f3252d44a88dfb04953e664a88dfb162f2c5c6a44f87a9ae35226fdc31729dd2ac603d836119f9279e29f8e688cfb0c3c33e89e71251286e0298051143519f6342867d061e1d3438149e79bf6279ca068ab0926f09dc13589369ee7134c0aa4f6ba21e231417486d12ded3cd68908b549e330f6caee44bd80f201dc25e4f118da6323c248910e821b0434a0894289d8b1a6c7cc464d8c9a1852758c12d026e3b326f9c1371be53906386910099673c646594df3825a04ec7624ddd9be6377470081811d7937760bb81751bb9346607090fa8b3316647588d191d7d317e7208c5f1f0d3b6e81e903b0a4e40d2758c17d02f23ac22cccf731dc205d479a430b86161b342cc4009855e002241fcedb107e3c447b545998b320bca7edc1df1f931b4c1774fc784563f0ea34822697db049401880fb28fd07460f481d090f721ec5f687069f7f365478a8da893ef167c4fb4e91827604cc7484f919f2240e2744c643086915de744859f0aed3b6e09c8eda9f7b408480186d7204d37fe6ff86431c1d3eee7fb81f32121175626684cb011d174e2e985d49f6f084460b4faf8b3618fa262c3d709893ea62d7949b15d53de61f28cee96eb3de492d4b378d7e2cda42ec695088e0ec435f882110ba2dd27d2c42b239d3e662db92f9229a38c27c8d0330a5a3dea7c7c1f50ec53e2e35a869b16fd3e2614283769f071aac2ec84a507ce1c121e0c03507813e0634d86a715953dfe34d92f89ebf0ec44518f5f11413de641d88b30af13dde36894869edf1a6c36c4dd3981a374a7b3d18b25f1204e40985c49ebf217c4108b748ceb19d4b374b7596ea0e52164cbe505913d6e1c984a48d131a243814a8b880e101454580369eaf5b4c5d545cf8c661b442e7865d07be55f27a0c44928013cfe36186ab28ed1bce37d83748cb3181c32c4237846e1bcc7c24f21812608d473e4e5d98f239720fcc6cd06aa0ddc17581f90b313c660f381f11f893c566ca80c51c213a261f1951718e513e62828e8889d713ac27c4d9182023642778c20105d1364e01d80391b253bb60458f18960f2c4c2588b069d6f3adc25b84a915953ade55c84b1158530d661a8f211f02060c7624ae995d234cc6a94c939926083ca5e4e7d83e21f02638cc711f5537ee33e86850e0930966128dfb1f01382673e8faa9bf7309479081851c1137de04a80971b1d379e7cf817920ad16fe07485be9ba3013c0248e4c846f1bcc11b4d8da0ae3c2c0c18f4a9aab1b1c6474d1785220b1a65dd559005e552a2dfc2ad0b7d08ce11981e50f8d1ab665d81790d5932ee7a0817f1bf51bce65d8d171d6d1ba637986e90d2d33e6896865c997b182432e4cbb82f205d47784c359dda33e2612cc251e7e05dc71d4c2582f205fc6fb41bfa0c205f478a4159997a37420aac1a7037e42dc0df81590a4205ccafe8155267657e40608f3d184930ae6d38cbb1b19084e71f8ef102f63e120aac173037e084c8f28155230e08a413f8117011611141ff81bd2c5130963a88e68837f06fc0b7486185021d2c6e941bf985634cc67b81bf184a05cc02080f3006d06fe6158cf71a6605440df886102e603cc0af8c03013e010420982290d564fb488e4c2b8a4205440df8d551bce0c5c0ab8c351855379e29084f50422379c7aac1bd0451379e90f950702e5355643084f709e92f56187837e90c309dc430826b17aa2c2a150cde71aaa0a827a7c6872b564d1418d81169e9306ec4624f4786ea0dec18787509e7b1b1cacc457b8d4e0a2c2bd4bd597aa2c2c19f8abc9e5b563c0c44f1fae0e17ba78ecf4b1f3e05d47854f198106111276dc12f1db53c4e0fa940a9db704ec75e483f826e04ac76d41bf837e05ba11bcf2303063b220dfc1bf266a05cc7898f191de60da4ae295fd107e08dc76e4f1b8082057a789c17301e6461c78982269e3306fc28c4f13842a057a479d14314891bb61f284128dc71bb43718696837f06fc4794f058b6e17ba768c6a70d4a2b12745ce9d1d1531166228f050a4e14a47bf4c8f815e51c20dfc1bf0a424e3211bcde70a523c4a0dfc1571da205cc29096171de6) (ReplayFast.packedGroup 6 0x165c7fc8191121a3cbc0b5852d1fea574470f817f1fd60b541bf416b8b2e3fe40b58491092e12547f9893f1d1a00ec52b83cd009e1ef4374920294af03346d946e98b2e05ac23a8491092e2434797893f1d1a1ba47f18cb303ea325c80089a50e063fe4a168463108e143c7fe46e982d6125c24884951a1e0b5416c82d11fd63f140bf81e303d2387c7d890010dd20ad40439276927f343c49f490d8b2e05ac24a8ff3092e124423a8d0f02f23fac16a8cc1121a3a3449fcc8f296924360bb8e1f1ff20f340278d0f020a24347fe8a57032a14b467a893e94af3fe41e6890d1ffa03a408287bd1a1e43f452b8cf5aebe2eb47fa4cc185c232ca52bc0d50076295a5d6c53907ca216a486c5292a0905ae48681911a1e57f4092808b175a3fd466095d102d6216a660c5971ff22eb47fa8bb12bfa243409281411fc63a3401d87bd0b46387c063817f1fd60b846598763195f0ab47f34bb187a60f347f78ff3070e4fa25d6c90d024a020c5d68feb02f205fc79792771c3d2eb62cb8ff907ae14b44868125028257f43de82e11f8a32cc02680d519823a32486c0f91e5e05dc70f819101e23a3407e80fb01ca00ac01985971ff2343c05e80c1010e03747fa852d07ae2eb423a84972a0a43f47fe975f0a1e0e9c4868936975b4de429085230a16158a2cbc7bd175a2ec47ff8feb2a3e54442448f2f006600ac17081771f8a32cc70f804d017a54cc6d980dd1fe63fd41e585969873030c05e4bb1975a0b547f54bad82f23cbca8f8ffe8f7b343c09c8137025604c47fc8fe31dae3a3407895fd05b60b443de84830d2d2eae67d921d19e92ea638390b304ed246e48d8de8973b404c1568ea0972b064466e852d2dc11d2626084611b75196678a80ab23e61e640cb8caf1a9508fe3608355047d175e32c85d70e92405232cc749087619642878bd696a7118c2604b0b8c76445255ec4c90a2a157a531c3e5243d25ee206897a942b132420649cd948a28ea3ecc6a50fb125ee287855e926f09dc444c26b0509221e1d685b9278121760578c3921791f76029923c8fb30fdc28188888c3f068413b4285850a4c1c58545cf883e202c4e6432d84d208aa142c285175a0cb455e88870b9e2ec41a4888b116222b442a918b0c3e16bcafa8a7b175206c42b285b11756501c53186a325ee5c6c2be84fd28d5187e2e78bb106920cb455e8285175a222c45888552bea29ecb0f8ba88b9f173c1968abd0e160d54181826d1d121776afe86908b9f1b341968abd06aa178c388831197ca29ea142c2852e122ec2142c97b065a2af42e7874b062e02bc907939b06220c1c2ee82850935173e1968abd04ee1ad41838a7b03624dc45318347275a22c4afa8281038221545d491610b5e24dcb7c86330b9e33cc21f865c865b0cb43ec8bb0865b0cb444387dd14c627941aa863916a62eac30f85672dca06345ce47dda6f20cb64439453113642ac1968bb10692418a196c8872e0e298c6bc8887173a0cfca29970721a2228c5318bb110be43c43a28277065a42b47ab8bac8fb30d2450a90628c3f1b341aa8b952f1e27949bc82c9229218245318abd17562d4c35f83b10c3e05448a98b0b068a4c149c0885d0fb5187e5a9937914c602dc1aa914917562af4b848bad0fb24c84585820d068a0a2c876927102321f7476a885f061e187c13b47d996a64de453189e50c1206443ec90bd16151f66106834521ce1f649385063a2fe2d4a830c4a909fe2092164c26d0d9a0d544f2871105220c0cafe82c8a0b7143c2ae504f8692413619f84ab064a226c869443d8a0210f281fc6b506ba4eec8ff4f418ace1afc7a0949a90d315942de8868904b20ec3ae8825299614c40ba919a9f131d2c26584cd1f1140ce1818f6aa0630dbc1b68cfc85671a9c19f958105160aca817cccb2c793c1e10a8f06a04f1a6ca484261a4460982329cc9d0ca63352811d5fd02d1401eaad96349c1338247a9500386f222441bf4ed99db2375a7f2c6a525f1374e6e98aba9fc31a943518bb49f33054498c4f87a81217449b94f4f8d020baa791c6c7015e3834a2b4e95a0ae41142328e949e2335c492291d48e3705442bd4045961229840228aba8087054c352828b067e1c6c021889b0bfe5c3a77ec6212ed937261a88dc89db34a9c7344eab8d4a1a8c5db472786961c9a720c1f124020bfa3c5c78b1051069e0d38e409d13069c788464d834e1932374c1a70dd139fe0d39534996f069c65b4d55834e3552371c1a70dc5323e0d38c8e9a27069c6894e0d834e54da12bc1a704ad35a60d38d6891c3069c47044f1834e13c233dc1a70cf533360d38ccc990b069c6424c89834e3222139c1a704e526ee0d389ba9193069c4644dfb834e592a42dc1a710b50ad60d382b49003069c4004217834e085a22fc1a708bd2d8e0d38b629afb069cadd4d79834e5b8a6b8c1a726d135ae0d391049abb069cae94ae1834e2b82124c1a70491355e0d393fe9a93069ca904d1b834e55b2650c1a72af512660d3849898eb069ca224a25834e2892373c1a70dcd225e0d3889681eb069c07a4c13834e445a5eac1a7221918560d386148d2f069c34b4b7783ca472a5b9d14311152c661c183b6859f069c1bd82cf06fd2c5e0d392c32a6d062e0c586f8944305fc76c4a1b86920d2c524499d85220bba4c3c28117a905660ac8e809307)) (q (ReplayFast.packedGroup 6 0x1dcc3bf803b0256064402b8e5100aa386401485a303a2399c2a58e150b2e1d849f68e4707064d4c02a8e1903ca02e41af8e2700ae39446c78bab07e257a437e8e5a8b2f015c72880290792167a2a5c2a300a637b425e8dd502121e0c3d280552772386225ec2a306be389c02a8e19057638546ca8d8f27ea4ee21afc0531bda12f42cb854b06be37522a5cd8f007212f402b8e510052166c78a85c7079e0f247338e4727da553470a85750a95171e2cb805500a638640f38ded025a168c3b1459b8b2e12f40298ded025a05846fe80ed023e1e443e991030b35165e2e385971ba9171e151927a8b37060c05c83671c85165e1568e32897b014c6f680571ca211dc72d84750ebe165c25e82a300a60bd402a80290daa1b1c177927b0d02375438082af0b3638542cfd3ed1c8d12f62cb80531bda015c72884771cb611d472a875f00ae39441e5805300aa0bd41748ded1c32079c09685a30daa1b1c25e82ef0fa20a4445c91190446373c1b38e108b3700fc02b8e511caa0f2c0298ded00aa38640f3812d0b46446c67d8d8e8b2f015c72880531bda11dc72d807900ea11d43458e648a97015470c81e300a637b4096854b1baa49ec15194fb0f421f3417d454b855e0d7e1af828287e307841f881e51c4e02e41f680e315610fc61e68e1102623c542d181e711550efe0f38b8282d711942338e5b1cc2053c37e854b2bd902e62cb816b1eca02e476b81031e5e340c0c180d91fd63ffc92083f102ce0d5c1df87710f1a166a1abd26b06ae569428f43bf82063cbc6d98095077d166e0818f2f0b2e05ac7b280b91a06036476b81831fd60d8c7f1812d1ffe03b408f84752a7d0fc66d98e8d02d63d9405c81031dae3cbc0c18feb06c63f8c0768fe7055a50f4746816b1eca02e40818ed71e5e060c7f583631fc63f9c4d380a58f061dcc05241039ffe05ac7b28db31fce02e476b81611d1a040cae88e1f030e024c06290f31fc64f7c4d3410382d63d940cc859f1ff2166c0b081031ac20f9c0ce8db301723b5c746812907e23fcc7fa83cb2b2a387c0c3860321e607846798cb28207167c7fc816b1eca06740cc8db301723b5c0b08e8d0252040c1f88ff302161e0c3b987f10b8e3fd46e683cb2ae6509c5bd8e1f1fde0784028953a8b8f05ac7b280b91dae058474681290206042c3c187731b665744673459f82d63d9405c8ed702c23a34094859b1ffa040c1f88ff308c6042c3be87892805040e0b581031ec90fc60b58f650b36040c1f8459b82d6171a1f8cdb31ffa05ac7b295951c3e0584746859b08c63fe424283f08b3705ac7b280b91dae04a437443f182d63d942cb849f1ac10f061569557134d0c860a495fd01e252d48888483191d0c362cd941485630f8c4fb859f0781040e05c8ed701da039c3de8f2e817302e47fa80e1121a3a3408195951b66387c06282b1078e0fac1f283df1ff23fbcbaf8ff3026a3362158cfe71b66014c1868fe302661de415693e50f99040e05c8ff5121a3a34081813502663fe47f183eb0641040e4868e8d1e5e03a405c8ff5027e014c0818fe31046400419083eb05610c8605c8ff501c2014c18642b19ff20f6c746808d07ca0f7c7f7975f1fe6042c3be87830fee1fc42c0857514e20ac423a93e70b662c62158c12500620c0c0e341039e5e02e47fa81030f0a1f4c15883eb07da3fe4af09000856304fc02980b91fea03840478f2f02061e143e9890d1d1a0ac47fc824b2bc23ec41019000856304fc02980b91fea038404781e11e5e040c3c287d3121a3a342cb84dd0daa32bc1804103921a3a345878fe68173040c4868e8d032221647f18fe701723cbc58787850fa61de2081c90d017204fc7468fe70d220ddc7978feb033a2ec40818053061a10946878fff030a5444abc88c91c3e3fe409a83f11f620ac419043f187e200b405e43f1943e4d0c2c283f097633cbc7f581250056061405e8e1e817336cc4868e8d2b2a387c7f395730ee21f3c05c8fe30ef304cc5d840b9ab2a387c09f8db32ae61db43bc809301a203e416c80b921e52ec617a82ad06ee330417d40b99f8a08ec05c8fff2af2326249fc22b225a4cb4649490d921a3f8c68780f1027e24fc84f911111c20b846d98ff91f8a32cc0268353033a2ec405f8e1e976304ec0628c391fea334c5d88ffe99a704ec01c8a4f0ec530e60628039244255ca49fc377121b03c409f82d505b2444438894b48c030fb463942f78f360bdc30045978342165a3dec1611d191ba69f795728b2f05ac7b243bf9b9a029a0b5c19102d633fc66995d1013230e43de83bf1ffa335c0cb8db30f3247cc9b343bf9b6605ac76b819119fe334c7ff8d9d0dd257447fa8597013230e402587bd077e400448688aa877f05ac76b819119fe334c7ff81651d1a039c7f386e92ba23fd449f8a571ff25d7c1df82a305623ec401ad3ed006a573252bc14f0a6e1bf4af6493f8dd206440b58cd319fe3b5c7ff95d11fea026461c87bd01ce4ff43bf8799032e14942968ff9029e1bf468f96ef1fe650dc7f7490d83d20b4c7e246e9921a1ba47f1819102d633fc6698ed72ba23fd466b8db31ffa05947468fe7134e1e0c3b9921c921b00e46d946e982d63b5c7ff819119a633fc04c8c390f7a57447fa8597009636749018d991965165e1eb83cb07a23fe47f98fef092f1214969416b9ffe) (q (ReplayFast.packedGroup 6 0xcc63bc833108a212bc3de89eb08ea01d402b805100f2135477a8992895f1144198877900ea01e425789eb136614043ee84a709ba264c35289f30cfa5dec50383930b0d12be22883310ef212bc02b89990a0221444d489750d5e173497786bb134512be228807500aa014c03c87dd0cc61372228c3310ef20fdc02b805500a2014c3c287df0fba573c253854d0ab212bc2818993117a263c34d86b50af2246c47b88af115a37ac095817510a6458c36e86d909d216bc22895df02fa26144438773077e3f3a3efc05700a2143c257850312e91e16198877900a2015c029891b0f0a264c3a78b1b0c32288a3decb470f2313f43e4478587ee015c028805324ae113c456916309d22d840c085592b450cc6198941712ed0cc63bc807500ae014403c83310a4a1414257850d0d5e1e144ca84d51de91e1602a80530fba198e36286fb0cc61a547e446e391ce1372198c331136e117628687c886631de43c889d900a2015c03a80250052014c48d83310ab2154c24e957f095e265422e8463095a11dc74f89d11ab2355408b433180a2015c029891b11821a9402a8047004a008c47b8c691bd604ac490817d02be318470b8e4d1ca638fc1e583310a1e157425386e32b9e274448381e924051b8e03a805700aa00940148079132a117426c83b10dc61b942d589c48ef31de44ae87850f2225623d2c74f0c951e46a3e850b00ea01e40d0874d2c851e1602b897300aa014c3a789690c321e144aa95cf0fba25b425386b512a6140c81387fb0b5e577c4b24785937a254a3bcc9730ef2254c292807500a2014c03c878509aa25544ed84a926291e16292807500ae01e43ee84dd0b9a239c4b28e1312b11de64b9896912a618843528a450a0a27b444d8b7f12aa42ac35987250cc60d0c557477380aa01442c88e1708323f4a3afc05700a241e47318419210d1d6e4d4872113911abe02b805300ea01e426e849d00a255fc345c681131e12c44ba468187fa12a44d74661935212a44c443098612267232bc05700aa18ccaf84647a5a21c62301c6232e6d173e0b796fb02e50bc61788b068b8f4f44423459f815e308434b459b842218522cbc615042a3eda2a5c0af042a3c1c07a8d528a1323f4987928d062642d21fcc62f07f112f631680b70b9d0cee06089ee866b36040b64297934a1a5a10cc0b70c624cdc5bb8244834b0cd414b8ad3034a5dac19a829715a651f455a8219154e2bcc1a48335034a2b2ca5188b10f76217c19d9717087628d4106933704d25d4c33086331f510cee14b8ad315e62ad4565840104322a9c1a494a31162219419a81a30c3212f419d85af2e6610949e744bd95e62ad40d18acb294622c442f829715a6247c5758a8f15ca4cd431f856e86772bcc55a8219154e2b2c35e829715a65cbc51a80b7110a487c0e492d32ce10cd619a829715a6247c19cd417243e0f94a0689fd2b3e02c219ac29715a6069448f8c54852f0a5c57981a5066a4de451a433584322a9c14b8af3034a0d141aa9709156a35140d1861903190a5e10c8aa715860a36281828c84330ce448f8c2f15a60a5c5798219115a474c56142978672247c14b8c2f15a50a5e0d28335146a0ce48a082968673069419d8a3506720cd4579433984ee0cec51a91ab06722b4c0a885011096086219dc91f097a0cec56944bd834a1d6c9908af2852f0d4455a80b7045a069443e8acb22922bac1d886290d5e2b4c289968d1b9106960d29307154d069614b8ad3034a12f43ef91c11076229c0a99179235d069614b8ad30a02069413b44bd852e2b4c0a984bd27122bca25ec29715a61d140d18619266a28d485289bf0cd2460a14bc4bd052e09da25ec91f0a4a0cec553850903461d44286881d097a2b2a284c74515e60d24286891f1586141455a930b22fe195c456959f23164bdc57244bd95862d1455a4297923e08be2848401034208bc90f93c90712116c4c682971e0e3d520d2cab507ee4c1c553850f03421d1c99a8af3146a05bc1a3815122fe069441a4219a6fe46a451a821915d512967c68e4502f63bda00bc3cf0b22005c1db445f85ca2384afe43f1826e034c50443bb99c634f4498435f83e207d432341d98da62d9c22f41d198ea120cb1a416b8da646cc0ee909d0c76076410d83bb18a231040919396821b160c4ef8cb68157158c2b08bd52a9102a671981d11c2202ac0b08dfd1bee363c1af8e2700aa386408682a3057602a470a410da4f602ae6c781d11c220d7c71380551c32014c6f68dd50252317470a810d015648e40b584bc8157014c6f68dd503a238441af8e27054604243c18773015605ae06783f0821b0744708816b054604321f8c36d017105ae0298ded00aa386462e8e1507e248e2086c0571ca2391c0298ded1b1e04243be87830fee1dcc5d5816b021a396a0b5c0571ca2014c6f6812901ce155ca1b80571ca20f241af8e2700aa38640b587b91cce11d42c88b1887e3391c0298ded0252039c0e88e1106be389c02b8e5100f215d41f8846708ca398472d854f0dfa12921f8ccab0215074602b8e5100a637b409581d107e2385491c85751b1e365425e8e470706575c02b8e511c8e0f240298ded0256168c45544bd80ae394402a8e190b46160c73381e9079e22aa1f8c0551c3207440298ded18ba49ec6ea41d19b2a0a8c0298ded097a375408487830fe2) (ReplayFast.packedGroup 6 0x2a40298cdd02f610647804003885a04741a1843522fe22c445681a9057e117442a811d00ee01e416580030cae179a001c62d00a202a402b805519d65bd400189f10aca186c46f83ad20de3f5420d886b0472588447143ad80a202a402b8055008e014c0658419082e3c047e8886b025a08e44c542cb90be047402880a900ee01e42c785e70596047402880a9132e02dc46e42cb8b6621e420c908a857f18b402880a900ae0eb416582bf142618ccb1242bf80ee01e42c785e7057d0b2e34d82cb1ddd06a608e947b00a202a40d48997016e238a0d4c42d023a014405481a9132e02dc478445d885a047422e899711e1117608e844d80a202dc05442cb8b5e0afa0d4c34322fe22bc429811d059616bc0d443ada022106480742cb823a265c34d86bb00a202a436d82cb1ede0bd425380b700aa014c1d688d4886b1c7402880a9068625b41ae88b1115e22b442a8853231610d44b0947b12ca11742268997119e08d414080b888bb51ec4b288ad00ae01542d7845d1d6a1434214445d915a1e4402b80550b5e3abc4b6807500f2254c214851112aa136425690f6886b1ad402b805525ee10d42d785b32dea259221ac61b1ede4aec2308952885b015c2e6871d0686175c19888ad08ba2514214871d0bae117402b85cd06860cc4456918b22c601d4039807700f24bdc216894113b910b692d894112fd10a64ac91d312a50cc68d4917f12c90bce14c91fc823b047419882f3086a10a4216872f0e8209dc27489d112da186458d898e89d31d0c509805700a2014c28b896d135e10ac1d890471df2061c724442983461d0421442f3823a0cc421a86d50ea21ca4397807500aa014c03c94170a36137417782f285af015402882d688af009401187d6886b04741988745085110b6198811d0853117428f43ad9f920bbe369869516cd0476198811d05de10a41d68619235222bc42988b110ca217c2a485410a4a011c0288053085a1a6cb8a96d12d0a16dcb2288bb075e37cc940902f2e6510b63a68456875b0cc408e82ef0e9a10a429d843500ee04742c7833105de1d3403c84290c8217a430c91a9115e214c458886510be1aec2a485410a4a011c0288053085a1a6cb6896850b6e59146f986d92e6609a466583ad079a14444aa88bf083228246ff43ad808e01444608959075a282420c8e0e886b46a445691d3131e46a430c88b110ca5914134942e885310a40128023004e00a43d24429866204741778429235222b48e9874f131110a63a6874f085110b64e88511135d10a68d488af1042068c4e4851113520ec45ee898885df1d343a383310e9e0bbc4d985110b0e25ca177c11d14521d3c511899322a225ca08ec74f0e9a0bbc4b2874312e625b435a8331085202bc151869b12d2465445888af115a254c42a882110a6462c97792f912b2598c288896112aa426cb1d96b912b6170c08e442992d223e43108619293e0cfc983892685df10d41778985086a0bbc3a78a0d0c322c6ca0b89c485df0cc43a182ef06be1d343a781a30c32015c02a807700f24274b3895f111e217ac30490bd129225f4afa81a486bf1d3451442ef8e86150402b805500ee01e436a874f2ce257c42d785eb0c120bbc51190bd129e18641af887523165604afa892286bf5c9cb3f42ef8e9e015402b95f10c3a1824b3885af0da2014c85e82ef194e1a545938aae85df15e4457885305de13a449642ef8af222bc42982ef1352426c4c442ef8af222b48c588af10a622c443286b500aa011c029869b0c323dbca298eef2e6604bc17a835f085a10a41778763052222e22c3c663144513a684d892a886b1d3c3a68331086a13a42c389750c322c6ca0b89948b0f0cc421a858709d21444331863b1426271496f89848c770cc42a0805700aa014caef8ca712ce1b3c2d786950c761982331c9d9169e264a330c3310a221524292804700a2014c33088bd131e25dc46986b507ee186434d80b7069612f45c68b1d1bb210a41f8466180aa014c330869f163a0bd4177466193a2140c42845878e8614544d144e99352068c28a85111446272435a92ef131110d63a384351452115e4c789bd282e274221ac3310a82115c256843488af015c02880531e06379420c8efa886b11d44c286d100aa115c9e7433186621d1c21a44af935216dc4d74435866210d425784e9217e249a274c05300a213a41aa821289d30d14b2a88ce895f0dac1b88c78886b0cc421a84af0e86015c02884e91c9a394c21587450eb60ec450644e980a2015c029891b02f6061c47b836b246d12be3a1805700a226dc4f0872113320ec472680b72caa236a228c74109b910d6198874300ea015c028843508a255fc257842b20da20cc70389850ee61d7a257c77b00ea01e426e8e0713121a944f9867d1eb627e2228c33108a210d402b8053094e127425789a90e7a1a044ba44af80ae014c253849d0a020cc43a189a31d8a1d044d74451886a014402b8053123611d4228842b081a23b48364451886a140422784750e865d6c41b882108a228341d886bf0cc211e2228c05700a21cf43bd957f095212c44c7443588a210d44cc44518fba1dec1428b4f13c510d63a189e11186014402b805312360fdc26f8055089e0ec435f8e4d1f9e41b40658181294e20e441b883b10be2084452949b08f20f6c0f495dd102210d44a28fe50509)))) (q (q (ReplayFast.packedGroup 6 0x47430c8621084a007435e91951162219432285af0c9209a402b8055225a16a2014c0270e9a000c2a2811d0c321884212801d0d7a465445888650c8a16bc42f805700aa23c4b8a88e30b561a1c4698381137a236200ec0270342007408e8003084a015c02a802300a2014c01485450e9e1d3498989a9135e188430c8aad12aa22c443286450b5e1b5c25791c913460d94af5833b11a900a600e933511aa11344aa40278052007403a8027132901d608e80771c6a01d2013c11d00ea00a40138003055210944e291a911661d7486a897680ef00a4013811d00ee1af403c8793126901e6013805510dd01de00e805510de24b203ac01d1332047401489b7089e000c01382a913c2189c2b386bd00a63cf411c893b12161a9c955402980520a1401380290d4a00744cc8449023a000c15489e10c4e159c35e8bd3047224ec955890a80e7185c4cd4029803a047438e87b900e6000c03c8027088a1d2c0148521052900a601380030552007408e842500e60144029807913461aec222874b0a1a25d405485050d4a4b846c58532804f009c08e871d003a1482013c01d126e1a2c03a800314b60144029892921263c2c72c836b030e415a012c6a50a0a3c2200ec053003a000c028802503420b5c734402580ae014c00e849d00ea01e43718025023a000c01391a9057e2782013c025136e22b48e98284804b000c0398079088a047401288451086458c85591a9004e18cc4b34027938a259428090a6804b000c02b8053003a12742538425128a14ba00ec11d0e3a00940d0851f0052129c01380250342064408e8003084a513c0a8815d0526007429a88451086433c8559382803b257419b88b30f2e007487388da8053015c0298925004600a403b811d0e3a00940d0851e80ef1c3422981d8804f00940d08298804b000c0398079004a111401282f3023a1c7428f815d09da009c02880770a0a040c3a58953015202dc99a88d28207009408e871d0a3e114c386807500ae008c014805300f2137449281d880ef054408e893b0692430419f890b10c224da013c003023a014402982a112de0d0c3a582bd066222cc3ae893700a2014c150896f06ca000c212802700ee14bc25382ef266a3f6a012c2f300060094011853f0a7214440af8075004a040c9a481171ff5040e001843b05de4a0c16b811d00aa014402980a9194a2f7c67e830b06c2040c11a88eb11b23bf4469430b80a2014c00182d719fa0ccc1d1896f08760c74292847500ae0154023802900ee01e40e58df31ff608a493d81c505460e9c2f58341198a1f8c32c8d8523f61d246e342f38006014402982f305ae3392184c4a71d1d0bce08e871d289e147a16bc5550a8a1f7214ac05700a60a5484942cba1b61c7a15fc07300f2195c22242a980e6015c03c82be84c315144b7411d84c2047400182a90a8a015c0298555093a26cc2ad8051132624a4256835e85530474154874b05310afe2e684448553098408e800300e601e41548a19088a0af602b80550ca25bd2154c2611452047400184250552193c328899313d6141460a83fd140e14bc422918b23a64ea44ec8d6b11fa253c19f8922855309843a8811c84c304741308745053109863a3811d823a0aa416582bd0a1e06840b7807500f20984bc285131b810af6001850f034201d415e855f057e1c84af242bf834201cc03b913b00ea014402980791d710af628781a10a2601d4039807700f20dec1a882bd02dd08e63638238855301440548003023a0afc29f82a900ae014c21d89730b0e14444d980b7256623d40bd8f0107625cbc50c42bf857e0aa608e80030aae151c3ee89b300ae014c1548295852a41ea15fc05100a639a2154c11d0006151c2ab9092823b0474001807300f25c2422242998a32000a0d4c12d077d0476001807300f211144b98051015202dc47a801d86a60b5a001c003023a0a6400e81a1004a008c01380290352192a00ec003003a0a643e49307128e278c5118e350a1a272214cc01d023a014402982990f920aa473489a119c90aa608e801d05320aa43e4805101520154029816302ce39b46b3836306ce32cc64a80b915320afc02880a9019601544ae88cf085e08d468a8dae857f02dc21588da85531f2402880530552058c1a98e6c855301440298e6919fa33941a784568533047400e81a1035225cc08e805300a206845ef888b115a06a4a0b8428803b000c08e801d12d20144054874312ca0154029807700f24de42b68355119e17a44b685b70551007608e8003003a015c02880a906aa0afa130c6cd06b60bca00ec343003a009c0298c7905320c2a00ec74300ae014403b807926f20c2436a85e9003a23ac47185b7015241f48458419119d007603b874300f20c2436a85e900a20eb400e80a9047609821d6c345128d0c269bc874300a601dc184856d11e10c261a2894905971d0c02980770ad900763a1801d0b6e259200ec34300aa014400e4003823a000c1658309075a105e3669216875b25cc1a582d7119d0c26001811d20a6015c82583cb00a202a41658641019610cc40791f32ae636e2165c003023a015c028805301520afc0c397871e010afe8298419209508e602a80530611000e001811d06aa08e2130c0510152015c02a8fd108323f5211cc97300a202a402a80b7035223d41b3863704c106a60288057258e) (ReplayFast.packedGroup 6 0x462c51d8bcf148608fe14082ee80fb009c2bc8a38804f2924013807d0bae291a03eca3b0e9a186451c8b1b147e01f44588865034208fc52586190c420c3c1bf82692d96192203ec23f149619043a6917f24ae4c7c8d48343147a1acc2f7830f099201f42e487070d1209541754027804e28ea198c26905dd009e5248027148e186411f8a4b0c422904a2585051146226c452886521561d74392830f068628e4215860326da14ca013c02714910a1e3df8724804f08fc520833106860c3caf98a430c360a1c0c88a3b047e292c4ed944b147a226c01390ab2b4216b2143c30f06861d2c1be912113222f7c290848902420a1c0324331947208fc5258a4122fe22b48c595f314862f3c51d423f94721114520823f147611145208a47142a188c39f8331147e0fdc281925b1072202c0d0850f157a158c51e8425083a0ec42a9cb7d0bdd15462819174888b0cc451f8a3b2d8a20ec4529709148a291a198c355066228e42898a41245a291cb758a3d168a28ea198d191148e5bac51e8a3914760cc45a28a4086635bac51e8a390d821cfc39992e90c0e17bc1d8925f17e241ea013c74b088a132c26686fd004e52bc19845398892159c35f88808a6b19e4ac44519a66a29aa27ad65702dd03d607a8d5702d110e6320833880af015c178432d973a40e216dc1f71de10b1e14880af2bfa383416d82c6860b0c140e088c485e31b4c64742c98a4a0bc212bc0dd04ad09b6181871105d21b4cafe404589ea2e9c16483552e122e8c02290f10e8214d48a48f86808b13d45d3970917460b2421c86190d9a0d54983832d008a1a4453d826d144a14ec08a950317ca1cea196c2852e122e8c27392f9114621945d285390a310b2627a8ba70e8e0cb49838b0926f20d545be80b514c22d445d08b9305920d141d88abb067e21fc80e44f5a60e13d4584444d8c2e16f435a82910d3a2ab2196c50f09fa4c1c58484f5174e0cb4142937906aa5c248a48ba317422d447628ba51f0e14d2196d307161213d45d387410e8a2e941968ba2843b4e64057870f217a42dc1a6844d060e087458b90328a971774136453b8d9a1c4229acabb0d4e14ec5d38535115a462c21c92f88a77186421c930721e2011228cce3116a10cb699a86190a960cb427e850f0e260a1445188650a3257d45cf966916a1146618e861900890cb699a8a61041a186428c832d03422aec38d816e8a334cd4530820d0c4a0c7430c8285087214ec2a88b9f2bea0112196d30716122d4428795f5173e152c2b2861b065a2e8c9b88bd7167629841f9884f041a4cfa196c51916a2188c28795f5173e186c2b2854b2cbe4c1c58485530e26228c432886707e61044040842503820cb43244519a60e2c2410685188aa7146418e84fd034223ec7fd816f1576044cafa8f1a887313f430c8285260e4cd45848a6109ea08343128ba70a7623ec55d84392bea2e945cf855194aa51ac43444398e821b043208abb268a0c5cafa840d0996133402a83ff08721a641a8454b8d461a9c5cf95f5157514ee2158b508a7316bc2db9407174114d627a937f161246a47564519a66a298227ad04f157613d44588855115a462c1818a7b2bea13dc51381b1173e1a8c30d92f70afa13f41c98047082513d65fa91a914c242b45d044eb9b623d8c0678da689d3125429043338c12037444b4287850e0cca259c1430cf512be29d85510aa6153482d449d841a15ea24dc1392741000e001859e88bb000c2cb44578006152a19cc003067108be001822e82d7000c0b5444d80062172222c0031f11110e0018f068873000c6e944358006208a219c0031ee510b600185d28853000c2ea441b800613aa1dfc00315d105560018154875b000c21c43ab8006344a1d3c0030c190e56001876886bf000cb14435b800634fa0cdc00303350d46001849a869f000c31a4081800602021a0c00317c50cee00189d480ff000c03f43338006177a198c00318b10c2e0018c5685e7000c62a42ef8006567a16bc00318a50afe0018c4c857b000c62542a98006310a14cc00318810a5600194e48527000c61f425d800630da11cc003186108d6001965c83b3000c27a411d8006110a081c0032b8102a6001856e811f000c4c640798006307203bc003183501d600190a080af000c60b405580063032029c003181101460018870808f000c6014037800600da014c003011d009e00188928047415c2969050803b10ac44e400380060154028801d04ea097200ec3530007009c001843b023a007435e80270342000c011805100a600a446388eb12d2015c2a2874d24ae068c457869b10a60cec9898b61016e0d941b484b31c3a3894279811d003a1af40138525008e014448b8de31411015e0148969089a23aa014c11d003a1af401381a10006109402880530c4218648ca88b110ca192432281f3005202a40648075119e22dc4f3801d004e06842928057008e014c959807724060eac6614077825604e4786407580a202a400e80270006015c02a80531d9608d47ee8fd10a7e11dc7ec4029823a18643108003084a007435e91951162219432280270e9a00a44b685b700ea2592014c0270e9a000c2a2811d0c321884212801d0d7a465445888650c8a16bc324826910be00a403a80771426527c2de918713e223f44894077803a015c02883b1072a08d472640758006)) (q (ReplayFast.packedGroup 6 0x1ac15a82e705be30b433f80fd052e030c682806b03fa0b6468880671a5a018c02783cd020e34ac06b80971a4a0e249f688c519c252d401e8c77055e1bc2083c0671a5a0f34027806307da309c66480d3115630f207ec0c31a0a01ac0fe82d91a22019c69680630ad2159c23a84931a52013c1e683b70ffa1fdc3e99103054652d463b803b111e579c6648d2b07da309a061c0fd0246048403c8d2b020e124c69480c301a230f2083c0fd00d60b6468882e705be30b42b5856505e2041c34b40fd80d60b6468882e705be30b42b5856501fa0ad634b8c8f020f2694a5a8ce118ee0abc0c581b681fb0b9c16f8c2d0cfe03f408380c3052f34a41f189c6820f0b9c61681071a5603546428cc8820f07f41f68c2701d333240668c3c8187019c69683cd009e01ac16c8d1100c630b42b585651912231467094b5007a31dc3b082af1a19025e0338d2d079a013c03185690ace159401f94f700e21f443ff87e7076e0e74256846505fa293c63b406b85b23444616829703da07c407e8ce11a0a06ac127806b092234c2035cdfb052a0e3a033cc2d00ce01ac67882d91a220a5c0fa81ed03e203f469a8ce119123412035c067185a079c0f181e900d634446708d350da6120c24582d116c60fbc15a406b83ce07a468895491a69019e2bc856b0ace01ac67881cf0f5601340338c77007615a4a8c8cad01d215ba035c2d905be0b9c688857b199201ac61680970cfe321204bc0970a8634c204bc063185a159c2b284d319021b5437383c705fe34d440987d080d715ec66482d91a220b9c16f806718ee00ec0318c2d0ad615a42b384750906122c34b8d29009e025c69283c9076e1fe43fe87ed0fa601ac2338d2f02c60bec6568c3d020e02543aa40978906050c61683e7012e34d4373857f2bda4b342a785592825025e01d8143012e161c3fe80c30fa600a437c81f719c1161e2458d29009e018c04b83cf2ad115ee0a182e11a4615e40bc9395195915e62448d30852f30b40f381f503da33c469a8ce105be0b9c14b439fa7d632b204bc5690ace11d42458d29079e0eda036c33b1f8501ae2b48565073d019e616832080c715ac2b3806b00c633240988137025631dc6888c9105b252d4678879f0ad6159404b406380ce01ac2b5856700c634b409a812f027631dc6488d1102c20b646568cf1039e1eac8f9806c812f0a8c15d809680db537c61e406380c6016c035856b0ad2159c0368c91025231dc2bd8cf1039e1eac0b085788af701b4648812d1a2204a463b82d31a4605840c18cac8af332b4076856f8eaa025461e40e582c232b204bc1b719c101b6031805b00d615ac2b485670ade316c03680e501f203c46568c77012e04cc3aa8d110f560b64093c1cf19e101b6036806b024e30b42b585690ace427c9fb911108ea120c6948c8f076e1ff43d881cf0af115be036806b024e30b42b4856701b2556c84f93f7222211d42418d29191e0edc3fe87b10ade15e667882d91a2252d40998c768adf15ac2b381ce8adb183c73d455b825200ec02583cd1059154e4a8926a8a33027427d45159362570c3bb44d19b36363c0bd8da883371d343808703040613440cd805506fd128e1018074831b0d141fb8153031a19c4332866b0ce617f222bc61108ad11a62348503094614540a99307160914564f98468869f47941408987069e22a2251d12f08d110ee21d89fe88d34c1c58a861b0aca14640c68b5a80330064a7340438a06010a222c2e925860baa1becf3f0bdd08fe51d822f004e01f40578a410a0a11a42a940279496009c2228a3d0d7221342518a47004e1a6c1178a41088a28f4973837d147d01f603e8a4b088a28f4013822f148212c435c823f1486186c28a90270b7a154eb848a468a2b08bc28a8a40847f08bc520823f0a2b141451d423f804e08bc5208515147e01f45258a2b088a28f411f88a50eba5c245238fa5147108fe480823f148d145603e8a4b1456111451e8027045e290435c850114764184b8488a51202291a03ec02714561a842228a3d045e290403e92e7147d01f62518a470a2a01f42f745158946291c1178a4106fa46a2251c22f1482111451e977f115a462c4e6407d888a28f4013807d115e28bc51d4313862608e2234c619004e111451e84ad0d361ae497c9027114216f440c885314a6290a117c4a30e8e292c1178469147d08be11784a38a2a154c2898a4b14721efc51d8445147a009c2568579116222bc432882110a62cdcb1d85ef05ea28bc0d09417148e0dfc21286190945154e51c8445147e148c51e844f004e156c9298837104228ec2568b370aa5156e2818a3a8a2b111451e80270daa145451f94a9147612b48498d4f2a32068476c451588d25e145254445804e11145238a3b0a2a290428284b70d365dec51c45159476145401386b525de51f451f45159476292c28a8a390e8e1b2c0138445148e1a6c97485ef0ab64be427e85032db628fa2adc027088a291c2db86230c321a6c45188a110be214c4e98b1b08a628fa222c4451482156c51f9479149611a623480268ab71114a3e8a4088d328ec2818b75147111162228469147d1116222936f149511a6234889b230228ecb628a3888d31404013869b147612dc22591d32216211441b92671032109423483930b1a4792222c0270d6a111451f92ef1475111603e837d915a) (q (ReplayFast.packedGroup 6 0xe40fe87f7104e130cb8185c10eb203341b68f7c83fb074c7f383cf007239ac2c785910b6616d47e593a103c753e40628e3283a70f3c01c80cf03e61d843ac93a10fda1fdc2c085b31cd5003e0829005054a3ba4025803b1efa04dc00c817d074640a482088912ba202e481a80d303e20a0c23a8d991f96074c11688770ed60bfc3d787cd001e4f746db41d3813202ec6cf90de836f401469c81e703e207d47e58fe7208655546444127a5a640b2086c12d009607b401e854302c23cec6db8979020f34e406880c5206a03b642d8e3281d3081c1d140e582c63cea061c419012f5654719407b879a0f4c8168387205501a6026836d06c602e4119902880cf15cc9f5406387060f241cc405383fe014a01ac3eb0aae320200ccc3d012e34b403d8c7700d234bc231806701d2332407080351922039c093804b00c615ac2b480190122024c05e8c5a80d3019c034840b1a49025e04b8c5b00d2349403383e5185a03a442d85571991025e01a8c91024e01ec63b80e7187a012c2b4856b01261d5c36f407b80ce043407280691a4a019c1f28035192230b40ba8cc9030234c462d80758a8e216a033cd37006a324403a8cc91a6201ec04b8d2f09da019c696853702fa559c6914097812e01ec03a8cc9006a32440be8d231122341461e8d2b00c614ac3bb879923e6392a04bc075199200d40e98c9080f701d46648035036e324203acd2b006a3244025856b0ad201d465680ed187a00e406880950ea61db4a6f407580d234940338d2d02c231dc01d814d07ce34ac01a8c910096018c2b385651a62150c26e8c3d0daa34dc06886fb1c0e07f46884067806a32440618cc900ce039c07680e518ed019e0618cc9024e34ac1eb80351922012c2b5856900ce01d463b807b195a078c62d8d31012e041c4138753012630f204bc527012d078e0618cc900f65654656409782c634ba03dc0351922060c691836b1a6d01d603a812707ae018c2938d31012e209c03d8204824f00e461e410780c608145a9853d1a5d030e6958c3d0186019e0348d25006a019c64840c3806a32440be8d2302ea32b40bd8c5b1122341429680d507ae012c031866b0bea17ec33280390186282440a87ff106210c43428107098a108c36d88531011041e2b4856708ee0eda033c47508ee019a034c5690aca01a40838d2d07a60e6a086c0e91991041e03485690aca0e6c0f18d2b07d60804664814d01c200a40f0812718ee0f541e481071a6a34a43d584350cde1e84688810d19c108060f180e91a5507f669a81f5298d078e2b4856500d20f441cd41b782ea32b2093c0690ad215940938d3507aa0e6a0dac7e109a9049e03485690aca0e6c0a4856b0aca01bc1e883c91a5634a40748cc9020e03843d5866f0f4206d467040e9806a32440ba817b195a574462d4069807e00d464887f30fd61ec40348cc901d20f1c03783d307a20f546968d2b1a6a06dc63b812701ba074e0bd8c5a836f00d4648804b0ad615a4073875302f60244aac8c5a824f15ac2b3814918e6049a074c06919921f9c01f80c3806a3244025806302ea05ec0be8cad18b6348c4488d0501a601c40f881e51a220b4c67840698fd600fc06180691a5a119404b8c7680d31fbc3b880e91a5601a406c8c5b2c0230f2034c0e91a5605343f987b1020e1fac3fb803f0ad2159c0348d291cd60ed469884750832150c2908c5b276243c426940698fce1fcc01a8c910096018c2b383e10036078403880d71a0a34240ff8cf100d23382074c14d0fe61ec408387eb0fee200c2b3856501c20fac2ab802909ba32040f086d508ea17147358d351a5231cc07441078ace0f4c1e883d5079234b46958d351a520534070860101d319bc6788e2319c1030e3f38787006a324406193fd18ed030e3f5803f012f00d4648804b0ad615a40b08c3d195a0254076875280f7152469b407582ce34ba035c82b16a5019e9698d28806b01ac678803502820b5469180971a4a019c0f081e903ca34d4682807501be036c0838cc880cf025c692803500d633c402680671a5a018c2b58567039e1ea407482010186341403d8d2b07ae50c461e407b87ca038c03d40c3806a03a4100856b0ace01ac67881cf0f52030c63b803b012e349416a8d23009a019c69680632bce34ac1f28c2700f6332406e810782fe316a074c56b0ace01ac67881cf0f561e842b28e2119c1030e01a806b19e215ac2b3856501e252d4a1582a319c2078c9f14097806a01ac678809718ee03c407481e32856338204bc0671a5a0f4c01a82d51a4601ac67880630ad6159c23280970fe61f9c3d88787039e074c0f2822d0476341462d80db254e0e7a01ac06b19e2019c696856b0ace34440f381cf0f561fb40838c77006a34941e98096806b34440358cf103ce15ac2b381cf0f561e840838c77021a338468b80671a5a1ecc42080c3006a34d2086c56b0aca0abc0db410780ce34b4688856b0ace01ac67881e7039e1ecc42080c31a6a30b40748d25296a03f61f488c5021a080c2c186c72aa503a62b5856700d633c40e787ab0fda1ea402680671a5a018c2b48565007e0f4c3ac839d08c234bc0b380e88187159c2b286d703ea0f6c2e2406b85b234440338d2d00c6159c2b2806b1a6a1b5c0fa83db0b8a21043ea82fe812f15a42b28465073901ae16c8d1105ce0b7c616856b0aca) (ReplayFast.packedGroup 6 0x40ec1e980111dd204bc23a807f00e2149429e903d08c213044148db723e6078a038cf3b007e000c03f816700ea03ea01fc003205600fc1f0902d07060fbc82183eb206a132c1e3807f02c23cec23a80111dd236dc04a95430ee206043f487ef1c660edc1cd8add276209ec761403f80fe058479d8003205600fc0088ee9009634e46db90410a8620040958107200a0434a6f812d1f661dc43b2805303e202e2001c07f00e2000c2a19040800734e403f807107ce05147638455036a41042408003006658e40578cb71ad20cec115400387ce059cb1f87f50d56382c2c4827302065b5c001407180e241020f7c16100fd07ae0b08f3a80eb01fc0088ee902a206040c18e332052059c06c924106ae3b6a038c0111dd201fc69c81611e7601c4292807507ca03b60c080ec80eb01fc0b38eda80e301fc0b08f3b1b6e00e40088ee9207604bc23a804b0302060c719902900ea01c42a381e3206a4ec46b2877101a2096405c80630ec901c603f807501b2059c920803900223ba4097804b040a0d9c1b1883106ae37340db807080eb34e41e383d700ea40d20f1c0950a8e550c81a412b87a60f2481d84852059049eae8820081d34b4c81540d380220e8a03fc0111dd23df403f8200815740ec0088ee908ea11dc093407f80fe40ec0088ee91efa04ac02580f302ca40f42948db7007203340be83a320525744448903501720f5c1f89005285607ac7d9407f9efa00447748201015640ac1f3904100fe14dc0a48d3910c6173c0698d5509b1034e82080f30022121c2888ae12f160e8a055d04100fe14fc81a853707a200fc7be82330a4a0044774812b009634e46db816f0b9e02bc0be83a32052224405c83f1200a0adc055904303e622aa03fc0111dd23df410381e3050a211c0a4904100223ba47be812b009634e403f903501aa034c33f86870902135443983c707c20fbc815902d20861c0401f838303f23ecc0f792bf2d4d034e0f18285108e34e406990051a361bac6a440d38292004406981b5010e0e8c93b816e81a7078c1428847029234e406984d507de35a405785ce81a73df403f903501aa078c1428847029241040088ee90256012c69c8485099640b41e58db70b9e00e40578a091ad203a47f3407f83c60a14423826b029241040088ee91efa04ac69c83eb09aa06d42408297200a09240a482a3015e32dc03f80b9192e034c23e41e3829241047be8d39047640f4295903507d613540da84dd0902078c14bcd1b1a91078e0a48f7d047640f4295903507d606d426e8db702de173cae880af00fe078a124d63901e6080211dcf7d00223ba4103c165040305d479d41f99a3650aa07dd03d207640ac230828480230044820406383ca3f2a010c2032455004601080630022150c2449511006203ec0fc852083fb15c424f902a802334e40088db7018a03440678e3300d340d42a98fe6802336dc0319005207604ec0088f3b004204fc034902d092a55e4afe80331d264fa481a8067026b4b4cb79406980223cec04a803900c6401481d806916864fc2061c2012bf901a60088f3b012a018c8028021027e07c40fa81fd036e3f9c821806b00f240d2008c063200a008409f86552a3e058423a849520763a44749902d0076013c1e68db72b2a058c719903d018a118c03480e101861a3c3d680112e0648ac251902a818707840fa802907da410a034d03b206a3b6c0618a6e80c700841b1902900c638cc03481851e7501ee1b68fe680d3018c71980210caa547c0b0849505b240ec749902d1f9604d41e68db7018a364c034406380420db41b1806280d740acb79846a80c7008406c8d39119202bc49f80be80433df4010806b207614a481e852500c601ec27685e5024b0d5428e407b80c6408a035d51f119605a2010cf7d00c608ec103902d00c63df41199005026e049481d807b04924b4c65d95fd20565bcc81a8db700d601740104249840e40b4092903b00f63df403182330b4657f40354125840e40b403181432a6600cc09242079efa34e402782490286547c79d82971d2600ec103900502ee05e4a8895031c6640a4018802b01f60b9434b87a301720fc44af83cf2456287c82142078492547c79d82071ef90a5e03195fc8493018cafe903b079a3df40278063046601ac11dc4e51e76081e0bc82d5205101ae749803b1efa40ec09c806b2de6480c0dbd00503da06da035cf7d007604e490190051efa04e40cb82f70165018e7be823308ea122424a903b205a04e402783cd040e3a4c01d823b200a36dc03183f100d63f9c124903c836f06dc7d942499d2640ec1e68d39052e5bcc2058409206a2a1c719824922410a5e09c878b0981018e81d83cd009e3df469c92470a5240f414b85531c66102cab9902b2de61dc43f78062852f3df481d8529207a491c8028e93027234e405c81e303e226045d695d10f065bcc9f58f3a84773df4103817302d20b5407c823b205205fc719423b89da5e2c9cc912106f508ce0668db6840f124469c820185e252d20fec13d01e234e40f381f503da3f2c8218fb3134a26ea03dc3d700f64fa481a41e39c66401405c83a303c63c847e541e39efa05fc170902883a704bc23b902b20860f3c01c804b03a63f9c0fe8581123a1fac3f387f71cd6163c2c885bb1f96078c03841fd8096410c8158477025e074c7f384a7079e))))) (q (q (q (ReplayFast.packedGroup 6 0x27940d080df140501d6031836d06ce0dcc4b584da80d30dcc1b3836d00c64de44f2860922924d8c029406384ea0dcc1b3836d00d225ac06f81990052018c03a81630a6a0ba401082cd0ba2172c956407585d2037c736824d017d018e1b3806906da0ba41b98691221e29ec0b086d100c61742035c8f3111501a609f805506da01a45138d1709ee059c0384069850209d403d807506e6000c034836d06ce09a403584fd296a05c2035c091012a01ac745833f0c32240445188650c062c1203dc07503420dcc001806906da0d9c03f8275050201f403d809580ce0246805905d1e86059c74b8db9161e0ab4052971280ff037c0d0836d06e602bc5138a7b213e24dc0ff84292ef101f603a813f00aa13f40b880f1296a13dc0384075827e0db41b3807500a901ee5448adf183223ec59c4075827e4b0c07c807502c601c4108936080eb058c175829b00e3011c376841080db019c035cc65155101a61b390cc80cf0d241a5807c80c7093473640538cf23d3a028ca1b121d00fe7738f390306409201ac3550bc50086115865b2d9a0f9402a4011849a4482007c1492ea1000e001800f1c6603146db400f800634e46db80d1019e01a2001c00f0042000c76d9247006a38cc0088ee903020392001c03f006a38cc0088ee900063a4c073812900a500fe007903b00063a4cb798463081640f201ac0210a4a003c81d8d39006a0f1c1eb885b206900d6010800f006a40b401f9035248e0364007903b00223ba423b80031d2654f49d880911b6e01ac028806303c206dc0a5802880c700ecaee93f080a308b40088ee900063a4c07381290076012c1f4904310ee3f9c1b681b7170500fe007903b00223ba429280031a72216c6db83e507da5bcc0e940358042003c0088ee9006a3df40939246806b00842928d3901b25654a9e92411b6e4ec479d809b006a0f7c42d40359a7240d401a8b0b0c2900d600780111dd2000c74981292de6019a010c00f2076014481680031d26008401f8463207a004477480631efa05d479d83a302fa40a444880b9006a156c28783fc80c7003c81d80031d26008401f8463207a0394028902d001e40ec0018e93004200fc231903d2de6004477490410a7a0ff42ad8183036e0d8c8144051801e40ec0018e93004200fc231903d00a2018c29e904080c700840088ee900063a4c007903b00a200fcb798463207a102c81a83d71b6e04a41028163105255d479d40518006003c01f96f320763a4c231903d07ba0e1c0088d390a1e24dc286816925a642bca9283a3208203d428f8099091e307c69d403f80223ba40018e9301ce04a4085877d0f120a0a010c00f2076004477480031d26039c094804b08ea11dc816803f02161e0c01094f701d100860088ee900063a4c0738129007e042c3c38831001e40ec23b902d08ea34e403784c70daa00847be8051200a5c0c0f881e707c63f9c7e59109056215dc123864c80a3014482181f300f501460088ee900063a4c073812907c60ef4036403f801e40ec0088ee908ee40b423a8003026900860c880111dd20e8c0ba817d1e7640a401f9292801f003c0108f7d046614940088ee900063a4c094803b00960e8c0ba817d1e7640a444880b9006a480c0108f7d00223ba40ba8f3b00c640d482083cb07a240b424b902a806b07940f88fcb05a64012010c1a1001f003c0088ee900063a4c0738129004200d402894ab00db38cc029c6e91b6d014601a8021002201b201ac0111dd23cec01a81751ef900d679d802100223ba40c093b11c6500860078021206a004477480031d26039c094804b00a2014c79d8181030638cc814836706c6096405c90051966035c3b3810b021e0f1c01a878280a701446db80111dd2000c74980e70252003c374809680a3003c010903500220e8c0088ee900063a4c7be80d5045a039c094804b02161e0c3bf817d0f8a1e64814819704a2096405c8fcb03ca5d642178270801f00840088ee9000601447be83a302ea05f479d90412052014c86f848502e640b400780111dd23df40ba8f3b00db4a4c1d1400f912202e47be903500223ba40018e93025200ec025822d007e21dc11190430f061e3c52b800f0211014e0088ee91efa0e8c0ba92771e7501460109035208201440688db680a3000c7498053207a119c81583e7190211d40a684dd004240d40088ee901ce04a401d9561205a0f2c1418b830f1e01440db4053804240d40088ee900063a4c094803b0096058c79d8db70306034482090292ac20d9c1b1902d017240141e581f1223207f43c78475050501460088ee900063a4c094803b0096014437e80b92086035c1ec8efe806b0a8c0088ee900063a4c094803b0096401491580530172035c0f891192ae20f64815806d208500861f580211e7600447748d3901d900860318db7006a0fac070814d005207840088ee900063a4c094803b2b2a38cc82080c5030e55cc24290290ee240b41b18781281604240109042806b00d4031d5d101a5000e03f81eb00fe000c81a80e100223ba40a881810306410471990290a8e059c92083568007018c212800300fe059c820854310e61052031c07f02ce40ec1eb8db701a240f42128edb03de3ceca6f877123f60044774903b025e01fc0d08285040a1184055902a807f359412c80630171000e03f816120823cec001902b007e) (ReplayFast.packedGroup 6 0x27a2064d307164203240a880df0e8a068c30c81e9266a069424e8a748447152c0d2421ba60e2c8419f821a81934c1c59089ad1356088c5e682570a0209b43a281a30c3207a40d294531146226c452880b10ca46043ae80c916c9037e9838b2103d2037c0d2426d8a4a5e3a12bd18904ed088e99a8a750446068c3a282f284474c1c59088fb043707a40d241fb841a0d1c31791ba803b068c30c801c83f30d5406541e983d207e413b8223095e086c13e836f144e07ea10dc277285e086c117ca2703f907e60d18b990c3207e4a2588a3045e4d345ed8565266a08ac8c38a7503622c845368393243e2f345b58b64845f068c30c8b992896228c43282690c062d92111c1a317321a9430c8277044609a413a827d14ea189412b8425043619245138875045e3d9a12bc22304fa187c13b81a317321a94942840d17d20c0c0348a27068608bc5b992f8845f13f40fd4223870a09da10dc315062507a616b874f04ee086c0f48bda84370a049a641e9843a07a444d90ab26e22c8453a8bf5057e2fa20fcc505173107a65e78b9881971d1c9bc80ca825f2c4c58d8b0281971d1c20b80cb04da1d1c8a4887d025e143c1388bcb14fa2ff41d880b703d24ec412b821a83d307a46a3822283d339447cb886d2526358a097c0cb04da2dbc28782708197095c3a3826d0196296458083450a1e41742818b5681971d1c43e914904da0fdc13d822f1526239453988e902a618a450286bf089e07e41d88e2905820f640f48839106e202c410842308f211fc05680cb025e04643e38cfd00c602e213dc74710fa45241368631016e0a7c13d850316210a7e1a281531c864a4c7a1421b90fe086a13dc23f0bde06045808c6b163d086e5958bcb14fa2dbc10d8bfc84db1d1c43e840d04da143c0d08b2919f909c63a385130e6e1ce4343975484db143c13842578e8e4c82126c50102cf1414022412386d6000a040c21d024601141818a27060e23140d88167052202bc182928d09ee2fec30d80470102103c2098bf3084a0eb427e944b0ea25c4445286c70b5e1d7438284a70a5d048e1818a270522048c9468f1b0409059e1268303118a06c41c98166849b01141818a2709fa14140fe8bf282cf29b4afa8bfa8247048c27e930700062cbc19f8ad502ce301402286a5049a09a413a8a810c4a453c2d788fd17f616c42de8c01180e1b0c5d7424d86060dfa0b3c003165e0cfc16b8ad48247059c001869101672b5419f9307165d00ce30c944b008900ae019802b02463972037c06f055a333c25f80b283bf1c3428f8d1c820721cc08141af82920d020cfce051c7214b471d4141973613b47c840858282508c34982372caa02fc0608169010a020c01681df04da09320a3c12308a613ec0d78146828b21b406084530a3105063498237028a067c1ba81410606093688f8168833f09ec8904145828a067c3498237234609340158169027a09b408b419f8d2644840a2c37b1e8e12bc0b740aba72206ec0e085dd0d220c0c9b88f6b015605141b5962501c247b2055c2810606089c9968611033e32f4055840e833f0a04113861106060dfc0dd85dd26e23dac348970901ae194412b8aff033e05540b2829f05c6174422b8c8f071a169214fcaff107e0a8c3208cb518fe4c746ee429b85365a4a14cc48909650a5e04980c50ede029a149c86d252608da141c55f06821582139c63f1bf5060e0b781731b22060a138d26b2762158a135c747000508c628092f91146219440586190856525c11883f484c71adc133410b8c7a042a129c04f009611fa01bc38b006d094645888b310ca1d74b99852f0b5e5aba0ebc6130c0e101c20281d705322a2c22d8696826b0a7c09a833c849314040a989bf11364be4333866926ea138a11cc319063608e2123c3fd09fe5d72121c1e51d7a38040c38f68847731f49498cc681935b1406442338a161c3420082352cbe0e146fd80208447578c942421f86060a4436883532cd5086e1a283b1016e38da103c695053603fc149420582de05c40cc8063033a0084a17932d08260f9401481c1038654220dfc1bf1f5508062aa8e68835b1c5c38c86670cd217cc0d6832a81c30fb4070802883fb0c140fdd65f047213dc1af41f994b22a4c1fb83b107f6529a0f7c6250c4628b20f5c3ef07da416a0f2cd0702f628820f1c14900a907863e6830083a7120c178400d801a4fc20dbc1631a9906d60b08432830703cc6a44181816e2c020a5c217058d051e54584fa827f05840814135843e00da095c1fb03ee0b12094c17b1c29032630c83f70c4638c421586032eb6107c20e852f0a6607cc06483cf0935049e45088af217104363208eec8217086c6668d5d04c5042636993bf05d9041e1b88002820705940aa40fd828e20f2011c0231f0903ee6c38d9702f6368207ac8a50d7212c441240ed82a64ea4074d0eb1136460421e40e7a5263992072d5fd272a05a206fc33f00050366187806881af1d2c1a740d388b20e42068c0e7048502ae07e8d16802f07a400b40a586c240c2051c68d08b9025e3088332812b0d5429d40918a8e3462034c06906ed01fe35f8f5e80fb10a443d407b8e1a0e5203ac52118d101a61bc80638332018c1b989e50c0e5e1403a950306da1c2c1b386cd00d2304cabc8ca10c1201ec0b1825301460a641c883a100a901ee03183732e12)) (q (ReplayFast.packedGroup 6 0x47cc3cc81970ee21f3c2d180390006016402dc765078e015417d82ff055a12fc73881491e1901660fa81e71e2e093c769404f80760ab40878763096a110201ec2ad08c6043a00fc02f06d2000c031804f1122016400f8ecd1eb204b401e82ab03da0bec3e6877f0f4206e49dc85751ec2016c4d38c4680b722441b480631c22168c02d80c51b51016e140802f06d20d840318763078e01540a48fa3054a0f3412a8f96803f01640278891050209fc017836900060d54031813700b603cc53d96392cb6007c6ca816500ba065c3cc879b23e61f3c02f82ab2a01017e70a951b1b550176292880d02aa43ec36980a30941016e02c804f112200bc1b4800300c604dc02d82ab03da0bec3e687a10366004ca1e8c4680b704a4767405986d2013c44885a3005e000c1b0806314f60b84a5a8cdf00b604dc02c8e151d0a031c01d82ad021e1d8c22083c7096a01540a18fb880b30aac17d87cd0efe1e8402c405b9eb23d847418b5f03164ee2027ca7b04fe09d401783690006018c0278ce50176026c114404fa96a0b840278137170a337c17d87cd0efe1e8402c8e85161e3c9a02cc1b32772004c5718e86809f3a0c792824b1eb100be1b083691b6a0d841b48d2100c63dc41aa802f0a4a013c80d805918f6405c29490190aa6389c0bb89a11e650166a8f816905ba348409e80f120362334650404f9dbe3dc40e5817511223cca017c36906c2018c7b880cd009e065c3cc91f3005d013e69081391b0635bc22f9016805f537c0538f3301262244713402b836a3842011cb2b16022c444f98b3c8023110c113400b8c821d42004c13702763e7a003cee7204a05f47bd400583b605140088059000a4ec41708374800b0514002805904b254f40088374800b01640a2825903b60b9c002802b08ea002cb2a81dd05be096c003801100be017402780ad005e026404e8135028e0024aa782bf069225c450b89d707ee18a40a984231e623d4440383230f4d002602d805d009e3fc46de900d1e8a002415182fb0f9a47cc5a44009809e3fc46ac822d03b6324ca5a8fb500123a6a002c14503ba08b402c8011000a013c011802f078a3fc46de8e7d2019008e0ed800b028a077402780bd2a7a021c04183c3272a3d140bc8f92801705140ee8259009e412400583c3078a021cb15400b828a07740278259209244546a081db05be016400384a7002211d424c800b005e553cad482c08017411400384a703b6002c02d953d2ab2008caa888cd1d2901660a282d903b5001e0a281db03a60b8416f82d905ce097ca5a80070916351c4fd886c800f076c0278d591d36403400381d10d2d001e0278dbd028a002c003800500b2017c02e943d055e3ed416685750b0a029ca0e906484bf05140ed8dc300223fdc170800500ba1f0411692932762097a004c05900b6017c004425f9bce3d2a0e9c0af028a076c02782e105be0b6417381d304be21b40ee86ff1a8e35b464741d3815e35648388c1303a658d212fc48b1ada12620a2c25f276201347ae825f009e3f3c0ed929324d621b497a8f29028a3f4c2458fd720b614b48a989b502a624e206fc64101bd097e027804d1f9e0d4c162953d005e026c04e806304be510c58595a9081d0b160268f5d06a63f34162804d1b5a08b4002805d24f21f047e042c582f23ca2160c05900b63fa4804905720be37c436b8e40857f013402785ef1092253215bc89b114a43743ae92e306550ad6445835d03450a967b88fa318663eb20a6c1a1029a0a9426a42b1958e141455c42a580c60fac1f3858d044d0a7e5398a9314b214e453340c983320674014409586aa1c2c18180951d12032213dc7472f0906ee0d081ba84e349bc9e842518bc2058c23d41bbabea010427a414b8e1a0c1c0a541318a02458c8c5917724a50496801880d18e213b46e38fa3210214942d18e5b172a05fc82c82d518f604c48398495024904c67d1813101aa0f2c0dd82e11fb106ee01d81e70dc106d672d852d1ca901de30d86a3043a29ec0d88691020a1b1c06b80770a0a512cb8888a1113616bc40c90ab2d52129c23684470cda112c647870d232a186c3518b2b06924d4203bc57500ee035c1818a2714f606ec02381b509fa13e403884130e1a04ae4e08d5480ef04ac1a1807682571904292871d0606289c53d8307052201a43a894a127a606ac0958047036a13f42088071184e0d6a0dac61b0d4629ec0d8871314da5c4445283930b5e1d7490f840f2d520114212830880ef06d453d81bb0c361a8c1818a27060e01dc02a807109fa14343898eb3008901de1818a2714f606ec023822700ee18446aa845907120114207888b0a02109412841b584da1c74142821d0d2209c42268b131c6a011428681b484e31c74142821d0d222c345db8e351f16011427e81b5842e06d4102426d8606289c28781fc84af018c79a419b8d8e0c3c0578a7b2736133c0cd40ab815629ea10dc22d26be21b494993b1186907a699886772c7503be40287b50c4a02dc89a40df895e1d42064c311006902a60648be904364c1c59081e9034a02a40d186192b02169c44d8a75215642b48d48be081534c1c59080c917d206947c0821b01522f6c30d85a714ea0d4cb0540a981922fa49838b2101520d1c99a8a7481534c1c59080c917d20a2c10d80ef0d762f8431996b3015229d45cc8bcd0a06) (q (ReplayFast.packedGroup 6 0x2bc40218092813b143c01e4019a60e00f4136801880cb1d340cd4019807a2d2c02f8be708921a94578833f0516006499a8a9b2702470404e88a721c21c5200cc01916962bc4145805f17ce00f41a18e8b0c0a07746148065171d006601e8b4b15e20a2c02f8be7171e00647458065215a30a2032c6a50a723d0425384ad0b5e068c3a68064803300f402f828b067e2f9c22486a5260a054419387db013a0064441409d83421ae404e405f807a068402f8303144e01bc25781fc80fb08740dd405f807a068402f807d0a06112c05180a115e1028e2258503007a068402f80430126028697d809d83461d3404dc30f00dd024e9838b4a8087054c021833f051617cc2f8832b238e58ba03ed307012601f423a803d086e2caa049c03d28fa2b4203ec03d28fa00f419f81a10a1e46247fd933509ea52d407e8a7d25262dbcb6b806f016e380c2a2964c80f31324957823900df0dfc006806880bf02d401e405980ba4a4c02c8e6880bb375c02cc2d5203500f601e8937009f0d54017403d9832013c56d8059150a29ec9838b35007a071460592f7113642ac5fa4059809e2b6c49b8291043e0d4cac18c110d76052c9778bee809f4c1c59a833f007a4ce444d81fb120900f6027803d0a062fbc200870d09fa0164396872f0b36076202cc34300b20dac90f8205020605ca027c4fd0a062fbc01e834300b20d4c0274059903a514410b8c19166a413456d404f950a2de405b83552c661484073403d926e013c2818bef243e100427e841107ca00f459a870d126e016419f8adb2bea04aa02cd335150a100401e8b350b4e186c60595f50671013e0178c18807b057420d403b88223de42094037ad021282017c74101b100ae9d88292803f1b2c39d863d010a4a4c00dcf7b1c5e05fc81240159c9e4724156815880274d74013400d9aca007c00682e103fe00bc1b4800306aa0d8403185a3002a0d4c00d801302860d3422f802b01f2547ca8c93f7090639fc13f828100aa01f41f786b12bbe06f431f8273052a0eaa015c06302d1004e017806306d2004c00682e10006168c00a801b1f560034017806305c20da47b081e7000600dc792802b055a5c4a01bc00d05ca0b741a6802f00c6007c17083691ec2079c7d185a306aa0d8401b803b09da01647df81651f5a4a4474183db0d1d00ee7d180031f4e055401e849101863a0a01bc00d005e018c17083691ec2079c7d180030a1e3e9c01e802b80563a0a009c06306d2000c017800d003e0b842d1801500360d5409b80c702ee00dc01d8105055a004c0278c3303ce3cac7ee8fdf069a0b741728d8902e6143c02cccf70a3a287c248869680270da40638f4d005e007c00682e106d23f640f3909300060ab4082803b026e07fc1aa836100c6345ca1e876308820bec00983c70a4a04943e584e9084a038c3d490730052073c0e681210c560ebc2c98acd05620b2a01bc015005e018c1b48003001a0b842d1801b00b200dc751802b2125016e24880c280b3018c1b4802f001a0b8400a81f503ce3cac7438fdd1fbe57f409e849500f205947e88fd51b5e20345434037802a05dc06383690b4600dc7398ea7005e04dc00f835506d201640cb85250a52268475240598f361e743e794f705fe578474c86d51d520a049fc4037802a05dc017813700c60da4001800d003e0b842d1801b03fe0d8409e80371ea605946e58ef3050630e45d48079211100de006802b827a540c061401b99b6340409b80c702ee079c65f8d7f2a3e35cc627804f0072321cafe8165092a35dc6af852914610056017836900c6384409b85a3001a007c0ff800304fe3efc6c782e11c32079c00a8e511952396c00d8dd5055a322c03793e50976078200dcc672bfa124c0614015805e0da400f800d05c238640f38d8f00c63efc1408e11026e000c00a8dd5055a4f943e685a319160c041e783c90daa399c9fc8e46802b0da46c7803900c63efc0178e11026e319c2d1800d08be04f41708e5b1c320f340f3805d2406399c03c802a801b007c0ff802f06d2000c0318eb104ea09fc1108059009600540bd805b130600347df8ce509a2331401c81f5003606ac2e880d1188e03cc01b8e51079e446c3b186d7054658e472d40378b42028401b401b83ea00e40258eb1194a0344623805d1ca2006c72d83db133d006e0a4801a80bb00e4789950d0ee22cca02dcc671122478a006c059002a05ec1b4806304fe09d476c801f04420a040178eb100060d544c18fbf19ca134402d8ca503ce0344623805d0136396c72881e70072012c1e6847703521d94006405b83560b8c4d2824f069a13c200ac36900c609fc13a8ed900b2007c140802f1d6207fc001835519b636a44c180391f7e33947088093014e1dc43f487810f1a269c741805b1f5a01747d1805f023e005404d8f97079a2d0c1db81e70b1e17447b0409b9f5e03cc1108d7d034e4c1c0af405f99b611d495983e3061a44246fd405d87de078a02dc04b03ea1f9478c8f9d035e3e8a02cc36900c63b3400f8d9b019a00e4651802f1d62000c4c185a31bda024c053877123e61f3c3cc819700b206ac76981e700b501661b4802f00c6007c651827f04ea3b644c18ce51b363b340668ded0126029c75891f30f32065c292822106aa01640d3851e80b3018c1b4802f1d623b346cd80cd1946260c6f68093014e) (ReplayFast.packedGroup 6 0x32c42b683c11d823bac06a8c6e826f0a8c156883d0ad903ee37d80fb02865464265835a81f7059493c8e6f0df61bdc36a824301420eec0968cb10ada07d41ec82ad06021f4407d8a1d07823782066c521042500e6099800b0df61bdc0b795192a3e122c0b98005064252d40ef8cd5189235646bd82a3026e033401c83cf1f1d04ce3a38173029236fc228412d8766356c0bf4009826e04b4004813319aa3b2422f8e80832f409477381871c5d05fea4c8ebe82631cbc001411d81d22e02056c01306a602b2019c6190c0621d48c581310065038e3528a4525aa2ef2056c20f0e1a0474071817f015a282c0eb8a1f0449062e2a2851e8077190401d40138502004a055c0ab00250076320801c81af035c0094027804e004a0c0c6410ddd05fe78880128123190404841798c8233ba0bbd1ed002505d667c801282bb197c009414b875a004a0a3c6411e8d05163208ce8827b1904468413b83aa004a09cd6f1002504d68f2801282572a8c0094129adb2004a092c2f30025047eb848012823b35c4009411b823a004a087d6250025042e32093f88207489400940f98c8243ea078c6410bd103b63a5801281cf194400940e38c6e004a069c6330025031e21f8012818b1d3c00940ad8cba004a053ca9108d22a02051c5010f8502866368c5e80ff0d5403f409b82c2040a049c69f048d01fe065832880bf1c2c085403d840e0e9a013c2810875006620280d2800b00146e84013807a017c9ad803d00be004c5888019002601fc2808285004e09aa03fc01902a6009c0d6889b230243748cc8675087a0d0c0658b78804f01fc0fc8027067e004c1428ac10032140400995f5266a2ed45338a012ee1009e009802680ff017c01ec01900264c1c5888e35050a004c1a4904d007901f6181822e80ef1d34037405f80262f0a00cc01900be004c229821715822f4c58883810026145c8278bc28033004c00c804480bf004c02240198026006401181a30056017c5e98bc314ce2c441a4835d209a2b04148821f177614245088bb480bf00ac01181a300262e5c5e1834b0d724eb445690cf004e004c0158bc3178200f61368ac08057144c13d40238e9a068404d40198032004c14240198026006456080231786413c013d3071621008e009804f06aa4e7c2698b5717a62c4410d8d7914cd00660098b97043a152c0098b1106060a445e183490d7a1c8c53d88b1036221549468fe1176a186cb30857c80270064011802700560c0c46281b100261414afa8c23179e29b444d83932302437499a921f15362264602402b8026008c57880130046006428280271d764cd454d4013804e006471a904f06920c740118525007a228444d8819215612ac9bf91a9056a512400980770055004e8568012807b0064282852528964bdc2f68725115e206403e802b8032141435283031a2e04145de95f517b2085c5fb4027a60e00642928023169600ac2548b1f00be3a2c013862f2eda00f202fcb4b00321494856832f0d764bbc01ecb2b042e0ce2015c023003214945a585050d4a00ac1a18e9d04ea42b419786bb25c214c40c88f4680572d2c00c85250a0a1a94015944b22e2226ca2490ab215a0a1a015c0190a0a17b4bb687251f422caa011c023009e068a011c02b004600f499a809500fe017c53e407f803214941fe85050d4a3aec1a2820d122a24645598ad10cfa20cc8db91d307a2064c3db821880bf010c519403dadd600aa011c02b2dd64d6c00c852507fa1c2c28286a5165646dc8e98191108a14bc2128b01004609c43ec867d020a0e4c9878aa502d251042c686ad044e0ab41d58355014a0792015c6d500321494269935b07fa1b341aa803d2622508c82b805f047e2c0401596d480bf006429283fd0a0a1a941a28a7314b22a4c14f844905120c7c03f8716807b1b5400c852509a60ff4282803d00be024c0768bcb0a1a40da049c33f0a962b2202fc6cd26b6006428285250d4a017c40b918b23a62ef49d48105067e1a4403ec33915a100f69ad86cd0daa006429284d30a0a2c7c01e805f8d7214941fe881f108a223426b852f0a6258ec08c817b084a06440be82f5186a067c82a82ed013213b4417403d8032141429286a5102e474c5de8b2b020a1a4419c4019807a01f400c805f012626f45689307209e2caa01ec29100fa006402f86bd012600f410e80a103464bbc59583490e4622bc40c885303d213f40dd40a180ca00f202fc07d00be024c00c803d1796140c22592fb03461d349838b1f0086066c5644093a60e02840499335047d028601e850b00fa00641a48093209a46240ab81fd2e31024e051807d0032024c050834b07f222b48679381007a09b455940a380fa006404980a106960fe445887bb041a00f499b8269034209b48c48157243e3fec177822b2a0e5182050c09300fa00641a5805f007a4134564809d861608ca049c05f01264c1c58f409380fa0064317834b007a11241fc86bd116222bc3dd882110a6094c049874d034612b4b5c8bdd2c76426c08d83a90b5e0f3c0fa930712862c040c08b370bde59c40e48245047a17fc8f78726812700f403e801906960fe445987970d7a08b4049815125260574580818109e6063c0c881190236390c00680b90a2a0bbc7fd81cb0dea08aa049d189007901f60fc803c8033024c04e801900fa00f2049c019180a)))) (q (q (ReplayFast.packedGroup 6 0x146c2cc805b02d100662068009001e00641aa801e803300d43a38741261a1034004800f09121cbc2cc927702590026007802b0262003c0178107005606740cc81a126b600d43958729007e00f4206851b2d96013c3418091023a0f94200850d0032564c49b80090592017c770901d1f7a036a02fc1a1126e018c1a28a5f00f6323472e404f9c56407c6a18185272a3cda01ec02f007a00ac28b81a10322003c49b8619015100fe03193b100be54f201ec02f0056145c00b81a103224d6c49b8073085600cc8db8af4806b003c001402b801e048c0078107284600bc031819903421c2c01e86cd2caa00d40158e0d213e2fb40298031011a326c2ce8dde80575954a118251005500f600781972b2a00fa007c00f0a9602540074033849a1a6c0228af9096e5dea015c0cb005e005c9ad802b00e60ff411f869b02c500ae9ad801700e624dc2f7824d0ff500565318178801f003c0158438801f003c9ad8015002e00bc00682270066146c0d0850f013e462200ac015001e4d6c38588890e8e0684065803d0a1e01bc3988182802b1494007935b0a3600542158033049a01cc44f801715ee03d457c4015801e149428d801500671d046314015849a4d6c039889f05924b42007c00f0a4a4cd49ad8619002a1094215804f08e6024c1c9840f082a0fcc27e81370066226c11f8163241a2be2049d335001e11cc30c824d01264b5409b4093802e14949ad8033047e058c0498af8802b00540278016802b02640078619266a4d6c36a824d026e228c43280150c8a00cc7824099801e02d400b824d013102d631c874113c902660078525266a4d6c36a869b1efe22943ae8033047e5cd40b140158c4a07bc19f823e801f013c05a89368013408477281871c5900062068075030200042a0851c800306040a680bd019a0d940068009001e34746858cd5193a194c0f8817b18c24a4cae8822d000209ba007c14d030203341b28075081a02f4004800d094e026400a800b01be4c4c0b9800f082900560a691c9198e07c436a874d0dee182c00a8c6903b613ac61581730136506c2524015a392331c0f88c6902ca13ac61580152a52056204cc09902de037c25786f71bf2327a04cc099260e057c27a810101fe037c2578132819b02f403a840d030205349838237014249dc93c809901aa153427a40bd8302053420695192bfa02f425980df02d902f670d8cb906a621b203ac18d02fe0534206870d032602f4066806f096601d2066c0bd031a437c0c9814d081a401c06686f70a4237e411b800d193d03360c690df200e03340a680bd1bad03360c68d74817b063486f815b017a54640c690df02fe064c0a6840d00de1bdc29080cd027a182c0068cc71bde190c47f419389a606360bf802d0a8206320c0c14d030106360a6806e830301bc0bfc17f061e369202ec05d1c1105fe187814f1b45059e1ec814282c70114142823115e903a60a9850101d206b20a4ce350b5903663559779241e036418785db0bb200341a8414383ea2eca03bc1a100ed04be28f80591321047664d80e080af184410a821100ad03c68d485ef06920cdc1ae8b8881bb0c3c1ba40c1818a004cb85402d834251f4016403d8e8e25ea016c11d01ba0974016803d2b7a028428580c10abe00341b2822b265a5d5c14d40c181ba0974016803d2b7a0474100403d8a1615742b080dd04ba00c4016811d0a4a0304050800d0e9a03141b2803d047604bc30581eb1a4e3ddc078412fa392190c7cd895f054658e400a40dd8a1604bc12e802d017a03742b0855d0e9a353a097c11d06a6028208ed5fd179103beae280a0815333440b3889c80ff00f40b183a680e700cc00b869b00e60114054807f126e27d449e40a980e600cc1aa8045002e2d7425680cb126e146c28294230ff62db2039c01700e607e449b403383f200cc00b893700e7054c30c869b24ca092457e9335149900ce0198073012a2aaa039c8fb266a2942019c017008a1a7c05a83fd127a24da00ece692526375a00bd35b0c3202a400b827706b2283c00e803314fe5c1c53281a4806718640198b59008608d40d2403396360634534401d825e2cb200bd35b002e2cb4581861916362c4a00bc619002e14040a98afd023a0cfc0d295f516b2050c932401796e2059c4e789cb01521b2c23a86190c4610ac0198719003a39d432381491146226c0c9819510162194ba2931103e60f6c53f8759068a02dc3fb87a901de005c21040338856273c4e58619067e069402284e700662914bbd88a3114a12d425c88650eba5d1429985af032a23f43ba8bf9068a083405b80730d922ffa0a4c42b0c4602a436586190e32007473a86471146064c0ca88652e8a0f6c2d789cf13961dd4001822d068a0834b8380b70e5e06943648f94815301fc13b81490a0202a430c935b0a9604dc44d9181299605440a98b1301c64a6c082819102d1052630c935b165a4cd453f9707044501fe3a3807e813f027cb2b41438d363aaa09bc4730e2504ce37281810d2d0286050821281f706f415e40db88ee02a2004c0091bea3db206ac2650a421bcc0df40cd8a420334050c9111db900e601c808501420a64244848c814302145aa912101b61d042908279085100e607d8039026649e473786fb0dee1b5412180a1025a0334266813701aa515c41e40d5848607d409683bb0542) (ReplayFast.packedGroup 6 0x1dc004402d8c32188422592ef137a140cbb691d30d764e1c1a193070696007443a85ef02d62bda00ed307069208fa002c00504da0072010c03f007a5c1c021401da66a00140d0850f1ff646240088021296a4a4c0168261282d005606f8f1f00b5002e0258049031d00160058009003a043400a8091006206740318179028a047407c80b9078e0f948499099000a41ec83581f30706372c0678e4b11561dc425c87ef080500c6005806f002a024400e800b05ea0174ae88c831cd1005600e800b0e1a047cae88015006213bc01d8439015e232405282ce8077005404d40318a1a002c00488ef1de5005600a801da82e0074048800b00c630ec113822b0216163200ec031266a0072018c009001639e4a0b8090803b002c004850d012200740188c7124d6264416a806e80631434005930d00de02fc17a812e80430684983850f1ff605bc07994b5107a03f4045808300de0274953854500e1004602084fd260e0284018808d011209f40108227265a070c10a807d022e05cc0b8815f00220dac01d8124802313f40188089011a010498380a104fa506401081c303ee01f408b8173002205c40db822702a206448968203265a104ca5c85a913821844105942f00124cd416d8053088a0464a8e87350512019c05880e5068a141400f40e58f2a0622058c505005d019e0338f2d01e101f69968d51082500c627e807d006202c4072817301e605ba072c19d00c600a499683a5082502c60cc80e4806301f4018804109fa02c40e3806300420396088817280fb13f403e806302e6004c0508041022e022c086809c81434cd402084fd03423fec0b794b501e620f407e808b011201bc03e800d01de151404ec3ff0cb65b5c07d407d808213f49968011072e02c2038cd3301420034008404189fa01f427e8041008f13dc023811502260084038835f05760704014814b033a026e005806e808f33b40b98199033a018c014942f265a1bb2020c09d09fa0c5c0038041008e0efc0b84047862e3d245138071000e011c20989c1015e045401080550572070411380290c22067434b816f0d8a026a04ec09d09fa0394676941702e600540cc814a81cb04f427e821709a6041c0968063265a039209ec4fd062e3d240ec8217002d000e0018ed0825f000c09740a78006029a099c003031504c600181468017000c00540b3800602ca040c0030101026e001809a825b000c09f406d800601b2091c00308d1047e001963280a3000c0284107800610ca075c00301d50406001815481ff000c2c540f7800622d207ac0030539039600195a481bf000c54b40db80062c8a06bc00314ed03560018acc819b000c5c540cb8006297205ec003160902d60018a9c8153000c5c8409f80062d3204cc003180d025600185228127000c28e40918006147a047c003146d021e0018b2e810b000c4a6407b8006252a03ac00315a901ce0018a8080bf000c55b405b80062bb2027c0031551010e0018b40807f000c548403d80062b9a01bc003178900d60018ac48067000c5dc402f80062c52015c003177d007e0018a6a80371c3433f868708a6383200cc0031341003e7f683268013000c0048019001e4c1c59c828525962bea004c00900324c1c5924019850a000c00c8503001e211c06b81531cee4cd454489bf11362a5200cc0030032003c42380d70c2e0c3c354800917e62b3c3108a7b144e06c499a8a79068e13dc0238725116222b442a918b0bee15f200cc0030012010c8278bf280130064386800f003602bc0048617126e0a1418b86a92cc23d246aa86c7118a1a44223845903620414047857d10ae206c238846f09fa129c0b797792bfa0dacac5401b887200260048936803324dc06b82170871005e0018520801f005c49b80d7001e18649838019266a006c592897d14f1006e9838937266a003c00b82a300ce035c310976d0509006600b893701ae003c30c930700322cc44be8908803324dc363830f1f06376c35580170d4e035c00786210032165479f85af05de000c134800d00c6015413a914f0a0e13f4090815480331b1c1878f8301ae0bbc02a84cd00e9005e49b86c7061e005c00c8ad7159e3e0c00f801b099a0154177401b80322b5c00b8acf126e003c06b930715420d243558619061e165479f85af15b21aec00d401f8032003c49b80d7260e2a841a48ad70d56005c5678619061e01d456385950d7a16bc00dc331171900660018017126e035c00786190d8e4c1c3488307050a1a94afa8b3117d60d243868217191e3c8c03a8bd101ee0dac0aa86bd051d005e142893701ae003c30c830f260e1a942a885030896228444d88192156005c5988aa10d22041423691a9094e0df200bc28d001f000c5e38003260e2ce460795f515be24dc47d80d6801303b40924007862e071447e82c30bb2045402a822a8007047c007800306aa1d1c3a0893700361cac00387470e820064004800f002e5234096801f0a1a0cd200fc141021a4e5200bc009001e4d6c00b807309c21a6c126889b230200cc9328af507fa4d5c0a88c248037001c004800f0035001e00f801926b64a4c93b95d1010e020c015978d1a665e2c08080ff000e1b2c01b40078e8e0024007851b000d00ae004800f2d965bf480f8f7501ca05f4771401f8012003c042801f0a2e408c2cc401f801202143a3800f0e16)) (q (ReplayFast.packedGroup 6 0x100486580ad05de505c011808f01ee039c05b8e5e800f000400c8021000e0014229801306ba1ad445788ad11662064429918b0eba1e5c982815100160094014801105de4bdc55f402980121414030803a804b0004010835d11661e5c00284530d3622b48c5930502a2002c983800700264cd4827823f004a004417792f716190096000800906ba22bc429881911621eec35a8505004a018425b92eb05f217e410c8962804300049838019000603b40d2933500a2008411f904f016900860008019000603b40d2802926fe008445640298002000c0768009013e00dc2828eba804300040028019000603b40d280130012462c1928b13179e0bbc59f4019842e0012003c019001212fc0038021112a1d740028453260a055c28683c7013a0044b9640078052001c01580010012001c0028029019a109c5e985ef003212fc00180ed0a0a14bc42282172316016c19f85c68053001436780238002034c200850d0e1a000c0768013008e0bbc2cd94b30205008635b85b91edd0066000800301da001c0028bd3013e002405484270a1a00dc28284b50a5e21148c585c7067e011c0d24007800a2f4c0008019000e0a8c00180ed0012413c99a8b03003a08fc8bf8427097a22b42f8918b002204da00cc6b5001212fc003904f266a1efc38f88af1166214c3ae8f6f07b2004429740078022000400180ed000a085c0d286b5001212fc34d800707b21b644298126800f000400180ed000a085c0d286b516d20022002c009000a008c35a8029000e00641a4872311661d7401084bf0a5e0f6481f80448043008400280230032001c014802d0d6a0d2439188af103200c4459875d10a622c442f8039008a00ee00484b723fe099c0a185308073235c48189b9043e270a016c0050052001c01186b500320d2439188af103200c4016804d00922212018c061008900b6011862f0042001435a800900320d2439188af10a6001c014804523fe099c0a18b868043008c8278019800e00a400280230d6a1a6c093885300420a8c004804500320092010d307126624bc35a8009008a4bac01291ff02ce099a003c0010012008c002802915de001c35a92ef260e008454f4007854600a4011800915de001435a930725de001c0a488b110164cd4006823f084a4cac57a4007800200240118005000e054401492fb088e0a8c0018139027642b40648135001a184404b81690266030c6344029849a0022011c009049a4c1c0118087010201d475d933500e5008e00080050d364c1c00980090a02008c03d8085005e474c25b91b7108a223429784250246010c09485ef0ace1adc13191ff12c607d41ec82410fb209c41538bb280470024074833f0a020014011803523a612dc42280190a5d008e0008020800b0004002802180ae04d200ac001000603b40048015008a4cd453f937f2bea22b47878bf8802b0004983800301da002471a8b1325de005435d801d043e17ba002c001260e000c07681a5004200148278b1300760052010c001000a000c076904f16590016000800301da002404c809f000a03a200cc4250019005600491d3115a028a006c001002604d40ba8fc70b19001e35a869b0a0242ea001c001000601bc17a801306f64cd402c81250121001619f9307013d000e0018001002644b2001c001033205dc08780e10406040a000c005004600241879307000200b400180db002e4cd406b88fb04920354154808080074cd40038015000e000c11581b1000a008c0ce8131068600249838619005a006421c80212c9e00340434021800a008c0049307005a013c047824900e9003630c86a705663e6495a4003800a008c0048011260e1864016800d094e10a418280032ef6006602f80bd2e0e032a006c0050046004418793070c3200b40068f3f0032008497b889b21ba048c01684390166029c03a8a83010d0066183842d2d510036003800d002b015c113400d800e001401186c7061e4c1c30c802d002a00340108ddb01b23e0c01480c9024204c438484392acd003600885b12d925c42003c00500460044363830f260e18640168269001a09d413f827d01ea10a4003812100aa00647c18f87002a00842d88956803300141878023002209d413f827d0852001c0908055085a0ee4b549459087203fa003d12100c60034084825700320a82000c01108ea0014018806500121a4453d81050362038c00397110b5e0004b5440318062186499a8005004600249838713114a1d741878475005a000401990d50952038c5a28425020a505c049832d00bd00ce01a802f1d76007a018c6a3005a1a940018007805a00140038032805b00e4018802d007601ac02240398c4200c401c8001266a007401e403ba66a007201cc039068600c4016806b008a00c410b8525087100e699a80390c3200c401680452896226c855801d111500e699a8619006214943108005003a222c4588865008200fc134864900761094034850d00723112020d6cb032200c400e862100224eda00ec34b003900fe06e8004807b14942868011282e04042128191276d00ee18780048063001400481a10e9a00c4a3e8001250a08e40048077000900c600481a1000a1d3403c80090a1e00c2016c4df000a18640168851240e13f400481a10e9a01e4018c0050e9a068400080950abd00b6002802d260e0c3c57a80051c6a) (q (ReplayFast.packedGroup 4 0x82408d815d0821001600180010181000e0008005000603b42698009000e002c34881072bfa05945468f1c801700040048005000603b4083850d0002001c00180ed000a134c009800d026a4cd407380c7012608547dd80bb1fee370c14b8e58800f000400280ab000d00260009307000a000c07680090016003c07582c9000e38d44fa8014801f000400780050016024c001837106d603b426980132072404c7fb8f0b1b1a07c406881611d41003e00080050016024c0018371033203b426980130bba4e54a5a80071e9640e48098ff70b7e3a82005c005002e002a003c001260e001400180ed0012001c75b400b80060dc41b5819900fe0e0400d958c800f0004002800301da0024075904f0591001600080190da64c1c0028007001602b4036400b8002001c1a18021260e0014229800301da002499a801d0016141425b800f017a08fc05b93050a1a0e049498e57265e3714150819902964c2a007c00100121414145833f27a20adc10581348017007c1a2802e800f4c1c00c8007266a002c00880328017002c002800900460a2c19f93d11136437400740238012008425b8505266a001c00c9307000a114c00180bd047e02dc982850d252638f472b836b0b9d002e000800700321b4c0028453000603b40098009006a017c28293050a1a) (ReplayFast.packedGroup 1 0x8003004e000c00080c503420014003814f0255001e001850f0006000400980c5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35804 : (runProg 6 (evenMask 217) (s35804,get4 s35804 0) p35804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h62 h64 h78 h86 h91 h94 h96 h102 h103 h106
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35804 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7687 u64 64),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),Z4689,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5831,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6935,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z167 68),Z3835,(R Z7836 u64 64),(R u68 Z167 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5291,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2216,Z6150,Z2216,Z2216⟩,⟨(R u121 Z2934 121),(R Z7079 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4282,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),(R Z5538 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u62 Z2351 62),(R Z6448 u64 64),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3100,(R Z7277 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z716 15),(R Z4569 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1659,(R Z5739 u103 103),Z1659,Z1659⟩,⟨Z2601,(R Z6710 u64 64),Z2601,Z2601⟩,⟨Z3415,Z7456,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3719,(R Z7736 u94 94),(R u65 Z23 65)⟩,⟨(R u86 Z1103 86),Z4719,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z2002 u47 47),Z5857,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2808 53),Z6983,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),Z5333,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,(R Z6230 u64 64),Z2239,Z2239⟩,⟨(R u57 Z2950 57),(R Z7164 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4310,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1450,Z5556,Z1450,Z1450⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6532 u64 64),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7302,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4603,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u102 Z1739 102),(R Z5763 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2658,(R Z6784 u70 70),Z2658,Z2658⟩,⟨Z3489,Z7481,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R (R (R Z7767 u47 47) u64 64) u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1153,Z5228,Z1153,Z1153⟩,⟨Z2073,(R Z6006 u70 70),Z2073,Z2073⟩,⟨Z2859,Z7007,Z2859,Z2859⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3942,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1334,(R Z5378 u106 106),Z1334,Z1334⟩,⟨Z2264,Z6294,Z2264,Z2264⟩,⟨(R u121 Z3026 121),Z7193,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4404,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u32 32),Z5576,(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R (R Z1521 u14 14) u22 22) u32 32)⟩,⟨Z2486,(R Z6592 u47 47),Z2486,Z2486⟩,⟨(R u96 Z3297 96),(R Z7367 u47 47),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u86 Z901 86),Z4629,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1815,(R Z5783 u106 106),Z1815,Z1815⟩,⟨Z2681,(R (R Z6873 u64 64) u70 70),Z2681,Z2681⟩,⟨Z3546,(R Z7575 u47 47),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3791,(R (R Z7795 u47 47) u64 64),(R u4 Z148 4)⟩,⟨Z1178,(R Z5269 u106 106),Z1178,Z1178⟩,⟨Z2147,(R Z6092 u47 47),Z2147,Z2147⟩,⟨(R Z2911 u118 118),(R Z7033 u64 64),(R Z2911 u118 118),(R Z2911 u118 118)⟩⟩,⟨⟨(R u68 Z378 68),Z4234,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1384 91),Z5403,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6361 u94 94),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R Z3078 u64 64),(R Z7248 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4532 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1637 96),(R Z5720 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2504,Z6654,Z2504,Z2504⟩,⟨Z3351,(R Z7422 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z970,Z4656,Z970,Z970⟩,⟨(R u68 Z1853 68),Z5808,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2713,Z6908,Z2713,Z2713⟩,⟨Z3596,Z7641,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3683,(R Z7702 u47 47),(R u1 Z10 1)⟩,⟨(R u68 Z1016 68),Z4693,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1955 102),Z5838,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2745 117),Z6941,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3854,(R (R Z7841 u47 47) u64 64),(R u68 Z171 68)⟩,⟨Z1235,Z5297,Z1235,Z1235⟩,⟨Z2222,Z6170,Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z7113,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4287,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1424 91),(R Z5543 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u102 Z2376 102),Z6470,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3104,(R Z7282 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4576 u106 106),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u65 Z1694 65),(R Z5744 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u118 118),(R Z6723 u70 70),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3422,(R Z7460 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R (R Z7740 u64 64) u94 94),(R u65 Z27 65)⟩,⟨(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),Z4728,(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118)⟩,⟨Z2036,Z5865,Z2036,Z2036⟩,⟨(R u53 Z2818 53),(R Z6992 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),Z3880,(R (R (R Z253 u14 14) u22 22) u38 38),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨Z1296,Z5339,Z1296,Z1296⟩,⟨Z2243,Z6242,Z2243,Z2243⟩,⟨(R u57 Z2954 57),(R Z7172 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4382 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1471 u61 61),Z5561,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2467,(R Z6541 u94 94),Z2467,Z2467⟩,⟨Z3243,(R Z7329 u47 47),Z3243,Z3243⟩⟩,⟨⟨(R u1 Z819 1),Z4608,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1765,(R Z5768 u106 106),Z1765,Z1765⟩,⟨Z2662,(R (R Z6792 u64 64) u70 70),Z2662,Z2662⟩,⟨Z3498,(R Z7486 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,(R Z7779 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1158,Z5232,Z1158,Z1158⟩,⟨(R u57 Z2086 57),(R (R Z6020 u47 47) u70 70),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2883 u64 64),Z7016,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4190,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,Z5386,Z1338,Z1338⟩,⟨Z2274,(R Z6309 u94 94),Z2274,Z2274⟩,⟨(R u121 Z3036 121),(R Z7199 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4412,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1569 15),Z5581,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2490,Z6606,Z2490,Z2490⟩,⟨Z3307,(R Z7387 u64 64),Z3307,Z3307⟩⟩,⟨⟨Z917,Z4636,Z917,Z917⟩,⟨(R u4 Z1822 4),Z5791,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,(R (R Z6878 u47 47) u70 70),Z2694,Z2694⟩,⟨Z3570,(R Z7587 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3801,(R Z7814 u64 64),(R u4 Z153 4)⟩,⟨Z1182,(R Z5274 u106 106),Z1182,Z1182⟩,⟨Z2157,Z6106,Z2157,Z2157⟩,⟨(R u57 Z2918 57),Z7038,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4239,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1388 91),Z5408,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6378,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3087,(R (R Z7256 u64 64) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R (R u78 (R Z699 u70 70) 78) u94 94),(R Z4540 u103 103),(R (R u78 (R Z699 u70 70) 78) u94 94),(R (R u78 (R Z699 u70 70) 78) u94 94)⟩,⟨(R u96 Z1641 96),(R Z5725 u103 103),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6670 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3357,Z7435,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z980 4),Z4670,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),Z5815,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2717,(R Z6914 u47 47),Z2717,Z2717⟩,⟨Z3620,(R Z7657 u47 47),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z7722 u64 64),(R u1 Z14 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4698,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5843,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u117 Z2750 117),(R Z6945 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z175,Z3861,(R Z7846 u47 47),Z175⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5302,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2228,(R Z6193 u94 94),Z2228,Z2228⟩,⟨(R u121 Z2942 121),(R Z7132 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4294,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1429 91),(R Z5547 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2428,(R Z6493 u94 94),Z2428,Z2428⟩,⟨(R u62 Z3178 62),(R Z7289 u64 64),(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨Z758,(R Z4586 u106 106),Z758,Z758⟩,⟨Z1706,(R Z5751 u103 103),Z1706,Z1706⟩,⟨Z2623,(R Z6733 u70 70),Z2623,Z2623⟩,⟨Z3428,Z7470,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R Z7755 u94 94),(R u65 Z31 65)⟩,⟨Z1132,Z5203,Z1132,Z1132⟩,⟨(R Z2052 u38 38),(R Z5970 u70 70),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2822 53),(R Z6999 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z291,Z3884,Z291,Z291⟩,⟨Z1305,(R Z5368 u103 103),Z1305,Z1305⟩,⟨Z2248,Z6266,Z2248,Z2248⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z7178 u94 94),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u4 Z557 4),Z4390,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1485,Z5566,Z1485,Z1485⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6557 u47 47) u94 94),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3256,(R Z7350 u47 47),Z3256,Z3256⟩⟩,⟨⟨Z864,Z4619,Z864,Z864⟩,⟨Z1782,(R Z5773 u106 106),Z1782,Z1782⟩,⟨Z2667,(R (R Z6826 u47 47) u70 70),Z2667,Z2667⟩,⟨Z3505,(R Z7511 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,(R Z7784 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1163,(R Z5260 u103 103),Z1163,Z1163⟩,⟨(R u57 Z2102 57),Z6030,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2902,(R Z7021 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z347 4),(R Z4214 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1370 91),Z5393,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2287,Z6330,Z2287,Z2287⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7224 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z599,(R (R Z4514 u103 103) u106 106),Z599,Z599⟩,⟨(R u96 Z1583 96),(R (R Z5709 u103 103) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2494,(R Z6626 u64 64),Z2494,Z2494⟩,⟨(R Z3311 u126 126),(R Z7395 u47 47),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨(R Z942 u27 27),Z4640,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1831 4),Z5796,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2699,(R Z6898 u47 47),Z2699,Z2699⟩,⟨Z3585,(R Z7617 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R Z7824 u47 47),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),Z5279,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2161,Z6118,Z2161,Z2161⟩,⟨(R u57 Z2926 57),(R Z7052 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4244,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1392 91),Z5414,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2336,(R Z6409 u94 94),Z2336,Z2336⟩,⟨Z3092,(R Z7262 u47 47),Z3092,Z3092⟩⟩,⟨⟨(R (R u78 (R Z703 u70 70) 78) u94 94),(R Z4551 u103 103),(R (R u78 (R Z703 u70 70) 78) u94 94),(R (R u78 (R Z703 u70 70) 78) u94 94)⟩,⟨(R u96 Z1651 96),(R Z5729 u103 103),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6686 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R Z7443 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z987 4),Z4676,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1865,Z5820,Z1865,Z1865⟩,⟨(R u53 Z2724 53),Z6920,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3637,(R Z7670 u47 47),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7729 u64 64),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),Z4708,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z5849,Z1984,Z1984⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6970 u64 64),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u65 Z212 65),Z3868,(R (R Z7852 u47 47) u64 64),(R u65 Z212 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5307,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2235,Z6214,Z2235,Z2235⟩,⟨Z2946,(R Z7151 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z493,Z4299,Z493,Z493⟩,⟨(R u96 Z1438 96),Z5552,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2448 u103 103),Z6510,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7295,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4596,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1734 u38 38),(R Z5758 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2639,(R (R Z6761 u47 47) u70 70),Z2639,Z2639⟩,⟨Z3470,Z7475,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R (R Z7760 u47 47) u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1141,(R Z5224 u103 103),Z1141,Z1141⟩,⟨(R u102 Z2068 102),(R Z5982 u70 70),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 Z2843 117),Z7003,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z304,Z3910,Z304,Z304⟩,⟨Z1322,(R Z5373 u106 106),Z1322,Z1322⟩,⟨Z2255,(R Z6284 u47 47),Z2255,Z2255⟩,⟨(R u57 Z3002 57),(R Z7187 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4395,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1497 u94 94),Z5571,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2482,(R (R Z6568 u64 64) u94 94),Z2482,Z2482⟩,⟨Z3261,(R (R Z7359 u47 47) u94 94),Z3261,Z3261⟩⟩,⟨⟨(R Z890 u22 22),Z4625,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1799,(R Z5778 u106 106),Z1799,Z1799⟩,⟨Z2674,(R (R Z6855 u64 64) u70 70),Z2674,Z2674⟩,⟨Z3539,(R Z7560 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3784,(R Z7790 u64 64),(R u4 Z144 4)⟩,⟨Z1172,(R Z5264 u103 103),Z1172,Z1172⟩,⟨(R u121 Z2126 121),Z6050,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2906 u118 118),(R Z7028 u47 47),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u68 Z365 68),Z4224,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1375 91),Z5398,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2292 u106 106),(R Z6346 u64 64),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3073 u64 64),Z7239,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4524 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1590 91),(R (R Z5714 u103 103) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2499,(R Z6644 u47 47),Z2499,Z2499⟩,⟨Z3323,(R Z7410 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z956,Z4648,Z956,Z956⟩,⟨(R u4 Z1837 4),Z5803,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,Z6902,Z2706,Z2706⟩,⟨Z3591,(R Z7626 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3829,(R Z7830 u47 47),(R u68 Z163 68)⟩,⟨(R u96 Z1213 96),Z5285,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2210 u47 47),(R Z6130 u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2930 121),(R Z7072 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4272 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1410,(R Z5534 u103 103),Z1410,Z1410⟩,⟨Z2346,Z6426,Z2346,Z2346⟩,⟨Z3096,Z7272,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z708 15),(R Z4562 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5734 u103 103),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2581,(R Z6702 u47 47),Z2581,Z2581⟩,⟨Z3382,(R Z7449 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1002 68),Z4680,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1887 53),Z5825,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2729 53),Z6928,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3644,(R Z7681 u64 64),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R Z7688 u94 94),(R u1 Z6 1)⟩,⟨(R u68 Z1012 68),Z4690,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5832,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2742 117),(R Z6936 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3837,(R Z7837 u47 47),(R u68 Z168 68)⟩,⟨(R u86 Z1224 86),Z5292,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2219,(R Z6160 u47 47),Z2219,Z2219⟩,⟨(R u121 Z2935 121),(R Z7081 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z436,Z4283,Z436,Z436⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5539 u103 103),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u62 Z2354 62),Z6450,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3101,Z7278,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z717 15),(R Z4570 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u1 Z1663 1),(R Z5740 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z6716 u70 70),Z2602,Z2602⟩,⟨Z3417,Z7457,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3721,(R Z7737 u94 94),(R u65 Z24 65)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),Z4720,(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,⟨(R Z2003 u47 47),Z5859,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2809 53),Z6988,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z225 u70 70),Z3877,(R Z225 u70 70),(R Z225 u70 70)⟩,⟨Z1288,Z5335,Z1288,Z1288⟩,⟨Z2240,(R Z6232 u64 64),Z2240,Z2240⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7166 u64 64),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u91 Z535 91),Z4312,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1453,Z5558,Z1453,Z1453⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6533 u94 94),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7304 u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4604,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u102 Z1744 102),(R Z5764 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2659,(R Z6785 u70 70),Z2659,Z2659⟩,⟨Z3491,(R Z7482 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R (R Z7768 u64 64) u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1154,Z5229,Z1154,Z1154⟩,⟨Z2076,(R Z6010 u70 70),Z2076,Z2076⟩,⟨Z2878,(R Z7008 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z334,Z3946,Z334,Z334⟩,⟨(R Z1335 u94 94),(R Z5379 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2266,Z6298,Z2266,Z2266⟩,⟨(R u121 Z3027 121),Z7196,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4405,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,Z5577,Z1553,Z1553⟩,⟨Z2487,Z6594,Z2487,Z2487⟩,⟨Z3298,(R Z7369 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u86 Z903 86),Z4631,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1816 u103 103),(R Z5785 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2684,(R (R Z6875 u47 47) u70 70),Z2684,Z2684⟩,⟨Z3547,Z7576,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3797,(R Z7796 u64 64),(R u4 Z149 4)⟩,⟨Z1179,(R Z5270 u106 106),Z1179,Z1179⟩,⟨Z2149,Z6094,Z2149,Z2149⟩,⟨(R u57 Z2914 57),(R Z7034 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4236,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1385 91),Z5404,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z6362 u94 94),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3083,(R Z7251 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R u78 Z682 78),(R Z4533 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1638 96),(R Z5721 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2506,(R Z6662 u47 47),Z2506,Z2506⟩,⟨Z3352,(R Z7431 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z973 4),Z4660,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z5810,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2714,Z6911,Z2714,Z2714⟩,⟨Z3601,(R Z7642 u64 64),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R Z7704 u64 64),(R u1 Z11 1)⟩,⟨Z1023,Z4694,Z1023,Z1023⟩,⟨(R u102 Z1961 102),Z5839,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2747 117),Z6942,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3858,(R Z7842 u64 64),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),Z5298,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6174,Z2224,Z2224⟩,⟨(R u121 Z2939 121),Z7116,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4288,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5544 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u78 Z2378 78),(R Z6484 u47 47),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7284 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4578 u106 106),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u65 Z1698 65),(R Z5746 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2609 u118 118),(R Z6727 u70 70),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3424,Z7461,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R (R Z7747 u64 64) u94 94),(R u65 Z28 65)⟩,⟨(R (R (R u86 (R Z1128 u70 70) 86) u94 94) u118 118),Z5194,(R (R (R u86 (R Z1128 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1128 u70 70) 86) u94 94) u118 118)⟩,⟨Z2038,Z5870,Z2038,Z2038⟩,⟨(R u53 Z2819 53),(R Z6995 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),Z3881,(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨Z1299,(R Z5365 u103 103),Z1299,Z1299⟩,⟨Z2244,Z6246,Z2244,Z2244⟩,⟨(R u121 Z2974 121),Z7173,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4384 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1472 u61 61),Z5562,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2469,(R Z6545 u94 94),Z2469,Z2469⟩,⟨Z3245,(R Z7331 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z840 65),Z4609,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R Z5769 u106 106),Z1770,Z1770⟩,⟨Z2663,(R (R Z6805 u64 64) u70 70),Z2663,Z2663⟩,⟨Z3500,(R (R Z7487 u47 47) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R Z7781 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1160,Z5234,Z1160,Z1160⟩,⟨(R u57 Z2089 57),(R Z6022 u70 70),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2885 u64 64),Z7018,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4200,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1339 u94 94),Z5387,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2276,Z6318,Z2276,Z2276⟩,⟨(R u121 Z3037 121),Z7200,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4417,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1573 15),Z5583,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2491,Z6610,Z2491,Z2491⟩,⟨(R u96 Z3308 96),(R Z7389 u47 47),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨Z924,Z4637,Z924,Z924⟩,⟨(R u4 Z1825 4),Z5792,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,(R (R (R Z6882 u47 47) u64 64) u70 70),Z2695,Z2695⟩,⟨Z3581,(R (R Z7596 u64 64) u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3803,(R (R Z7816 u47 47) u64 64),(R u4 Z155 4)⟩,⟨Z1189,(R Z5276 u106 106),Z1189,Z1189⟩,⟨Z2158,Z6110,Z2158,Z2158⟩,⟨(R u57 Z2920 57),Z7042,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4240,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1389 91),Z5409,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2322,Z6394,Z2322,Z2322⟩,⟨Z3088,Z7259,Z3088,Z3088⟩⟩,⟨⟨(R u78 (R Z700 u70 70) 78),(R Z4542 u103 103),(R u78 (R Z700 u70 70) 78),(R u78 (R Z700 u70 70) 78)⟩,⟨(R u96 Z1642 96),(R Z5726 u103 103),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6678 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3359,Z7439,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z982 4),Z4672,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),Z5817,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2718,Z6915,Z2718,Z2718⟩,⟨Z3632,(R Z7659 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R Z7724 u47 47),(R u1 Z15 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4700,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5844,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u117 Z2751 117),Z6957,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3862,(R (R Z7847 u47 47) u64 64),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),Z5303,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,Z6202,Z2230,Z2230⟩,⟨(R u121 Z2943 121),(R (R Z7136 u64 64) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4296,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1431 96),(R Z5548 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2430,(R Z6494 u94 94),Z2430,Z2430⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7290 u47 47),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4588 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1712,(R Z5753 u106 106),Z1712,Z1712⟩,⟨Z2633,(R (R Z6738 u70 70) u94 94),Z2633,Z2633⟩,⟨Z3460,(R Z7471 u47 47),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R (R Z7756 u47 47) u94 94),(R u65 Z32 65)⟩,⟨Z1134,Z5204,Z1134,Z1134⟩,⟨(R Z2053 u38 38),(R Z5972 u70 70),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2833 117),(R (R Z7000 u64 64) u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z295 15),Z3885,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1313,(R Z5369 u103 103),Z1313,Z1313⟩,⟨Z2250,Z6270,Z2250,Z2250⟩,⟨Z2999,Z7179,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z560 4),Z4391,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,Z5567,Z1487,Z1487⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z6560 u47 47) u94 94),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3258,(R Z7352 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z885 u22 22),Z4620,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1787,(R Z5774 u106 106),Z1787,Z1787⟩,⟨Z2668,(R (R Z6828 u64 64) u70 70),Z2668,Z2668⟩,⟨Z3506,(R (R Z7530 u64 64) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R Z7786 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1165,(R Z5261 u103 103),Z1165,Z1165⟩,⟨(R u121 Z2121 121),Z6034,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2903,(R Z7024 u47 47),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z351 4),(R Z4216 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1372 91),Z5394,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2289 u106 106),(R Z6338 u47 47),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7226 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4516 u103 103) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5710 u103 103) u106 106),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2496,Z6630,Z2496,Z2496⟩,⟨Z3317,(R (R Z7396 u47 47) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z943 u27 27),Z4645,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1833 4),Z5798,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2700,Z6899,Z2700,Z2700⟩,⟨Z3586,(R Z7620 u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,(R Z7826 u64 64),(R u68 Z160 68)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5281,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2162,Z6122,Z2162,Z2162⟩,⟨(R u57 Z2927 57),(R Z7067 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4250,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1393 91),Z5416,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,Z6414,Z2342,Z2342⟩,⟨Z3093,Z7263,Z3093,Z3093⟩⟩,⟨⟨(R (R u78 (R Z704 u70 70) 78) u94 94),(R Z4552 u103 103),(R (R u78 (R Z704 u70 70) 78) u94 94),(R (R u78 (R Z704 u70 70) 78) u94 94)⟩,⟨(R u96 Z1652 96),(R Z5731 u103 103),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6688 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,(R Z7444 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z989 4),Z4677,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z5822,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z6921,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3639,(R Z7672 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R (R Z7731 u47 47) u64 64),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),Z4710,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1990,Z5851,Z1990,Z1990⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6978,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u65 Z213 65),Z3873,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5309,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2236,(R Z6222 u47 47),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7155 u47 47),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u15 Z500 15),Z4302,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1439 96),Z5553,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6514,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7296,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u78 Z797 78),Z4598,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1735 u38 38),(R Z5760 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2645,(R (R Z6763 u64 64) u70 70),Z2645,Z2645⟩,⟨Z3471,(R Z7476 u47 47),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R (R Z7762 u64 64) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1146,(R Z5225 u106 106),Z1146,Z1146⟩,⟨(R u102 Z2070 102),(R Z5986 u70 70),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 Z2845 117),Z7004,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3930 u103 103),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1328,(R Z5374 u106 106),Z1328,Z1328⟩,⟨Z2256,Z6286,Z2256,Z2256⟩,⟨(R u57 Z3010 57),Z7190,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4396,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u94 94),Z5572,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2483,Z6570,Z2483,Z2483⟩,⟨Z3263,(R (R Z7361 u64 64) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u86 Z895 86),Z4626,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1805,(R Z5779 u106 106),Z1805,Z1805⟩,⟨Z2675,(R (R Z6862 u64 64) u70 70),Z2675,Z2675⟩,⟨Z3540,(R Z7563 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3786,(R Z7791 u47 47),(R u4 Z145 4)⟩,⟨Z1174,(R Z5265 u103 103),Z1174,Z1174⟩,⟨(R u121 Z2128 121),(R Z6061 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2907 u118 118),(R Z7030 u64 64),(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨(R u68 Z366 68),Z4228,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1377 91),Z5399,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2293,(R Z6348 u64 64),Z2293,Z2293⟩,⟨(R Z3074 u64 64),Z7243,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4525 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1592 91),(R (R Z5716 u103 103) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2500,Z6646,Z2500,Z2500⟩,⟨Z3331,Z7412,Z3331,Z3331⟩⟩,⟨⟨(R u91 Z958 91),Z4650,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1838 4),Z5804,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2707,Z6905,Z2707,Z2707⟩,⟨Z3593,(R Z7629 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R (R Z7831 u47 47) u64 64),(R u68 Z164 68)⟩,⟨(R u96 Z1217 96),Z5286,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2212 u47 47),Z6138,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2931 121),Z7073,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4274 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5535 u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2347,Z6430,Z2347,Z2347⟩,⟨Z3097,Z7273,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z710 15),(R Z4564 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5735 u103 103),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2582,(R Z6704 u47 47),Z2582,Z2582⟩,⟨Z3385,(R (R Z7450 u47 47) u94 94),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1004 68),Z4682,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),Z5827,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),(R Z6929 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3645,(R Z7682 u47 47),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R (R Z7696 u64 64) u94 94),(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),Z4691,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),Z5834,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2743 117),Z6937,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3839,(R Z7839 u64 64),(R u68 Z169 68)⟩,⟨(R u96 Z1226 96),Z5294,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,Z6162,Z2220,Z2220⟩,⟨(R u121 Z2936 121),(R Z7094 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,Z4285,Z440,Z440⟩,⟨(R u91 Z1422 91),(R Z5541 u103 103),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u62 Z2360 62),(R Z6453 u94 94),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3102,Z7279,Z3102,Z3102⟩⟩,⟨⟨(R u15 Z719 15),(R Z4572 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u1 Z1666 1),(R Z5742 u103 103),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2606,(R Z6719 u70 70),Z2606,Z2606⟩,⟨Z3418,(R Z7458 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R (R Z7738 u47 47) u94 94),(R u65 Z25 65)⟩,⟨(R (R u86 (R Z1125 u70 70) 86) u118 118),Z4726,(R (R u86 (R Z1125 u70 70) 86) u118 118),(R (R u86 (R Z1125 u70 70) 86) u118 118)⟩,⟨Z2030,Z5861,Z2030,Z2030⟩,⟨(R u53 Z2810 53),(R Z6989 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3878,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1291,Z5336,Z1291,Z1291⟩,⟨Z2241,Z6234,Z2241,Z2241⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7169 u64 64),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4378 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1469 u61 61),Z5559,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2454,(R Z6537 u94 94),Z2454,Z2454⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7306 u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4606,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u102 Z1750 102),(R Z5765 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2660,(R Z6788 u70 70),Z2660,Z2660⟩,⟨Z3493,(R Z7483 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R Z7773 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1155,Z5230,Z1155,Z1155⟩,⟨(R Z2081 u103 103),(R Z6012 u70 70),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2880 u64 64),(R Z7013 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z3954,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1336 u94 94),(R Z5381 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2267,Z6302,Z2267,Z2267⟩,⟨(R u121 Z3028 121),Z7197,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4406,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u15 Z1567 15),Z5578,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2488,(R Z6597 u64 64),Z2488,Z2488⟩,⟨(R u96 Z3299 96),(R Z7380 u47 47),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u86 Z908 86),Z4632,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1817 u103 103),(R Z5787 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2690,(R Z6876 u70 70),Z2690,Z2690⟩,⟨Z3548,(R Z7577 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3799,(R Z7800 u47 47),(R u4 Z150 4)⟩,⟨Z1180,(R Z5271 u106 106),Z1180,Z1180⟩,⟨Z2151,(R Z6098 u64 64),Z2151,Z2151⟩,⟨(R u57 Z2916 57),(R (R Z7035 u47 47) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z387,Z4237,Z387,Z387⟩,⟨(R u91 Z1386 91),Z5405,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6366,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3084,(R Z7252 u94 94),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z685 78),(R Z4536 u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1639 96),(R Z5722 u103 103),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6664 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,(R Z7433 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z976 4),Z4662,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z5811,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,Z6912,Z2715,Z2715⟩,⟨Z3603,(R (R Z7649 u47 47) u94 94),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z7715 u47 47),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),Z4696,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5840,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u117 Z2748 117),(R Z6943 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3859,(R Z7843 u47 47),(R u68 Z173 68)⟩,⟨(R u57 Z1253 57),Z5299,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2225,Z6178,Z2225,Z2225⟩,⟨(R u121 Z2940 121),(R Z7117 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z464,Z4291,Z464,Z464⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5545 u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6486,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7286 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4579 u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u65 Z1700 65),(R Z5747 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),(R (R Z6728 u47 47) u70 70),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3425,(R Z7465 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R (R Z7753 u64 64) u94 94),(R u65 Z29 65)⟩,⟨Z1129,(R Z5197 u103 103),Z1129,Z1129⟩,⟨Z2040,(R Z5914 u94 94),Z2040,Z2040⟩,⟨(R u53 Z2820 53),(R Z6996 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1300,(R Z5366 u103 103),Z1300,Z1300⟩,⟨Z2245,(R Z6253 u94 94),Z2245,Z2245⟩,⟨(R u121 Z2976 121),Z7176,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4388,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1473 u61 61),Z5563,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2472,(R Z6549 u94 94),Z2472,Z2472⟩,⟨Z3246,(R Z7340 u47 47),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z843 65),Z4611,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R Z5770 u106 106),Z1771,Z1771⟩,⟨Z2665,(R (R Z6815 u47 47) u70 70),Z2665,Z2665⟩,⟨Z3501,(R Z7488 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,Z7782,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,(R (R Z5258 u103 103) u106 106),Z1161,Z1161⟩,⟨(R u57 Z2093 57),(R (R Z6026 u64 64) u70 70),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2892,(R Z7019 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z345 4),(R Z4210 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1340 u94 94),Z5389,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2278,Z6322,Z2278,Z2278⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7201 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4419,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5585,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2492,(R Z6618 u47 47),Z2492,Z2492⟩,⟨(R u96 Z3309 96),(R Z7391 u64 64),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨(R Z938 u27 27),Z4638,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1827 4),Z5793,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,Z6884,Z2697,Z2697⟩,⟨Z3582,(R Z7602 u47 47),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3805,(R Z7820 u47 47),(R u4 Z156 4)⟩,⟨Z1192,Z5277,Z1192,Z1192⟩,⟨Z2159,Z6112,Z2159,Z2159⟩,⟨(R u57 Z2921 57),Z7044,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4242,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1390 91),Z5411,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,Z6402,Z2325,Z2325⟩,⟨Z3089,Z7260,Z3089,Z3089⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4544 u103 103),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1649 96),(R Z5727 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6680 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3372,(R Z7441 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z984 4),Z4673,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),Z5818,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),(R Z6916 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3633,(R Z7664 u47 47),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,Z7725,(R u1 Z16 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4705,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5846,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z6958 u64 64),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u1 Z180 1),Z3863,(R (R Z7850 u47 47) u64 64),(R u1 Z180 1)⟩,⟨(R u121 Z1270 121),Z5304,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z6206,Z2233,Z2233⟩,⟨(R u121 Z2944 121),(R Z7142 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4297,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1432 96),(R Z5550 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2433,Z6502,Z2433,Z2433⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7291 u47 47) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4592,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1720,(R Z5754 u106 106),Z1720,Z1720⟩,⟨Z2634,(R (R Z6747 u64 64) u70 70),Z2634,Z2634⟩,⟨Z3462,Z7472,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R (R Z7758 u64 64) u94 94),(R u65 Z33 65)⟩,⟨Z1135,Z5205,Z1135,Z1135⟩,⟨(R Z2056 u38 38),(R Z5974 u70 70),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2834 117),Z7001,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z297,Z3886,Z297,Z297⟩,⟨Z1316,(R Z5370 u103 103),Z1316,Z1316⟩,⟨Z2253,Z6274,Z2253,Z2253⟩,⟨(R u57 Z3000 57),Z7183,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4392,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1495 u94 94),Z5568,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6561 u94 94),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3259,(R Z7353 u94 94),Z3259,Z3259⟩⟩,⟨⟨(R Z887 u22 22),Z4623,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1788,(R Z5775 u106 106),Z1788,Z1788⟩,⟨Z2670,(R (R Z6838 u64 64) u70 70),Z2670,Z2670⟩,⟨Z3536,(R Z7549 u47 47),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,Z7787,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1167,(R Z5262 u103 103),Z1167,Z1167⟩,⟨(R u121 Z2123 121),Z6038,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,(R Z7026 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z352 4),Z4220,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1373 91),Z5396,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2290 u106 106),(R Z6340 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3052,(R Z7235 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z631 78),(R Z4520 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5711 u103 103) u106 106),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2497,Z6634,Z2497,Z2497⟩,⟨Z3319,Z7400,Z3319,Z3319⟩⟩,⟨⟨(R u91 Z952 91),Z4646,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1834 4),Z5799,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2701,(R Z6900 u64 64),Z2701,Z2701⟩,⟨Z3587,(R Z7622 u64 64),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,(R Z7827 u47 47),(R u68 Z161 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5282,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨(R u57 Z2928 57),Z7068,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4252,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R (R Z5532 u103 103) u106 106),Z1394,Z1394⟩,⟨Z2344,Z6418,Z2344,Z2344⟩,⟨Z3094,(R Z7264 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z706 15),(R Z4556 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5732 u103 103),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2560,(R Z6692 u47 47),Z2560,Z2560⟩,⟨Z3378,(R Z7447 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z990 4),Z4678,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1883 53),Z5823,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2726 53),Z6923,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3641,(R Z7677 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R Z7734 u94 94),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),Z4712,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1998 u47 47),Z5853,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2806,(R Z6979 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),Z3874,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5311,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2237,(R Z6224 u47 47),Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z7156,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4303,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1447,Z5554,Z1447,Z1447⟩,⟨(R Z2450 u79 79),(R Z6524 u47 47),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3211,(R Z7297 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4600,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1736,(R Z5761 u106 106),Z1736,Z1736⟩,⟨Z2646,(R Z6779 u70 70),Z2646,Z2646⟩,⟨Z3472,(R Z7478 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,(R (R Z7765 u64 64) u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1150,Z5226,Z1150,Z1150⟩,⟨(R u102 Z2071 102),(R (R Z5989 u70 70) u94 94),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2847 117),Z7005,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z3934 u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1329,(R Z5375 u106 106),Z1329,Z1329⟩,⟨Z2258,(R Z6290 u64 64),Z2258,Z2258⟩,⟨(R u57 Z3011 57),Z7191,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4400,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,Z5573,Z1499,Z1499⟩,⟨Z2484,Z6578,Z2484,Z2484⟩,⟨Z3295,Z7364,Z3295,Z3295⟩⟩,⟨⟨(R u86 Z897 86),Z4627,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1813 u103 103),(R Z5780 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2677,(R (R Z6866 u47 47) u70 70),Z2677,Z2677⟩,⟨Z3542,(R Z7566 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3787,(R Z7793 u64 64),(R u4 Z146 4)⟩,⟨Z1176,(R Z5267 u103 103),Z1176,Z1176⟩,⟨(R Z2131 u106 106),Z6070,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2908 u118 118),(R Z7031 u47 47),(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨(R u68 Z367 68),Z4232,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1379 91),Z5400,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2294 u106 106),Z6350,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3075 u64 64),(R Z7245 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4528 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1594,(R Z5717 u103 103),Z1594,Z1594⟩,⟨Z2502,(R Z6650 u64 64),Z2502,Z2502⟩,⟨Z3337,(R Z7420 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z961 91),Z4652,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1848 68),Z5806,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2709,Z6906,Z2709,Z2709⟩,⟨Z3594,(R (R Z7631 u47 47) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3831,(R Z7832 u64 64),(R u68 Z165 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5288,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2213,Z6142,Z2213,Z2213⟩,⟨(R u121 Z2932 121),Z7074,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4275 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1418 u27 27),(R Z5536 u103 103),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2348,Z6442,Z2348,Z2348⟩,⟨Z3098,Z7274,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z711 15),(R Z4566 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1657 96),(R Z5737 u103 103),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2585,(R (R Z6706 u47 47) u64 64),Z2585,Z2585⟩,⟨Z3412,(R (R Z7452 u64 64) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z1006 68),Z4683,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1893 u38 38),Z5828,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u53 Z2732 53),(R Z6931 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3649,(R Z7684 u64 64),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,Z7700,(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),Z4692,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),Z5836,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),Z6940,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3840,(R Z7840 u47 47),(R u68 Z170 68)⟩,⟨(R u96 Z1228 96),Z5295,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,(R Z6168 u64 64),Z2221,Z2221⟩,⟨(R u121 Z2937 121),(R Z7106 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z450,Z4286,Z450,Z450⟩,⟨(R u91 Z1423 91),(R Z5542 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2370 u14 14) u38 38),Z6462,(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨Z3103,(R Z7280 u47 47),Z3103,Z3103⟩⟩,⟨⟨(R u15 Z722 15),(R Z4574 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1689 65),(R Z5743 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u118 118),(R Z6722 u70 70),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3420,Z7459,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R Z7739 u94 94),(R u65 Z26 65)⟩,⟨(R (R (R u86 (R Z1126 u70 70) 86) u94 94) u118 118),Z4727,(R (R (R u86 (R Z1126 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1126 u70 70) 86) u94 94) u118 118)⟩,⟨Z2035,Z5863,Z2035,Z2035⟩,⟨(R u53 Z2817 53),(R Z6991 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3879,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1294,Z5337,Z1294,Z1294⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z7171 u47 47) u64 64),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z546,(R Z4380 u103 103),Z546,Z546⟩,⟨(R Z1470 u61 61),Z5560,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2465,(R Z6538 u94 94),Z2465,Z2465⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7319 u64 64),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u1 Z814 1),Z4607,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5767 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,(R (R Z6790 u47 47) u70 70),Z2661,Z2661⟩,⟨Z3495,(R Z7485 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z7776,Z88⟩,⟨Z1156,Z5231,Z1156,Z1156⟩,⟨Z2083,(R Z6016 u70 70),Z2083,Z2083⟩,⟨(R Z2881 u64 64),(R Z7015 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3958,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1337 u94 94),Z5383,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2268,Z6306,Z2268,Z2268⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7198,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4408,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1568,Z5580,Z1568,Z1568⟩,⟨Z2489,Z6602,Z2489,Z2489⟩,⟨(R u96 Z3300 96),(R Z7385 u47 47),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z914,Z4634,Z914,Z914⟩,⟨Z1818,Z5789,Z1818,Z1818⟩,⟨Z2693,(R (R Z6877 u64 64) u70 70),Z2693,Z2693⟩,⟨Z3550,Z7586,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3800,(R Z7802 u64 64),(R u4 Z152 4)⟩,⟨Z1181,(R Z5273 u106 106),Z1181,Z1181⟩,⟨Z2154,(R Z6100 u64 64),Z2154,Z2154⟩,⟨(R u57 Z2917 57),(R Z7036 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4238,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1387 91),Z5407,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2320 u61 61),Z6370,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3086,(R (R Z7254 u47 47) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z691 78),(R Z4538 u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1640 96),(R Z5724 u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6666,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R Z7434 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z978 4),Z4664,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z5813,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,Z6913,Z2716,Z2716⟩,⟨Z3613,(R (R Z7651 u64 64) u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R Z7717 u64 64),(R u1 Z13 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4697,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5842,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u117 Z2749 117),Z6944,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3860,(R Z7845 u64 64),(R u68 Z174 68)⟩,⟨(R u57 Z1254 57),Z5300,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2226,Z6182,Z2226,Z2226⟩,⟨(R u121 Z2941 121),(R Z7127 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4293,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5546 u106 106),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z6492 u64 64),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7287 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4580 u106 106),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u65 Z1703 65),(R Z5749 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R (R Z6730 u64 64) u70 70),Z2613,Z2613⟩,⟨Z3427,Z7466,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3730,(R Z7754 u94 94),(R u65 Z30 65)⟩,⟨Z1130,Z5201,Z1130,Z1130⟩,⟨Z2047,(R Z5958 u70 70),Z2047,Z2047⟩,⟨(R u53 Z2821 53),(R (R Z6998 u47 47) u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3883,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1302,(R Z5367 u103 103),Z1302,Z1302⟩,⟨Z2246,Z6262,Z2246,Z2246⟩,⟨(R u121 Z2981 121),Z7177,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4389,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1484,Z5565,Z1484,Z1484⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6553 u94 94),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3247,(R Z7342 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z859,Z4612,Z859,Z859⟩,⟨Z1773,(R Z5771 u106 106),Z1773,Z1773⟩,⟨Z2666,(R (R Z6817 u64 64) u70 70),Z2666,Z2666⟩,⟨Z3503,(R Z7500 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,Z7783,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1162,(R Z5259 u103 103),Z1162,Z1162⟩,⟨(R u57 Z2095 57),(R (R Z6028 u64 64) u70 70),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2893,Z7020,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z346 4),(R Z4212 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1368 91),Z5390,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2285,Z6326,Z2285,Z2285⟩,⟨(R u121 Z3039 121),(R Z7214 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4420,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1581 96),(R (R Z5708 u103 103) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2493,Z6622,Z2493,Z2493⟩,⟨(R u96 Z3310 96),(R Z7394 u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R Z941 u27 27),Z4639,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1828 4),Z5795,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,Z6892,Z2698,Z2698⟩,⟨Z3583,(R Z7615 u47 47),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R Z7822 u64 64),(R u4 Z157 4)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5278,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2160,Z6114,Z2160,Z2160⟩,⟨(R u57 Z2922 57),(R Z7050 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4243,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1391 91),Z5412,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2334,Z6406,Z2334,Z2334⟩,⟨Z3090,Z7261,Z3090,Z3090⟩⟩,⟨⟨(R (R u78 (R Z702 u70 70) 78) u94 94),(R Z4550 u103 103),(R (R u78 (R Z702 u70 70) 78) u94 94),(R (R u78 (R Z702 u70 70) 78) u94 94)⟩,⟨(R u96 Z1650 96),(R Z5728 u103 103),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6682,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,Z7442,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z986 4),Z4674,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),Z5819,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z6917,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3635,(R Z7666 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R Z7726 u64 64),(R u1 Z17 1)⟩,⟨(R u117 Z1062 117),Z4707,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1981,Z5847,Z1981,Z1981⟩,⟨(R u53 Z2754 53),(R Z6968 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3866,(R Z7851 u64 64),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),Z5306,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,Z6210,Z2234,Z2234⟩,⟨(R u121 Z2945 121),(R Z7144 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4298,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1433 96),Z5551,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2439,Z6506,Z2439,Z2439⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7292 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4594,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1726,(R Z5757 u106 106),Z1726,Z1726⟩,⟨Z2635,(R Z6755 u70 70),Z2635,Z2635⟩,⟨Z3465,(R Z7473 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R Z7759 u94 94),(R u65 Z34 65)⟩,⟨Z1137,Z5207,Z1137,Z1137⟩,⟨(R u102 Z2067 102),(R Z5978 u70 70),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2836 117),Z7002,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3906,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1317,(R Z5372 u103 103),Z1317,Z1317⟩,⟨Z2254,(R Z6282 u47 47),Z2254,Z2254⟩,⟨(R u57 Z3001 57),(R Z7185 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4394,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1496 u94 94),Z5569,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2481,(R (R Z6565 u64 64) u94 94),Z2481,Z2481⟩,⟨Z3260,(R Z7356 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z888,Z4624,Z888,Z888⟩,⟨Z1789,(R Z5776 u106 106),Z1789,Z1789⟩,⟨Z2671,(R (R (R Z6847 u64 64) u70 70) u94 94),Z2671,Z2671⟩,⟨Z3538,Z7550,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,(R Z7788 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1169,(R Z5263 u103 103),Z1169,Z1169⟩,⟨(R u121 Z2125 121),Z6042,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2905,Z7027,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z353 4),Z4223,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1374 91),Z5397,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2291 u106 106),Z6342,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3072,(R Z7237 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z632 78),(R Z4522 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1588 96),(R (R Z5713 u103 103) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2498,(R Z6642 u47 47),Z2498,Z2498⟩,⟨Z3321,(R Z7401 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u91 Z954 91),Z4647,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1836 4),Z5801,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2703,Z6901,Z2703,Z2703⟩,⟨Z3589,(R Z7624 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3828,(R Z7829 u64 64),(R u68 Z162 68)⟩,⟨(R u86 Z1212 86),Z5284,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2198,(R Z6129 u94 94),Z2198,Z2198⟩,⟨(R (R u57 Z2929 57) u61 61),Z7071,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4270 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1409,(R Z5533 u103 103),Z1409,Z1409⟩,⟨Z2345,Z6422,Z2345,Z2345⟩,⟨Z3095,(R Z7269 u47 47),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z707 15),(R Z4560 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5733 u103 103),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2576,(R Z6700 u64 64),Z2576,Z2576⟩,⟨Z3380,(R Z7448 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z999 68),Z4679,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),Z5824,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),Z6927,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3642,(R Z7679 u47 47),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R Z7735 u94 94),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),Z4718,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2001 u47 47),Z5856,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2807 53),(R Z6981 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R Z5330 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z6226,Z2238,Z2238⟩,⟨(R u57 Z2949 57),(R Z7160 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4304,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1448,Z5555,Z1448,Z1448⟩,⟨(R (R Z2451 u79 79) u103 103),Z6526,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7298,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4601,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1737 u38 38),(R Z5762 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2649,(R Z6781 u70 70),Z2649,Z2649⟩,⟨Z3488,(R Z7480 u47 47),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3746,(R (R Z7766 u47 47) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1151,Z5227,Z1151,Z1151⟩,⟨(R u102 Z2072 102),(R Z5998 u70 70),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2857 u103 103),(R Z7006 u47 47),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3938,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1330,(R Z5376 u106 106),Z1330,Z1330⟩,⟨Z2259,(R Z6292 u64 64),Z2259,Z2259⟩,⟨(R u57 Z3013 57),(R Z7192 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4402,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u62 Z1507 62),Z5574,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2485,Z6581,Z2485,Z2485⟩,⟨Z3296,Z7365,Z3296,Z3296⟩⟩,⟨⟨Z899,Z4628,Z899,Z899⟩,⟨(R Z1814 u103 103),(R Z5782 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2680,(R Z6867 u70 70),Z2680,Z2680⟩,⟨Z3545,Z7567,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3789,(R Z7794 u47 47),(R u4 Z147 4)⟩,⟨Z1177,(R Z5268 u106 106),Z1177,Z1177⟩,⟨Z2138,Z6078,Z2138,Z2138⟩,⟨(R Z2909 u118 118),Z7032,(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨(R u68 Z377 68),Z4233,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1381 91),Z5402,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨Z3076,(R Z7247 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R Z651 u79 79),(R Z4530 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u91 Z1597 91),(R Z5718 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2503,(R Z6652 u64 64),Z2503,Z2503⟩,⟨Z3341,Z7421,Z3341,Z3341⟩⟩,⟨⟨Z966,Z4653,Z966,Z966⟩,⟨(R u68 Z1851 68),Z5807,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2710,(R Z6907 u94 94),Z2710,Z2710⟩,⟨Z3595,(R Z7632 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R Z7834 u47 47),(R u68 Z166 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5289,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R Z2215 u47 47),Z6146,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2933 121),Z7077,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4278,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5537 u103 103),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2349,(R Z6446 u64 64),Z2349,Z2349⟩,⟨Z3099,(R Z7275 u47 47),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z713 15),(R Z4568 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5738 u103 103),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2600,(R (R Z6708 u47 47) u64 64),Z2600,Z2600⟩,⟨Z3413,Z7455,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z1008 68),Z4684,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5829,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2735 53),Z6934,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3651,(R (R Z7686 u47 47) u64 64),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35804 ok35804)
