import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s36349 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 1153029267484344352) (lf 90117)) (node (lf 88253503491431971867082756) (lf 981879283209945132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 131953878499424) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 1022439172210409508) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 138550143148156) (lf 8191327243009885143088) (lf 1646745)) (node (lf 33538124849165) (lf 119858445156442) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074081079438) (lf 119853210615892) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9445818464107210014896) (lf 1022439175968505948) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013707411) (lf 9060483156) (lf 1153042465382170712) (lf 12013707411)) (node (lf 29140480991253) (lf 8855401024664405458996) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 1144052858447954010) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347548) (lf 8191147080333092323342) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403094669) (lf 810743601981456428) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 1135024766056366166) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612375) (lf 1022408384810631188) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260709) (lf 6936804516513626652694) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335431) (lf 3441009) (lf 1153049058693939232) (lf 1335431)) (node (lf 100617059377319) (lf 1144040760732860460) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 138550948364408) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1022425978875985968) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 98965107179572) (lf 8560172056890246201400) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 126455515119718) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948497) (lf 17046470740) (lf 16174948497) (lf 16174948497)) (node (lf 2023651) (lf 1153009474932572172) (lf 2023651) (lf 2023651))) (node (node (lf 12147957909) (lf 117654455762951) (lf 12147957909) (lf 12147957909)) (node (lf 103915996881045) (lf 1080962874132430900) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048106303450790821912) (lf 138546787582052) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304358953199) (lf 1153043559927758862) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 846764701211852940) (lf 8486313016404165951532) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094107697) (lf 138550679928932) (lf 4094107697) (lf 4094107697)) (node (lf 12986944728738600452128) (lf 1022413882503069718) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309885) (lf 7674566195271317061658) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1351813) (lf 3219847) (lf 8117540260117842952228) (lf 1351813)) (node (lf 7046766631) (lf 119858982666330) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 1144031966787190860) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906480301) (lf 1022424880169648188) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745222795) (lf 12483338336) (lf 1153030368875036732) (lf 11745222795)) (node (lf 1450033) (lf 100067638706228) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 117654455844950) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566549) (lf 1153030365653811212) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410071) (lf 126452897726560) (lf 3825410071) (lf 3825410071)) (node (lf 828762948696850582) (lf 12483739744) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610379350171) (lf 1022413881831981068) (lf 122610379350171) (lf 122610379350171)) (node (lf 3416479) (lf 1153018271562596372) (lf 3416479) (lf 3416479))) (node (node (lf 1812127759) (lf 963872586382098476) (lf 1812127759) (lf 1812127759)) (node (lf 55530505150531) (lf 112162669101132) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616135) (lf 1022420479841370138) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 6493992592248802672672) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598033) (lf 94566926286892) (lf 8560118009296671146032) (lf 598033)) (node (lf 15637881001) (lf 963882482120966220) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 8855473095452583051340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992432) (lf 1022431477910601798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 112159112331340) (lf 1153040265016705092) (lf 14026940559)) (node (lf 1466419) (lf 8043699249423435006004) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 1035947767908532314) (lf 122610110882003) (lf 122610110882003)) (node (lf 66528440295513) (lf 6789095451536813932558) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14563942553) (lf 17046757476) (lf 14563942553) (lf 14563942553)) (node (lf 101717040857240) (lf 139651668426828) (lf 101717040857240) (lf 101717040857240)) (node (lf 68725718605901) (lf 1022408384407977998) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162383) (lf 8117261029244364079126) (lf 3162383) (lf 3162383))) (node (node (lf 6509830161) (lf 9298077842039919706156) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821732469624815622) (lf 117660227207254) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 1022431475360464928) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359063) (lf 7231952427191074488352) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548871) (lf 3375461) (lf 8117504229121800667168) (lf 548871)) (node (lf 99517145063587) (lf 981879284820557868) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047159881) (lf 126456320278628) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 1022418281623388198) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 102266662068276) (lf 8560280138883256778800) (lf 1812045835)) (node (lf 97318390292645) (lf 139652607885402) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1135026961187029076) (lf 1712209) (lf 1712209)) (node (lf 9445818463007429755056) (lf 1044959923018727518) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161207443) (lf 126452897726548) (lf 1153049062720471132) (lf 14161207443)) (node (lf 33538661720085) (lf 981883681524891700) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 17046470752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852565098911132447113276) (lf 8191183109130111352846) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832328845) (lf 981880387821846572) (lf 14832328845) (lf 14832328845)) (node (lf 16980091067) (lf 1080983769551077466) (lf 16980091067) (lf 16980091067)) (node (lf 53332690051161) (lf 1022424877485293588) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309863) (lf 8191201127926667378710) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3359091) (lf 7969786163542802956324) (lf 1597579)) (node (lf 127005338427555) (lf 100067639148596) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 981896874993287244) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 1022439173015715888) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270128132100) (lf 112162400952396) (lf 8191291218610912624696) (lf 9887797121270128132100)) (node (lf 97318524510375) (lf 138550143058040) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 139653412601940) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 6789194529629104635916) (lf 2056403) (lf 2056403))) (node (node (lf 10256777027746147745798) (lf 117656804851798) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 6936804533563976614036) (lf 1035926878395613236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311374549144) (lf 139653412749414) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061709118619886) (lf 6051252713483388846100) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 990895282450497676) (lf 918834391085056044) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1441184869865881632) (lf 1135033562149388390) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 843875) (lf 1022425977131155478) (lf 843875) (lf 843875)) (node (lf 3522881) (lf 1153018271965249562) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 3441021) (lf 1153049058962374692) (lf 188423)) (node (lf 3825606697) (lf 17047142574) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114947084) (lf 8855419052257054507084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114734831) (lf 1022438074309378108) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731791) (lf 131953878671472) (lf 8560226102284798001212) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 102266661666868) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974726248130400632900) (lf 139652338810966) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 1153002877996924942) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893717) (lf 9060679776) (lf 5972893717) (lf 5972893717)) (node (lf 1107986675685179542) (lf 12483739768) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 1022425976460066828) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 8560117993903508357140) (lf 3178761) (lf 3178761))) (node (node (lf 6375563279) (lf 1035930180420157484) (lf 6375563279) (lf 6375563279)) (node (lf 55531042086981) (lf 1135019268766662732) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 1022435873004388378) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 8117306070738196004896) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187975) (lf 139649519812613) (lf 8191201142220318539824) (lf 1187975)) (node (lf 11611234467) (lf 117659421818964) (lf 11611234467) (lf 11611234467)) (node (lf 14966989003) (lf 1080976068808933452) (lf 14966989003) (lf 14966989003)) (node (lf 132507192074417) (lf 1044959921408114758) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879587985) (lf 1080976069815566412) (lf 8560262136579375169606) (lf 11879587985)) (node (lf 12282405043) (lf 918833288083767348) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 139652607246426) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466033208) (lf 6493974567954688507918) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6107127827) (lf 139653412855910) (lf 6107127827) (lf 6107127827)) (node (lf 1126003273486450858) (lf 12214632532) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718556749) (lf 1022424877082640398) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227925) (lf 6789122477532624715798) (lf 3227925) (lf 3227925))) (node (node (lf 87650737709102135901454371) (lf 94564443127852) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127008023060679) (lf 117660227403862) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 1044959918857977888) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211609) (lf 8191183119025716002848) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 8117540257918819696672) (lf 286739)) (node (lf 774711505958748292) (lf 1080958476085887020) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638012103) (lf 17047175268) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 1022431475763118118) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 98965106884660) (lf 1153049059767681072) (lf 13624254603)) (node (lf 97318390243469) (lf 138550143058016) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 131948912312404) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 8190993956846249820172) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 138546787287047) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 9298140896832749518900) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 139654083772512) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224653501) (lf 1153024868229808142) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832378005) (lf 819754099771080748) (lf 14832378005) (lf 14832378005)) (node (lf 16980091053) (lf 12214632544) (lf 16980091053) (lf 16980091053)) (node (lf 53332690018337) (lf 1022438071625023508) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 8191327228716233981974) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 1153018272636338212) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 98967724228660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794251) (lf 1080976068271833164) (lf 1794251) (lf 1794251)) (node (lf 8389501005) (lf 1022420481854636088) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835723) (lf 12214919264) (lf 8560262128882793775160) (lf 112711552835723)) (node (lf 131403519221903) (lf 918834391621926964) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586579) (lf 17046634580) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 8560081960708442816524) (lf 1728691) (lf 1728691))) (node (node (lf 819738705199775878) (lf 139652339130454) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002857884217955877012) (lf 1144046258827952180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564262040) (lf 139654889177208) (lf 14564262040) (lf 14564262040)) (node (lf 141304359002353) (lf 7969714097152671875092) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 270363) (lf 100067101638700) (lf 270363) (lf 270363)) (node (lf 13356277955) (lf 139654084345968) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1022439171270885398) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 1153022670011826202) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3383707) (lf 8560118003799113007142) (lf 1237127)) (node (lf 11879653543) (lf 119859251101786) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 1035940071327137868) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958119) (lf 140754334220348) (lf 1958119) (lf 1958119))) (node (node (lf 3288473613) (lf 17047175173) (lf 8560262131081817030716) (lf 3288473613)) (node (lf 132503030849681) (lf 102266661797940) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974726248130400518164) (lf 1035945570093285462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147479) (lf 6789077437138304417806) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893333) (lf 126452763508836) (lf 10268893333) (lf 10268893333)) (node (lf 8120639541) (lf 963882482657837132) (lf 8120639541) (lf 8120639541)) (node (lf 9224362949183415074970) (lf 1022439170599796748) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293449) (lf 8191291198819703324692) (lf 3293449) (lf 3293449))) (node (node (lf 778263) (lf 139650460385324) (lf 778263) (lf 778263)) (node (lf 97926681115943860034904068) (lf 12483035220) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394310) (lf 140752723329050) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260753) (lf 6936768493214165762080) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187973) (lf 98967724531764) (lf 1153029268558086192) (lf 1187973)) (node (lf 12550791339) (lf 131953073193044) (lf 12550791339) (lf 12550791339)) (node (lf 14966988943) (lf 1144052857508429900) (lf 14966988943) (lf 14966988943)) (node (lf 141303419347153) (lf 1022439175163199568) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1543675923) (lf 139651668025420) (lf 8117540284307098763344) (lf 1543675923)) (node (lf 12550856883) (lf 981883680853753908) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 1135026961187111002) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024123) (lf 7969714093854136991758) (lf 1024123) (lf 1024123))) (node (node (lf 14698111115) (lf 138547525812344) (lf 14698111115) (lf 14698111115)) (node (lf 1126002723126591642) (lf 138550679928916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353229) (lf 1022438071222370318) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 8117288050842128351254) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 1135001672419541036) (lf 12013854883) (lf 12013854883)) (node (lf 15503909063) (lf 119859250495578) (lf 15503909063) (lf 15503909063)) (node (lf 131957033582760) (lf 1022413883442593828) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359067) (lf 7969840204539308245024) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 8191345248612301635616) (lf 1335429)) (node (lf 1368103) (lf 1080958476085919788) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 139653413290086) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 140752723427366) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 1080962875541815348) (lf 8191201146618365050936) (lf 11476885643)) (node (lf 103915460010125) (lf 11677925476) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461164236816) (lf 126450683117652) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056437) (lf 6051252709085342334988) (lf 2056437) (lf 2056437))) (node (node (lf 10182981044251920580612) (lf 17046339591) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134702859493557) (lf 98964100350004) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287332377) (lf 126451891093604) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872513900345131196) (lf 8191327224318187470862) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684796045) (lf 7896017206044386557996) (lf 12684796045) (lf 12684796045)) (node (lf 499745) (lf 17047142496) (lf 499745) (lf 499745)) (node (lf 53332555735073) (lf 1022401787874983958) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522869) (lf 8560289131788860375062) (lf 3522869) (lf 3522869)))) (node (node (node (lf 303109) (lf 3473785) (lf 7969840206738331500580) (lf 303109)) (node (lf 1384489) (lf 139650057748532) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8043744298613848326220) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 1022435875017654328) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758734477) (lf 17047142533) (lf 1153042463234687032) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 100067638509620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 8855419057754612645974) (lf 14698569923) (lf 14698569923)) (node (lf 8121131109) (lf 8560117989505461846028) (lf 8121131109) (lf 8121131109))) (node (node (lf 963870385950048390) (lf 139652607549530) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669479) (lf 112162669772876) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 1022401787203895308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304291885296) (lf 6789140490831622602772) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 6375612439) (lf 1135007173199233068) (lf 6375612439) (lf 6375612439)) (node (lf 14161600707) (lf 112162668970060) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1022407285701640218) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 8560262112390119358490) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204807) (lf 95669055447084) (lf 6936804530807277813808) (lf 204807)) (node (lf 12416524453) (lf 12483674232) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 1035940071327170636) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958063) (lf 1022438074846249028) (lf 1958063) (lf 1958063))) (node (node (lf 5436219409) (lf 963882476215304199) (lf 1153043563014766652) (lf 5436219409)) (node (lf 1080961229026328744) (lf 1135009372759359540) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106488855) (lf 1135024762164019286) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 8117243010447808053262) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780629) (lf 8053882887) (lf 10805780629) (lf 10805780629)) (node (lf 101717107974313) (lf 1035940076695896140) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332555817037) (lf 1022399588314824718) (lf 53332555817037) (lf 53332555817037)) (node (lf 3244301) (lf 1153042460818767892) (lf 3244301) (lf 3244301))) (node (node (lf 270353) (lf 918828888426643500) (lf 270353) (lf 270353)) (node (lf 112163609419908) (lf 12483231828) (lf 112163609419908) (lf 112163609419908)) (node (lf 1908841) (lf 1022418281220735008) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 8191147090228696973344) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253521) (lf 11678031972) (lf 8191291214212866113584) (lf 1253521)) (node (lf 1417261) (lf 117659421900886) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 1080981565829988436) (lf 14966907023) (lf 14966907023)) (node (lf 141303419314353) (lf 1022439175700070488) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3422773267) (lf 119855827861588) (lf 1153042464845299792) (lf 3422773267)) (node (lf 12550824083) (lf 1135006070466052148) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 1144040763819868250) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056411) (lf 6789140487533087719438) (lf 2056411) (lf 2056411))) (node (node (lf 10805797013) (lf 139654889177093) (lf 10805797013) (lf 10805797013)) (node (lf 8389107757) (lf 117659958804566) (lf 8389107757) (lf 8389107757)) (node (lf 6510338139) (lf 140754333843470) (lf 6510338139) (lf 6510338139)) (node (lf 3359011) (lf 1153012774138593302) (lf 3359011) (lf 3359011))) (node (node (lf 29140078370853) (lf 963864884968865836) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416071) (lf 1135026965348057178) (lf 5436416071) (lf 5436416071)) (node (lf 131957033337000) (lf 1022425978070679588) (lf 131957033337000) (lf 131957033337000)) (node (lf 3490139) (lf 7305793446681575456800) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 8560181050895361425440) (lf 90119)) (node (lf 88255274378863047984037892) (lf 981879283478380588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 12483231840) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 1044959919126413348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 17047076997) (lf 8560262124484747264048) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 119858445189210) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978771065159822) (lf 119853479051348) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8892402629997261095088) (lf 1044959922884509788) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161191059) (lf 8926298196) (lf 1153043564893814872) (lf 14161191059)) (node (lf 33538930286629) (lf 963869284357554228) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 126450683117664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050675347516) (lf 1153018271159943182) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684845205) (lf 102266259734572) (lf 12684845205) (lf 12684845205)) (node (lf 139100906021045) (lf 139652339515478) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587355) (lf 1022413882368851988) (lf 17114587355) (lf 17114587355)) (node (lf 3309861) (lf 8117396137233185439766) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3457393) (lf 1153012775078117412) (lf 1597575)) (node (lf 127005338443943) (lf 1144046258291081260) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107537483) (lf 17047175288) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 1022431476434206768) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887652990688889487364) (lf 139650057412660) (lf 1153029269094957112) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 139653413191782) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178579145) (lf 1080990361923141716) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 7969732107153134878732) (lf 2023635) (lf 2023635))) (node (node (lf 810731505810817156) (lf 117656804687958) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460773) (lf 98964100382772) (lf 134702859460773) (lf 134702859460773)) (node (lf 103972048137830297584074776) (lf 17046634596) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304358953183) (lf 1153049057485979662) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 990879889287708812) (lf 810742498980167724) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4094107681) (lf 17047142500) (lf 4094107681) (lf 4094107681)) (node (lf 12986944728738332016672) (lf 1022418280549646358) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3350935) (lf 8117288053041151606810) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3375485) (lf 8560262117887677497380) (lf 1613957)) (node (lf 3288670245) (lf 12215238752) (lf 3288670245) (lf 3288670245)) (node (lf 59928551661581) (lf 981896875395989580) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1022425979681292348) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 12483035143) (lf 7969930291925018607676) (lf 783705509597364358)) (node (lf 3288703017) (lf 1135007173736103988) (lf 3288703017) (lf 3288703017)) (node (lf 51133264076821) (lf 1080981565830070358) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566517) (lf 8560262104693537964044) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 131950321729632) (lf 5972893719) (lf 5972893719)) (node (lf 1107986675685277862) (lf 12483739748) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733373595) (lf 1022418279878557708) (lf 121510733373595) (lf 121510733373595)) (node (lf 3514795) (lf 7231952420594004721684) (lf 3514795) (lf 3514795))) (node (node (lf 221207) (lf 981886984891613228) (lf 221207) (lf 221207)) (node (lf 55531042021443) (lf 1035940076964331596) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 1022424877887946778) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375437) (lf 6789140497428692369440) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335897) (lf 94567060504620) (lf 1153022671488221232) (lf 335897)) (node (lf 8560118009301034123428) (lf 981896880630480972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854107422429315212) (lf 1035940072535146572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510795824) (lf 1022435875957178438) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 112156897542151) (lf 1153042464039993412) (lf 10805715085)) (node (lf 3557187619) (lf 918833286473154612) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 1080983764853325914) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 7674539167076483022862) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14564139161) (lf 1080990363466727526) (lf 14564139161) (lf 14564139161)) (node (lf 833265998702641304) (lf 117659958689876) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332555767885) (lf 1022413881966198798) (lf 53332555767885) (lf 53332555767885)) (node (lf 3211535) (lf 8191048005539336503318) (lf 3211535) (lf 3211535))) (node (node (lf 10805772432) (lf 1144026467081486380) (lf 10805772432) (lf 10805772432)) (node (lf 12027736550504451858438) (lf 117660227240022) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66528037642341) (lf 1022435873407041568) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424599) (lf 7674674284960909033504) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 8191291205416773091360) (lf 155659)) (node (lf 99517413499043) (lf 9298140892434703007788) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 131953878499428) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 1022420480646676518) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 102266662084660) (lf 1153042462697816112) (lf 9597722763)) (node (lf 97318390292621) (lf 11677761632) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 139652607197268) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 140752723886174) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 131950455947348) (lf 1153049062854688862) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 8486484157588052852788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 1080990361923141728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 8560117990604973473806) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832607387) (lf 95669055127596) (lf 14832607387) (lf 14832607387)) (node (lf 12685058221) (lf 119858982223962) (lf 12685058221) (lf 12685058221)) (node (lf 53332690051153) (lf 1022425976996937748) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326247) (lf 1153024868766679062) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3424627) (lf 8117360116132747804708) (lf 1335443)) (node (lf 127005875298467) (lf 102266662404148) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698520779) (lf 112156629172300) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 1044959919931719728) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797121270329483268) (lf 12214902868) (lf 1153035866164822072) (lf 9887797121270329483268)) (node (lf 97318524510351) (lf 17047076984) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 131949449314388) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 7969786150348663422988) (lf 2056371) (lf 2056371))) (node (node (lf 100615582834835) (lf 1135024762902249558) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 1144040761269731380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564376728) (lf 1144052859253260390) (lf 14564376728) (lf 14564376728)) (node (lf 1153061709118619870) (lf 6493974571253223391252) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 990895282853150860) (lf 100067101540396) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1597507) (lf 139653413257318) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 1022431474689376278) (lf 811075) (lf 811075)) (node (lf 3547567) (lf 6936804518712649908250) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3473789) (lf 6789194543922755797030) (lf 319495)) (node (lf 7046832169) (lf 112162669707340) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939107644646129676) (lf 981896877006602316) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974511) (lf 1022439173821022268) (lf 1974511) (lf 1974511))) (node (node (lf 3288473615) (lf 12483338360) (lf 1153035866433257532) (lf 3288473615)) (node (lf 97318524526737) (lf 963872586918969396) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974726248130400632852) (lf 1035945568885309526) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549813) (lf 5682272792713718054926) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825475609) (lf 138547525812320) (lf 3825475609) (lf 3825475609)) (node (lf 1107986125593821334) (lf 138550948839548) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675210) (lf 1022431474018287628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 1153022669609173012) (lf 3211529) (lf 3211529))) (node (node (lf 778267) (lf 1080966176693944364) (lf 778267) (lf 778267)) (node (lf 97926090784102505085681668) (lf 139651668459596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288167) (lf 1022438072027676698) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539277) (lf 8191093047033168429088) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1253511) (lf 139649520541740) (lf 8560136023695180660784) (lf 1253511)) (node (lf 12550774955) (lf 119858445107284) (lf 12550774955) (lf 12550774955)) (node (lf 14027415695) (lf 1144046260438564940) (lf 14027415695) (lf 14027415695)) (node (lf 141303419363537) (lf 140752723689542) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14027071633) (lf 112159246712908) (lf 1153040265150922822) (lf 14027071633)) (node (lf 12550840499) (lf 9298077846437966217268) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 1035947767908565082) (lf 122610110881943) (lf 122610110881943)) (node (lf 113643491687329514818043960) (lf 6789122473134578204686) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627475) (lf 139653412601863) (lf 12550627475) (lf 12550627475)) (node (lf 1126003273486450842) (lf 126456051843156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053766861) (lf 1022425976594284558) (lf 139103053766861) (lf 139103053766861)) (node (lf 3277077) (lf 6936696430122569564182) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 94564711563308) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 1135024766324801622) (lf 14430036163) (lf 14430036163)) (node (lf 132506789404873) (lf 140752723378208) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227993) (lf 8560118000500578123808) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 8191327234213792120864) (lf 77978150488493595035746308)) (node (lf 810740302977712260) (lf 94566053838892) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399365) (lf 1080990366889279590) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 1022435873809694758) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 98964972798004) (lf 7674692312553558081592) (lf 10403045515)) (node (lf 130304007577765) (lf 17047076960) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632368042000) (lf 8053850196) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 1152999579327774732) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 138547525812308) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 1144034164199866420) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 138546787582048) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224522429) (lf 1153029266276384782) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684894349) (lf 837768498280562732) (lf 12684894349) (lf 12684894349)) (node (lf 1135011022429913260) (lf 131953610063968) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332689952801) (lf 1022439171136667668) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162419) (lf 1153040261929697302) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3408249) (lf 6936804524210208047140) (lf 1089541)) (node (lf 8486322021408760414342) (lf 98967724261428) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663115) (lf 112158239785036) (lf 1663115) (lf 1663115)) (node (lf 8389500973) (lf 1022424879901212728) (lf 8389500973) (lf 8389500973))) (node (node (lf 11611021453) (lf 12214902884) (lf 1153040264211398712) (lf 11611021453)) (node (lf 96218744414351) (lf 100067638411316) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 139654889177172) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 1153018271025725452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963853893275631750) (lf 119855827910746) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424645268) (lf 1135006070466347060) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1794139) (lf 1022395190134030348) (lf 1794139) (lf 1794139)) (node (lf 141304291885296) (lf 8117288049742616723476) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 6375612443) (lf 100067101671468) (lf 6375612443) (lf 6375612443)) (node (lf 13624713411) (lf 138550679928952) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1044959918186889238) (lf 1859747) (lf 1859747)) (node (lf 3260741) (lf 1153024869035114522) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1368199) (lf 98964972404743) (lf 1153024869840420902) (lf 1368199)) (node (lf 12416524455) (lf 12483674208) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 112158239883340) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 1022425980218163268) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 17047175301) (lf 1153040264479834172) (lf 5435957261)) (node (lf 132503030833321) (lf 1035930180957028404) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 1144040763551432790) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 6936651389728249266190) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 126452897726564) (lf 10805780631) (lf 10805780631)) (node (lf 8120639529) (lf 981896881167351884) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956382669815962) (lf 1044959917515800588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 8191327227616722354196) (lf 3326217) (lf 3326217))) (node (node (lf 778255) (lf 918828887621337132) (lf 778255) (lf 778255)) (node (lf 918844288368394372) (lf 12483067988) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 1022407286104293408) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 7674638256163890004000) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253509) (lf 12215238791) (lf 1153030368069730352) (lf 1253509)) (node (lf 11745452171) (lf 11677925460) (lf 11745452171) (lf 11745452171)) (node (lf 16040730767) (lf 981902372551442516) (lf 16040730767) (lf 16040730767)) (node (lf 141303419347121) (lf 1044959922079203408) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1812111379) (lf 139651667558407) (lf 8191327260602071187536) (lf 1812111379)) (node (lf 12282388643) (lf 98962489638964) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 139652607279194) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007707) (lf 8117288046444081840142) (lf 1007707) (lf 1007707))) (node (node (lf 14698373275) (lf 17046741112) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 17047142484) (lf 1548349) (lf 1548349)) (node (lf 138553297944780) (lf 1022439170734014478) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211543) (lf 8191075027137100775446) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 139649520140332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 1035947773545726042) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110232232) (lf 1022418281489170468) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3391835) (lf 8117414157129253093408) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1153042461624074272) (lf 1597573)) (node (lf 1324080283297005574) (lf 94566053871660) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15638077641) (lf 131953878564976) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 1022418282294476848) (lf 2056363) (lf 2056363))) (node (node (lf 13624369291) (lf 1080962875676033076) (lf 1153024871048380472) (lf 13624369291)) (node (lf 130303739076749) (lf 138550143058020) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 131948912345172) (lf 14027432137) (lf 14027432137)) (node (lf 2007267) (lf 7969714092754625363980) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840614172431630340) (lf 17046757460) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 1135006070466150452) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 139653412601956) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445872513900345000124) (lf 1153040261392826382) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832279693) (lf 8043591158634331406380) (lf 14832279693) (lf 14832279693)) (node (lf 466993) (lf 126456051843172) (lf 466993) (lf 466993)) (node (lf 53332287299617) (lf 1022405086409916438) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178809) (lf 1153043560464629782) (lf 3178809) (lf 3178809)))) (node (node (node (lf 565253) (lf 3506553) (lf 8191201135623248773156) (lf 565253)) (node (lf 2751782949) (lf 12483739822) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 963882476886474828) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177901) (lf 1022438074040942648) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046280383705464964) (lf 17047142407) (lf 1153043562746331192) (lf 7527046280383705464964)) (node (lf 1071953480082866318) (lf 100067638542388) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14698569875) (lf 981902374564741206) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 7969840193544191967244) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 139652607565914) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 12483739732) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 1022405085738827788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249059056) (lf 1153011674492731412) (lf 17249059056) (lf 17249059056))) (node (node (lf 270351) (lf 139650191949868) (lf 270351) (lf 270351)) (node (lf 14161633475) (lf 963882482926272588) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1022408385213284378) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227975) (lf 8191345245313766752282) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598023) (lf 810742499852582956) (lf 7969822198936891752496) (lf 598023)) (node (lf 15637749925) (lf 138550948774012) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 1080976068271964236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 1022439174357893188) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 963882479503720524) (lf 1153049060572987452) (lf 9731956877)) (node (lf 1080961229026328720) (lf 139650460450868) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641372183) (lf 139652339007574) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 8559964868217642598414) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393365) (lf 138547391594596) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974297) (lf 1080976072969683020) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725987057755) (lf 1022401787338113038) (lf 68725987057755) (lf 68725987057755)) (node (lf 3260685) (lf 5903651740395191353366) (lf 3260685) (lf 3260685))) (node (node (lf 6509830161) (lf 918828888695078956) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 138550948364372) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 1022420480244023328) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473749) (lf 8560081971703559094304) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1384593) (lf 131953073365104) (lf 8560226095687728234544) (lf 1384593)) (node (lf 33538393350181) (lf 117659421933654) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845455) (lf 117655797940308) (lf 16040845455) (lf 16040845455)) (node (lf 132506789224625) (lf 1044959922616074328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5570256915) (lf 6443139077) (lf 1153043564356943952) (lf 5570256915)) (node (lf 1482805) (lf 139650057011252) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 1144046261378089050) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 1153011674090078222) (lf 2056379) (lf 2056379))) (node (node (lf 10805797005) (lf 139654889250940) (lf 10805797005) (lf 10805797005)) (node (lf 68723570810925) (lf 1035945574254035030) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338135) (lf 1022399588717477908) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 7969786155846221561878) (lf 3178789) (lf 3178789))) (node (node (lf 55528357437477) (lf 8855401020266358947884) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286983) (lf 139652607983706) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 1022431475628900388) (lf 909421) (lf 909421)) (node (lf 3318163) (lf 7969876233336327274528) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 1153030366995988512) (lf 155655)) (node (lf 88255274414891845003001860) (lf 8486484153190006341676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 138550948364384) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 140752723410980) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 17047076871) (lf 1153040263674527792) (lf 7379454317793767374980)) (node (lf 90673421184014633310388236) (lf 1080983769014206554) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071978771065127054) (lf 1035947767908483156) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9445818464107209818288) (lf 140752723869788) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403111059) (lf 6711574535) (lf 1153049062452035672) (lf 10403111059)) (node (lf 33538930286613) (lf 1144031965176578100) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 131948912345184) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050675216444) (lf 6936804512115580141582) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14832328853) (lf 918829993038544940) (lf 14832328853) (lf 14832328853)) (node (lf 12685107373) (lf 119858982027354) (lf 12685107373) (lf 12685107373)) (node (lf 17114587351) (lf 1022418280415428628) (lf 17114587351) (lf 17114587351)) (node (lf 3162407) (lf 8191183113528157863958) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3482023) (lf 6789194542823244169252) (lf 1204363)) (node (lf 127005875314855) (lf 139649520435244) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107521035) (lf 139654889685116) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 1022435874480783408) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797105876965343236) (lf 139650057429044) (lf 7969930289725995352120) (lf 9887797105876965343236)) (node (lf 8707709974640019669132) (lf 131953073258608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178579089) (lf 126451891093588) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 8191093036038052151308) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1035945570965700694) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 139650057142324) (lf 134702859460757) (lf 134702859460757)) (node (lf 103972048137830297449857048) (lf 139654889177188) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304358887647) (lf 5903633724897170210836) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 990895282853200020) (lf 1144013272941756460) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4094042145) (lf 1080990366620844134) (lf 4094042145) (lf 4094042145)) (node (lf 12986944727638820388896) (lf 1022420479572934678) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408193) (lf 8191075029336124031002) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1153040262869221412) (lf 1105927)) (node (lf 3825541157) (lf 12215238756) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 981896875664425036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211047) (lf 1022431477239513148) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 12483354720) (lf 8117504244514963456060) (lf 1187857)) (node (lf 3288702993) (lf 139650192015412) (lf 3288702993) (lf 3288702993)) (node (lf 48933972254741) (lf 117655798022230) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 1153040261258608652) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797333) (lf 131950455947360) (lf 2214797333) (lf 2214797333)) (node (lf 1107986675685277846) (lf 126456320933990) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610245066907) (lf 1022420478901846028) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7969822183543728963604) (lf 3547567) (lf 3547567))) (node (node (lf 6375563287) (lf 102266124894252) (lf 6375563287) (lf 6375563287)) (node (lf 55530505183301) (lf 1080976073238118476) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 1022425977399590938) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440973) (lf 6936714450018637217824) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598057) (lf 1080958476085460999) (lf 7969840213335401267248) (lf 598057)) (node (lf 1400875) (lf 112161863761996) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 9298194953222417596492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488242360368) (lf 1022438074980466758) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456909) (lf 112159246549068) (lf 1153043563551637572) (lf 11879456909)) (node (lf 3557187603) (lf 918833286741590068) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 119854821277786) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164312) (lf 1153006176531857422) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7969822190145161576596) (lf 1135033558995271782) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717040758936) (lf 119858981978196) (lf 101717040758936) (lf 101717040758936)) (node (lf 68725987057749) (lf 1022418280012775438) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178773) (lf 1153006177068728342) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 963864884029325356) (lf 2617548835) (lf 2617548835)) (node (lf 14430052551) (lf 1035945574522470486) (lf 14430052551) (lf 14430052551)) (node (lf 66527500738633) (lf 1022438072430329888) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490135) (lf 7969822190140798730272) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 8560226086891635212320) (lf 286731)) (node (lf 99517413531813) (lf 1144034163662995500) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 12483231844) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 1022424878693253158) (lf 1941675) (lf 1941675))) (node (node (lf 10403029131) (lf 98964972666932) (lf 8560289146082511536176) (lf 10403029131)) (node (lf 95119232770189) (lf 131953073193056) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 6711672916) (lf 53331750395921) (lf 53331750395921)) (node (lf 958547) (lf 140753059471464) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 8053751815) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 8855419039062914973748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 1135033558256894048) (lf 1777753) (lf 1777753)) (node (lf 141304224719037) (lf 1153022669206519822) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805747853) (lf 95669055160364) (lf 10805747853) (lf 10805747853)) (node (lf 139100905971885) (lf 1135026965079621722) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051105) (lf 1022431474555158548) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457325) (lf 1153030366324899862) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3506547) (lf 8191147092427720228900) (lf 1597587)) (node (lf 127005875364007) (lf 98967724130356) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980235) (lf 112156897607756) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 140752723509296) (lf 7315693645) (lf 7315693645))) (node (node (lf 11610988683) (lf 117659959074902) (lf 8117540271112959230008) (lf 11610988683)) (node (lf 97318524477583) (lf 139654889586812) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 139654083772500) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 8117360102938608271372) (lf 1859795) (lf 1859795))) (node (node (lf 118209782161559) (lf 139652339114070) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 1080962874669400116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374549144) (lf 139654083838064) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061709118554334) (lf 6789122476433113088020) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 2214813719) (lf 963870387358842924) (lf 2214813719) (lf 2214813719)) (node (lf 4765294659) (lf 131953610129520) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 1022435872735952918) (lf 811043) (lf 811043)) (node (lf 3359043) (lf 7969822186842263846938) (lf 3359043) (lf 3359043)))) (node (node (node (lf 581639) (lf 3506557) (lf 8560081975002093977638) (lf 581639)) (node (lf 7046897705) (lf 12483674196) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114897932) (lf 9298140910026889052236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194287) (lf 1044959920737026108) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957263) (lf 138550948438140) (lf 8117540273311982485564) (lf 5435957263)) (node (lf 132503030849709) (lf 981886985428484148) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974708232082422267924) (lf 117655798054998) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16913440948) (lf 5903633721598635327502) (lf 16913440948) (lf 16913440948))) (node (node (lf 5972959257) (lf 17046741088) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 17047175350) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1022435872064864268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 7969840197942238478356) (lf 3227913) (lf 3227913))) (node (node (lf 188431) (lf 102266125090860) (lf 188431) (lf 188431)) (node (lf 97926681079912863791333380) (lf 117660227125332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1022439171539320858) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211601) (lf 8191102054232423186464) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384583) (lf 139649519812615) (lf 1153024870511509552) (lf 1384583)) (node (lf 11611234443) (lf 11677728852) (lf 11611234443) (lf 11611234443)) (node (lf 14966988999) (lf 1135019264605880396) (lf 14966988999) (lf 14966988999)) (node (lf 132507191877809) (lf 1022435876628267088) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 1135019265344110668) (lf 1153042464174211142) (lf 14027202705)) (node (lf 12148170915) (lf 1144026467618357300) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 1080983764853358682) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543862660726840) (lf 6936696425724523053070) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14698111123) (lf 139653412872294) (lf 14698111123) (lf 14698111123)) (node (lf 1126003273486385306) (lf 131953610063956) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832853197) (lf 1022431474152505358) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 7674566193072293806102) (lf 3293461) (lf 3293461))) (node (node (lf 11476967587) (lf 1080958476085788716) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 139652339548246) (lf 15503777987) (lf 15503777987)) (node (lf 132506789404841) (lf 140754333990944) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277145) (lf 1153022670414479392) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 8560262115688654241824) (lf 1138821)) (node (lf 810742502000967812) (lf 1135001672419639340) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564270277) (lf 126456320426086) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 1022438072832983078) (lf 1859787) (lf 1859787))) (node (node (lf 11476787339) (lf 98962757812231) (lf 7969840217733447778360) (lf 11476787339)) (node (lf 103915728511117) (lf 126455514972260) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716465226405969936) (lf 138546787385428) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 111830139851395718072385586) (lf 8191029985643268849676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801155093) (lf 17046339589) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 98962758172724) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332425) (lf 17046634592) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664395965) (lf 1153030365788028942) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832377997) (lf 7527082324569524437036) (lf 14832377997) (lf 14832377997)) (node (lf 499769) (lf 12214796384) (lf 499769) (lf 499769)) (node (lf 53332555800657) (lf 1044959918052671508) (lf 53332555800657) (lf 53332555800657)) (node (lf 3424565) (lf 8191345243114743496726) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106501) (lf 3424633) (lf 8560118002699601379364) (lf 106501)) (node (lf 8486322024707362447494) (lf 1080962878293278772) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14698504387) (lf 1135019264605585484) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 1022425979412856888) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758505101) (lf 12214919288) (lf 8191345261806441168952) (lf 13758505101)) (node (lf 792729753094504590) (lf 963870387895713844) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14430134467) (lf 981902372954128470) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 7231952416195958210572) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 1035947770123173978) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 139650057306164) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189211) (lf 1022398488668962828) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304291885296) (lf 8191075026037589147668) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 2214780943) (lf 1080963977670688812) (lf 2214780943) (lf 2214780943)) (node (lf 14161584323) (lf 17047142520) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971973) (lf 140752723296278) (lf 59930430971973) (lf 59930430971973)) (node (lf 3342661) (lf 1153029267081691162) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 8926265351) (lf 1153029267886997542) (lf 1630343)) (node (lf 15637749927) (lf 12483674212) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 1135019264605683788) (lf 121510062301325) (lf 121510062301325)) (node (lf 2089199) (lf 1022431477776384068) (lf 2089199) (lf 2089199))) (node (node (lf 3288604689) (lf 17047175175) (lf 8191345264005464424508) (lf 3288604689)) (node (lf 132503030833297) (lf 1080966177230815284) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 1080981566367072342) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 7674521152677973508110) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 131950455947364) (lf 12416393367) (lf 12416393367)) (node (lf 8120639513) (lf 112162400632908) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 140752723214348) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 8560262109091584475156) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 7896125292435443646508) (lf 1318945) (lf 1318945)) (node (lf 109964384813188) (lf 126456320278612) (lf 109964384813188) (lf 109964384813188)) (node (lf 8781695141208057757862) (lf 1022408385615937568) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375445) (lf 7969786161343779700768) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384581) (lf 12483674245) (lf 7969930285327948841008) (lf 1384581)) (node (lf 12550758563) (lf 138550143058004) (lf 12550758563) (lf 12550758563)) (node (lf 14966939847) (lf 117654455763028) (lf 14966939847) (lf 14966939847)) (node (lf 132507057660081) (lf 140752723771472) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 139651668041804) (lf 1153040265822011472) (lf 3422724115)) (node (lf 12282388627) (lf 98962758074420) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 8855473103149164445786) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072827) (lf 8560009904213916385294) (lf 2072827) (lf 2072827))) (node (node (lf 120409073868947) (lf 17046634503) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094074925) (lf 981902378725490774) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1044959917650018318) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 8560009908611962896406) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 8043744281021662281772) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1080983769819512922) (lf 1646665) (lf 1646665)) (node (lf 128108541313192) (lf 1022420480512458788) (lf 128108541313192) (lf 128108541313192)) (node (lf 3440987) (lf 8191201133424225517600) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 8560289137286418513952) (lf 1138823)) (node (lf 10847144904496058220550) (lf 1135001672419672108) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638143177) (lf 1135039059975962736) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 1022420481317765168) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 98964972961844) (lf 7969876246530466807864) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 17047076964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948557) (lf 8053882964) (lf 16174948557) (lf 16174948557)) (node (lf 2007251) (lf 8117288045344570212364) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645284720644) (lf 981902375571374166) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702591025317) (lf 139650057109556) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426865689) (lf 131949449314404) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445872513899808129212) (lf 1153042460416114702) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832607381) (lf 810742497369554988) (lf 14832607381) (lf 14832607381)) (node (lf 466977) (lf 131953610063972) (lf 466977) (lf 466977)) (node (lf 12986944728738600517712) (lf 1022407285433204758) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244349) (lf 1153049058022850582) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1155205) (lf 3539321) (lf 1153024869706203172) (lf 1155205)) (node (lf 3288670247) (lf 12215238740) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 963882478497087564) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 1044959920468590648) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 17047142535) (lf 1153049060304551992) (lf 1171471)) (node (lf 1071953480082833550) (lf 1035927981933772852) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 981902380672499858) (lf 9298140915524447191126) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131061) (lf 8191201122429109239820) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 6711672839) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 117660227911766) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 1022407284762116108) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249042672) (lf 6789194534027151147028) (lf 17249042672) (lf 17249042672))) (node (node (lf 6375612431) (lf 918836590108311596) (lf 6375612431) (lf 6375612431)) (node (lf 8338874188302428700867) (lf 981896881435787340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 1022413882771505178) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260743) (lf 1153042461221421082) (lf 3260743) (lf 3260743)))) (node (node (node (lf 204817) (lf 810742499986800684) (lf 8117396151526836600880) (lf 204817)) (node (lf 12416589993) (lf 17047175342) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 112158239916108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 1044959921273897028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 981896878013235276) (lf 1153030369411907652) (lf 10805715087)) (node (lf 1080961229026295952) (lf 918833285667848244) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151174) (lf 1144052858179518550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 1153003977508569102) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877013) (lf 17046741092) (lf 14563877013) (lf 14563877013)) (node (lf 833265998702641304) (lf 112162400829516) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398294605) (lf 1022405085873045518) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293453) (lf 6789095455934860443670) (lf 3293453) (lf 3293453))) (node (node (lf 794657) (lf 8855355984270085161004) (lf 794657) (lf 794657)) (node (lf 12027664485213765386246) (lf 17047175252) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500755045) (lf 1022424878290599968) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 1153018272367902752) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646737) (lf 11678031992) (lf 1153035865627951152) (lf 1646737)) (node (lf 26941055082509) (lf 117659422097494) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065159878) (lf 1135024762163740756) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303419117745) (lf 140752723837016) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10134659219) (lf 8926265428) (lf 8191345279398627213400) (lf 10134659219)) (node (lf 33538661834789) (lf 8043744285419708792884) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804653068439) (lf 1135026961187274842) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 1153012773601722382) (lf 2072701) (lf 2072701))) (node (node (lf 12684894363) (lf 139654889177095) (lf 12684894363) (lf 12684894363)) (node (lf 1423205656064065580) (lf 1080981570527821910) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 6376087639) (lf 1022405086275698708) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 8191147084731138834454) (lf 3195173) (lf 3195173))) (node (node (lf 55528894308389) (lf 963864886311043116) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028807) (lf 12483068000) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 1022435873675477028) (lf 893003) (lf 893003)) (node (lf 3375457) (lf 8191237162221244547104) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286727) (lf 3514795) (lf 7969930276531855818784) (lf 286727)) (node (lf 95119098552483) (lf 8855419034664868462636) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047094345) (lf 17047175264) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 1022413883576811558) (lf 1941731) (lf 1941731))) (node (node (lf 1006739467) (lf 17047076999) (lf 8191345257408394657840) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1135026964542750810) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071978770662473870) (lf 119854821228628) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9445818464106941382832) (lf 140754334482524) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013723795) (lf 9060515924) (lf 1153043565162250332) (lf 12013723795)) (node (lf 31339638464533) (lf 981883681256456244) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 8053882976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050138345532) (lf 7231952417295469838350) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12684845197) (lf 95669055029292) (lf 12684845197) (lf 12684845197)) (node (lf 139100906021037) (lf 119858982060122) (lf 139100906021037) (lf 139100906021037)) (node (lf 139652943790294) (lf 1022420479438716948) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211559) (lf 1153022669743390742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3506545) (lf 6936768495413189017636) (lf 1335435)) (node (lf 100617059360931) (lf 1144052855360946220) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679563) (lf 963882476215369804) (lf 1679563) (lf 1679563)) (node (lf 7584194637) (lf 1022438073504071728) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017446539126980612) (lf 12483739781) (lf 8117504242315940200504) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 139654084280432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080978823225868432) (lf 1135033558256894036) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056419) (lf 1153011673955860492) (lf 2056419) (lf 2056419))) (node (node (lf 5838675991) (lf 1035945571099918422) (lf 5838675991) (lf 5838675991)) (node (lf 134702322458773) (lf 8855473082258443518004) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564376776) (lf 1144046262183395430) (lf 14564376776) (lf 14564376776)) (node (lf 9445881521099734106334) (lf 7969669061156398088212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990895282853200012) (lf 102266796605484) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 3825606689) (lf 126456051990630) (lf 3825606689) (lf 3825606689)) (node (lf 827491) (lf 1022424877619511318) (lf 827491) (lf 827491)) (node (lf 3440961) (lf 1153009475872096282) (lf 3440961) (lf 3440961)))) (node (node (node (lf 122887) (lf 3416479) (lf 1153042461892509732) (lf 122887)) (node (lf 7046766629) (lf 138550680338556) (lf 7046766629) (lf 7046766629)) (node (lf 100344237589254090412032012) (lf 8486484170782192386124) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194343) (lf 1022435875286089788) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 12483338340) (lf 8191291220809935880252) (lf 1140973581)) (node (lf 7583703085) (lf 918836590645182516) (lf 7583703085) (lf 7583703085)) (node (lf 51132995510293) (lf 1135024762163822678) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 8191020979543525720078) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 8926462048) (lf 3825410069) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 131953879072880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1022424876948422668) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 8117396136133673811988) (lf 3383707) (lf 3383707))) (node (node (lf 221199) (lf 102266124927020) (lf 221199) (lf 221199)) (node (lf 55531042054213) (lf 112162669264972) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 1022431474957811738) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457357) (lf 7969732118148251156512) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605869320014184452) (lf 94566926450732) (lf 8117414165925346115632) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 139651668361292) (lf 11745468587) (lf 11745468587)) (node (lf 14027415751) (lf 1144040762880344140) (lf 14027415751) (lf 14027415751)) (node (lf 13577312604388730732592) (lf 1022439174492110918) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026940557) (lf 1035940073541779532) (lf 1153049061109858372) (lf 14026940557)) (node (lf 1378130076700524562) (lf 8855355988668131672116) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 122610110881991) (lf 1135026961187078234) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164280) (lf 6051252710184853962766) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 139653412601861) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 12214599764) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725987057741) (lf 1022420479036063758) (lf 68725987057741) (lf 68725987057741)) (node (lf 3195157) (lf 6493974572352735019030) (lf 3195157) (lf 3195157))) (node (node (lf 3422855203) (lf 981879282807242796) (lf 3422855203) (lf 3422855203)) (node (lf 15503794375) (lf 1080981570796257366) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738601) (lf 1022439171941974048) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178841) (lf 8117396142730743578656) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 1153035864554209312) (lf 548875)) (node (lf 6641602578041397330052) (lf 94564711661612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 138550948364388) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 1022425978204897318) (lf 1958115) (lf 1958115))) (node (node (lf 11476770955) (lf 98961684070407) (lf 1153043562209460272) (lf 11476770955)) (node (lf 103915728511141) (lf 11677925472) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843418129) (lf 126450683084884) (lf 62127843418129) (lf 62127843418129)) (node (lf 974931) (lf 6051171644292049518604) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 9060679764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 981883682867068980) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 139653412601952) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224653533) (lf 8191201123528620867598) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12684894357) (lf 139649655078956) (lf 12684894357) (lf 12684894357)) (node (lf 16980091061) (lf 139652607950938) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018385) (lf 1022435872601735188) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 1153035863883120662) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3252619) (lf 8560081973902582349860) (lf 1597603)) (node (lf 6715398561535624495238) (lf 981883686490947636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663171) (lf 1035940071327039564) (lf 1663171) (lf 1663171)) (node (lf 7315693613) (lf 140754334122032) (lf 7315693613) (lf 7315693613))) (node (node (lf 13758472331) (lf 119858982330458) (lf 8191327247407931654200) (lf 13758472331)) (node (lf 131403519221927) (lf 102266796671028) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 138546787582036) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 8191147079233580695564) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 139652338728967) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 9298239976024551850036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 1144052859924349040) (lf 119311374549144) (lf 119311374549144)) (node (lf 1148555360443678942) (lf 6936696429023057936404) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2214813711) (lf 981884785868357676) (lf 2214813711) (lf 2214813711)) (node (lf 97322144410151951708749891) (lf 1135039059707527280) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892579) (lf 1022438071759241238) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 8117396139432208695322) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1171591) (lf 3539325) (lf 1153018272770555942) (lf 1171591)) (node (lf 11342766245) (lf 117660227846230) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301387) (lf 1144034165810479180) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718439) (lf 140752723607612) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 138550948454524) (lf 8191327249606954909756) (lf 2214731789)) (node (lf 132503030849705) (lf 102266661765172) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726246480931749908) (lf 139652338843734) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147495) (lf 6493929531958414721038) (lf 8121147495) (lf 8121147495))) (node (node (lf 5973155865) (lf 17046757472) (lf 5973155865) (lf 5973155865)) (node (lf 3825639449) (lf 112162400534604) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029609626) (lf 1022438071088152588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260681) (lf 1153024868632461332) (lf 3260681) (lf 3260681))) (node (node (lf 6375530511) (lf 1135009372222488620) (lf 6375530511) (lf 6375530511)) (node (lf 97926681115941660810297348) (lf 119859250413652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 1044959918455324698) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244369) (lf 6789194540624220913696) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646727) (lf 139649520558124) (lf 8117450194722365145136) (lf 1646727)) (node (lf 11745452195) (lf 11677761620) (lf 11745452195) (lf 11745452195)) (node (lf 14027382927) (lf 139651667918924) (lf 14027382927) (lf 14027382927)) (node (lf 132507057856721) (lf 1022438075651555408) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 139651667558405) (lf 1153049061244076102) (lf 1204243)) (node (lf 12148170899) (lf 963869282075836468) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 119854821310554) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496542763149099064) (lf 7674566188674247294990) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12550627467) (lf 139654083960944) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 12214796372) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353243) (lf 1022435872199081998) (lf 16980353243) (lf 16980353243)) (node (lf 3326229) (lf 7969714098252183502870) (lf 3326229) (lf 3326229))) (node (node (lf 12013838499) (lf 94566053740588) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 119859250462810) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957033582792) (lf 1022408385884373028) (lf 131957033582792) (lf 131957033582792)) (node (lf 3342681) (lf 7674692299359418548256) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1153040262600785952) (lf 1204357)) (node (lf 810742502202318980) (lf 139649520238636) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15638012101) (lf 1135033562417823846) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 1044959919260631078) (lf 1859755) (lf 1859755))) (node (node (lf 13624270987) (lf 1035926877187244039) (lf 8117414170323392626744) (lf 13624270987)) (node (lf 130304007577741) (lf 131953073193060) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473473078722576) (lf 17046437972) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023669) (lf 1153003977374351372) (lf 2023669) (lf 2023669))) (node (node (lf 10182836929063844724740) (lf 17046741076) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 1080962874132398132) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769429) (lf 139654889177184) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445872513900345131228) (lf 1153035863346249742) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832607393) (lf 810742496564248620) (lf 14832607393) (lf 14832607393)) (node (lf 499761) (lf 138550679928928) (lf 499761) (lf 499761)) (node (lf 53332555800609) (lf 140752723279892) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473717) (lf 1153042460952985622) (lf 3473717) (lf 3473717)))) (node (node (node (lf 172037) (lf 3449251) (lf 1153022670682914852) (lf 172037)) (node (lf 8486322024707295297670) (lf 98967724425268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504331) (lf 139651667624012) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 1022431476971077688) (lf 16980517101) (lf 16980517101))) (node (node (lf 112711552868493) (lf 138550680002684) (lf 8560280143281303289912) (lf 112711552868493)) (node (lf 1071953480082866342) (lf 981884786405228596) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134419) (lf 8486484176279750525014) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 7674674273965792755724) (lf 8389599349) (lf 8389599349))) (node (node (lf 963870386017198214) (lf 1135026961925505114) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107859607) (lf 1144052855897817140) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 1022399588180606988) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249059068) (lf 6493992585651732906004) (lf 17249059068) (lf 17249059068))) (node (node (lf 270359) (lf 100067101835308) (lf 270359) (lf 270359)) (node (lf 13624729795) (lf 139654889652348) (lf 13624729795) (lf 13624729795)) (node (lf 64328477483077) (lf 1022405086678351898) (lf 64328477483077) (lf 64328477483077)) (node (lf 3162439) (lf 8191327230915257237530) (lf 3162439) (lf 3162439)))) (node (node (node (lf 139271) (lf 95669055430700) (lf 1153040263003439142) (lf 139271)) (node (lf 11879653541) (lf 131953879007344) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 139651667722316) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 1022435875822960708) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436088337) (lf 112159246417996) (lf 1153042463503122492) (lf 5436088337)) (node (lf 797232803100295312) (lf 102266661961780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 1144046261109653590) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 7969669057857863204878) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877015) (lf 8926462052) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 112162400665676) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555817045) (lf 1022398488803180558) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195149) (lf 1153040261795479572) (lf 3195149) (lf 3195149))) (node (node (lf 6509830169) (lf 8043699245025388494892) (lf 6509830169) (lf 6509830169)) (node (lf 112163408068740) (lf 131953878499412) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076870067985174806694) (lf 1022413883174158368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 8117360113933724549152) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646725) (lf 117659422220374) (lf 8117504237917893689392) (lf 1646725)) (node (lf 12550758539) (lf 17047076948) (lf 12550758539) (lf 12550758539)) (node (lf 14966939791) (lf 1035945568885194836) (lf 14966939791) (lf 14966939791)) (node (lf 141303419314385) (lf 1022438076188426328) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1812127763) (lf 117656804573268) (lf 8191345275000580702288) (lf 1812127763)) (node (lf 12550824099) (lf 98964100251700) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 9298194960918998990938) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 1153009475066789902) (lf 2089211) (lf 2089211))) (node (node (lf 981886983751221386) (lf 17046757496) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8389107765) (lf 117659958771798) (lf 8389107765) (lf 8389107765)) (node (lf 53332690034775) (lf 140752723230734) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 1153009475603660822) (lf 3326231) (lf 3326231))) (node (node (lf 55528894275619) (lf 963864884700430380) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899528773) (lf 119859250659418) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110232232) (lf 1022424878559035428) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473755) (lf 1153024869437767712) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1153043561135718432) (lf 1204359)) (node (lf 1324114368224616454) (lf 139649520271404) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 8560262142083443769540) (lf 139654084378736) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023323630321834) (lf 1022424879364341808) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 98964099989511) (lf 8117450199120411656248) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1080990366083973222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948553) (lf 138546787418196) (lf 16174948553) (lf 16174948553)) (node (lf 2007219) (lf 8191075021639542636556) (lf 2007219) (lf 2007219))) (node (node (lf 12147925139) (lf 117656804655190) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025301) (lf 1035926877187637300) (lf 134702591025301) (lf 134702591025301)) (node (lf 103971162662587912732344344) (lf 139654083772516) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9335178535360133824700) (lf 8560289127390813863950) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14832607373) (lf 810742497637990444) (lf 14832607373) (lf 14832607373)) (node (lf 401441) (lf 12214796388) (lf 401441) (lf 401441)) (node (lf 12986944728738600517664) (lf 1022408384944848918) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277117) (lf 6789122479731647971354) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1220741) (lf 3187075) (lf 1153030367264423972) (lf 1220741)) (node (lf 3825541159) (lf 117659959410774) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 9298122895628379537484) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484269) (lf 140752723574840) (lf 16980484269) (lf 16980484269))) (node (node (lf 1215980696489771014) (lf 12483338324) (lf 1153029269363392572) (lf 1215980696489771014)) (node (lf 1071952929991475342) (lf 1080963978207559732) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 46734814781461) (lf 1144034166481567830) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 1153024868095590412) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 9060515936) (lf 2214797335) (lf 2214797335)) (node (lf 135801968320663) (lf 119859251167322) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350227) (lf 1022408384273760268) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227907) (lf 6936768486617095995412) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 102266124795948) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 112162669068364) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1022418280818081818) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 1153043560733065242) (lf 3293511) (lf 3293511)))) (node (node (node (lf 335889) (lf 918828890909671468) (lf 8191183127821809025072) (lf 335889)) (node (lf 15637815465) (lf 112161863663692) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 139651667755084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 140752723673156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 112159246516300) (lf 8560262135479863541828) (lf 11879456911)) (node (lf 1080961228892078224) (lf 7896125296833490157620) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215151126) (lf 119853479100506) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 5903651735997144842254) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458905) (lf 17046470663) (lf 12416458905) (lf 12416458905)) (node (lf 101717040857256) (lf 1135019268498227276) (lf 101717040857256) (lf 101717040857256)) (node (lf 68725718605909) (lf 1022407284896333838) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326221) (lf 7674539171474529533974) (lf 3326221) (lf 3326221))) (node (node (lf 6509830169) (lf 918828890037256236) (lf 6509830169) (lf 6509830169)) (node (lf 12027736542807803314182) (lf 981902378993926230) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642343) (lf 1022425977802244128) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539285) (lf 6936804522011184791584) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1384601) (lf 138550143131772) (lf 8117540266714912718896) (lf 1384601)) (node (lf 33538393350157) (lf 139652339449942) (lf 33538393350157) (lf 33538393350157)) (node (lf 999913480043151502) (lf 139652338729044) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9445818464107210014928) (lf 140751984877656) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403094675) (lf 6443139079) (lf 8560280160873489334360) (lf 10403094675)) (node (lf 33538661834773) (lf 963869282746941492) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 139652607443034) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366109) (lf 7969786151448175050766) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832378011) (lf 139654889267324) (lf 14832378011) (lf 14832378011)) (node (lf 103916399665325) (lf 117659958968406) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967070935) (lf 1022407285298987028) (lf 14967070935) (lf 14967070935)) (node (lf 3227941) (lf 1153018271696814102) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 1144031964639707180) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 126456320278624) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 1022438072698765348) (lf 909387) (lf 909387)) (node (lf 3408225) (lf 8560172043696106668064) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p36349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1daa8b8c06722e21fb2907d20f0e9948463f5920f905e1f3a906c2d501091dfe417877ea41725744b08084a4130384042520782c60212902c2cd2407193415d5201a2361b042fe8700a3ff0d2c1a1810502aa04ca8bdc43122f547f637c865508621cbc351854aa2470e1489151fb85f20bdc8cc51f98dee195c39451f78dee1b543278728a3eb168489bd1370fe147ce07481e2a3e318343048605239b473439447e3906e1f8a40ac825102947be287910285b70b6c59a51bb8ffe167a8d6c4af0aee14da16dc2db15ad465607684a722fb020c16f42db8c1a182c8dd919516662c3c16d855b16310b6e306860905b6059c1b882f115810b6e3069195161e0b6c2c28b03095e182c8dd8b330de245f431085390fe221448d651bb9632465458786f322fa1bec1c491bb0c7a18dc5748b2d0846122c2ac836d02ce14ec3a3c7f103ba1d1c8f6c7fd0b4146ee1c48b3505b61bec8dd872523d946ee1c486fb0e3a15542b891bb15d10da637d87190d3e0da28f6c61f0d5e0da28f5c8470ffd46b642191ac8a8f1bec32b8546a32b0b6c2c18b348a8f187c2a38437086a0dc417b9194a3d318543568550a3cf10c430f51e58cb2187a8f1c5f123c309741b351df89f60d2a8eec49d0901476e213845aa3b3105c042519d8df6444c1b7911705ee0be48ce51d78c6e1cea8ead17100cd444e37d861d04ea09dc88951d3895e137a8e8c6fb0e5917362e685f4a39f18e433f51cd8d4a0da28e5c6490e4d472631d84312351466e37d86b105ee0be48cd85528e831d0442251c784e2187a8e2c6fb04e2195c39786a506e1470637d82710cae0da4352872ea31719048c551ab84d60e148c5c0b90545201642887f085b7201437d838905b62c3c2b781730a9a153c34e860b0e3d0b6e40291ab163245f437982db15d2108c8dd918b2356201458c917d0fe21d1c3fe91c1165a122c8e1c1dd0b4147063988b34a37f0fc488751bb88461bcc8be8b230b4e18b457b918907921b143f887470f86202422285bb0912122c2ec8b2d0c6e192c33f42db8df620142b883890c7a1c7c34f82db236b1bec1b451ab900a2c641c491b502e646aa8dac555100a2c6437d91b506de1a7c358871f0a9a18f4587855915d146d62aa861d0a9e46ae57b8557161d44be37d912e900b2c6437d8b33100a46ac8da4805900a2c648be91bb220e07740bf901ea3772014599917d0df646ec883901f032e43641bc9123134546f6324872ca377077458c48058df620128dcd1a70c3d46de325915aa36b15542ad91b50a9e2c3a402c7370e7a19248868ac08e871d0c40251ab8ab646aa8dac55b0ace2c3c2158ae8a367041409c51b18a1e137a295c57108c1149e29380810a5546be12f82d685b709c451b42d985b601ec16c517da2fa46bc2188b0ea35f46bc2be8b02a2fb46bc581917d0afa2c3a8bec5750df646c48be8b350aea1bec351872ea36305cc2a951af966a1b5c2ba86fb0caa1cba8d6d1a30e0146ae0b98b0e903b1fc43a3881d0cc5142636f834a8a0714243518502a353192c30f51a7886610bc01845c78b52171a8d2c5af0ca20fc436d85d6a31b109c8c651a38d822bda8d0c7310e5120662d785b30461180e3a388190c05467e31d8fff053e0b3411847f98e861fe23f9c8470fe5467621b919b886a00c28ccc42d085200c28cbc09b07760434018519585f200c28c9c2c70cc117162ed85c4a32316c42d98030a31f212c3e3c8250f8d4636320915aa3172bdc8c4c4ad0aba14da8c3c2c70cc5461613882baa307039416e518181720a928bfc157026145f632a8b34a2f712cc2a551798fe221443e151778fe22144421517581fa048a8b9c053045e194c8a1517190361d3a8b7c2f50d6604241a245c980a617241578230a2db010412781eb04250cce01d8149098a0472194c3290d3e0cca080c10302021aca8b5c2eb06d145a609886df0265459e1748344a21f1b7488751658d4a1ac428044e989c213a43595163807e056c04251618b9a10448a9515f83d60842801c05304ce09a41184fff84a2093c14f4ff99ff2400c1fb8ffe9ff30ff42018ff8a2bb11d48ae83f308da0ec422d515d8816103422d515b8df609ac30f4001801e000426283caa2a7014c8a9515980a6094c0424f2f8302061c79751578a8e187a8aac42b0c3d454e119802f07e513e627c84f30d65454602a84110109453e14a82dea29b16bc37b86d50d65452e0bc817d066145260c681930661451e20d86770bed1df6420877ca283014c8a05143849e450a8a2c15f03c5450e02981eb046545061198019010944fe00780030002019c1ee87490f6f20fc3db513d84d60a940c4836ea277106c04251398cb2121a89bc8510ff944468888552a24b169c363862f224944d61758330a2671fc425683c90e8e1f5426451318a1e1672897c36b06da1a7c306871ea25b1b7c35947a98df210ac2a843618df20d823a2c7450f5144ae37c84b30afe10c42a551298df212cc2bf84310aa5449e361863306f61c0a892c1ff0b7d448e135836c86c310c4259855286bf0d8403f835ea2431adc3188702a23f144c368911d8d7a0d44374511b8de612b42af8536a23318cc1bc8706a22f1544358836ea22b158c26451138aa2444625c84bb0061443e2d78653045a175a886c6d90e5d17c603c807f05bd17be2f780830be1) (ReplayFast.packedGroup 6 0x2e4c5d685130a4e4a2294bc56d08b520de3f98741106d44561e4850f09561b1488a529582521dc439f5293a4022ec2948c17d20254a3e2ac842310354a362ac9218a517160c5d85289975a2e945ce85ef0bba4412943c1dd20354a1689b859ea50715b488052818b7649fe264927d8fba204293dc56724f318c438052778d6e49d63188561245a49ce8bb8700a4e3145c2ab859ca4df15c431e871ca2631594898526d8c7a49ae2b88716a45b12bc2b09219884614da900c6d70b0a1caa8ffcef7036e3b728e6c8050ffa46b60ee859ea343095c10b519f89921f043fa5189820a04c28c0c6bb0a2e1b928aec4230a75453e2818501096e04c289ec3c90b75446628986e4a22f097c2fb447f8c2211fa82bd0570b8643aa888d0bb0dc6440a797c3b107e53b9e28886e4900f108c4034851806a3b9a423c6f12459151e138854690831bec89e4095809e025241fd24d23fd20de3789200906b014c8cf482f8df24442416c6f7239920a602a915c904b1bec88b482384ba486240dc6f32359205e3789118901b19048c0480b8dee4682403c6f32311000620080008ff705ec79747ef81ca453a2ddc5a70b75045e01b8116840b00e41024201807208021e6c03b07990f2e01d83ca879f00ec1e740a7806a029a054c0350151028e01a80a2814b00d405240ab806a02aa094c0490251046e01b811a817f011c05f421d8096087210dc04b0435047601b811c87a300ec1e8421f8096087a08cc03702310f7e02683de87c301341f043dd809a0f721f1c04d07c51f5e42387d68fc3211c405475190a21d421d7c851075d07a642881e88fa321443f047b390361eca3c0c81b0f011d6e40d875a8f7b206c3e847bb90361ef2009c82f00251ec641787b08ed320bc3b447ab905e1eea3ccc7ab0f311e3e3d5878e8fcb201c3f247dd900e1f723e4c8070f911f6641288228fa720dc41a4795906e1e523e0c8370fb11ed641b880c8f471e8c3da47af8f461fba3d6c7a30fa51e863d187c08f271fec40b47918ff61e823c4c7fb0f211e163fd87888f071fec3c1477990821eba173c83f05cd1d4e41f87848d2b20b434a475190521a521d7c7ad075d0b9e3c982e683d31de40f440678ea6019a3a5c75100cd1d263a580668e7f1d2403340138e7e004a934c3c90c5a1b14225809f054a07d42df45c58c8a16a42e247018de21c02384c6f10e111c1e3788706a2431bc4890453b8de614ea29bc6f30a6d14e637985388a7b1bcc29e45bd8b4e16f22dfc5a70b7d45fe028917ea46b1bdc91a4feb8b5e3faa929c49d24a5492e31c924aa35719048d551238df6448a8bdc6f922f548161339204a37b1bdc8de51cb8dee472a8fec58323f9474632b91d0a2d301448b445c984a217228b9c24f22e545d601f9174a36701448d9516b8df645aa8afc24f22bd458612a9160a28f09848a3422f80a608ba118c053046108ce0298232846f014c11b43f380aa0fca395c6f70e551ca637b87288e5b1bdc39647278dee1c9a397c6f70e5d443637b910c846b014c11a4211808208422a7c6f90a9d153637c854c86e31bec1b845538df2154a2a5c6f90a95154637c85508e371bd438d41f38b6607ca1dec5b10779175e2d785d682670144099413580a204d209cc051027104de02881368187013c06140bb807a02ea091c03f024504c602881308bab16bc2ea45d38b5e174a2e8c5af0ba1083e020820e842f010410b42138082084a10ac04104290f4e02183d287af010c1eb43d580860f521ecc04307b10dae37d836a86db1bec1b6436f8df60dba893c6f1224d1c7e37a871e8e3b1bd438e47198dea1c6238bc6f50e2d493e020924ea47b18ec91e51e98df247a240cc05310313a9e13f827b1d4d025e06a80d91fc502560618095012e187a933c067022e1d9c3a5526587e616c41dc86b2a4c71acc087925aa4c3185c13b82750d66497e25a84b7006149767fb90cb0b36434a92dc6170c2a02748c852599fee426c1d3906ca4af06ac0d2808d0175495602780530571439e31781ff0505203e40790e6a4a7192c928c4270905493e03680210425493602880530695492e325849d0d0947ae32584a10d0921168f58844a4931afc31587038de21c0a923c5611bfd1e36412878ca48b40f47a783072135490e0ee8dea8e0b1bc4382524183ba3fda91fc4e30d65203e82a85c321b91e5e185880f104a1e5a91ec03d00820b3413382a0a477184c34252398476385a910d22100cd3b9e033922101553a66038807505ad3a3e74c803d00823a3c0678ee69d3300f40208e98a46f127433f52358c921ca2919c1dd20013a6606480c71d313fae32385d29fc301040218fc31fd616e47f047f18fe221443fe859ca2f345e42225231870a0a92917c825101d1d36417874d00cd483e9078066a427019c9098200a45b1afc31585a7065e0cb40fa83730b7a1c0c915c80d106e2122914c15501091dc641f8770a433057c90c5227898a1d3e3a78066a44b1fa43b3c8410ecd488e03380a324431d5c3a5521d8ab6487290fc5610ab6237a621cc810ad2310a90ec5610abe30aa90dd21b243a31542ae8c94a43b155c2ac8c34a437339c6268563191120ae41b882b0d291fae41787ea8ec320fc3b0475790821d5a90cc0e90109485e0758084a42b0ddc568420380ce080c909c77d0e951d3e3a781191036)) (q (ReplayFast.packedGroup 6 0x143c64e53dd8d8a1b1c35c8af6a7b712bc2558c88a7b327141bc8c04a7af1b44289857709b94f561bc89c0a7a7433c86185931fe14f463a88830a79f48ac2dd53cd82b60c5c1b353cb880a39ca9e4c15b06614f1e7318e130b8639ea3c9c4c3023117a63a587930bd14f1668a85dd1a114f0e03d807906cd4f0625784ab19154efe0aa8364a77b27341bc8c20a7773f5c83f859b20ed4ee69dc8b350d9232c29dcc6bb0d7a2bea9dbc10f00614ed604580c2a76702041b24f2f88163cba9d8c1e504014ebe1488210a73736541848e02a6f30de41bb8992a597010c01e845e983b4e6c68893790ade4e6c60e85551a5e32b40ee92cb0e86167c287857f19ad4eb637d82f122594eae135836ca7530bc49c153a78956132a9d2c153026d4e8e328822b0bad4e8608b87670ee54e7e328861ea73b1b2c1c182eb0e3218341b7539b8b064de29ccc2f106894e5e3a1859ea6f330749cb8b7ca363143c9bc91b0a72f4dec542539584e24d329c9c24723a94e469b6871325214b2e4268cfb0ada344465692cb18d54e3e13891f90d4a0dc29c6c6b70e094dc632a9372a5271b04949536d85e24dd49b9529185e20daa60ecc1d252215c49b8936d17ad4e2e287859ea6e320143fe92910aaa4dc29c4c62d269d4e1e3ad876aa70b01e416e538384e20dc29c0c3b909794d96211844aa5234a4460e857126c94dfe8ea9380a6832c5c68281ff14214a4660e86f50aaa2df417886d907124d049bd836b0e16059c0c29291100a1ff49c1937f15194e0e17891b50c2e1acc926926109ea01d40208073068a0cc41b353818fda14829bfc1dd0b3e31e69c0937f18f14e06289850f19554dfe28b8cd4a6fb49848da537b85e24d129b1c6310e0d4a2e0828132983b4a2c9b18c1ca6f3167c3e887fca5174d8c60f9363180207745eb92ab25154d8e9b18b7d05e24de49bd816706e209c4553537b8aaa14e42568caca6f32df4178937902ce0dc4309873d26e54de69b192918aaa4a429b1c73d26c54d161389345253d4dde135838523694dd63098370a6c720143fe855526ea344465681dd26c6167a9bac65516fa4dce36c8728a6e330045eb81dd0b3e145c60d536f8c7e1c629b6c80717894dae3659134a6d3194436d83f10ba14d9e0ff86c70b794d966888cad18d6347c25686c522224d8e28b8d2ca6c31b0438251f18d961c6285ad0b523e21c629afc6d923f14d761798230a6b7099c151535984ce0aea9abc2670c3d4d560ff830aa5234a4429c534185e21b649a08728a6a712b429c53518cae1cba9a7c3c90b7d4d361c0916aa6970e04999534985d649848b55347870a09ac320915b0d5e0dba9a2c18b06e14d0e930836ea5e7194497953418c260dc40c591b4a67f022c018533d8c661c0299dc51109914ce63189298a66f054409853358db6174a999c2eb06d546ce09c91b3020e0daa998c75110854cbe041807f0a6146c625591b0a65b1adc93d52918b0a4a42981c61d05454a4625784ad18f14a2e2c28be6a513055c09b423584a608d285ac6970d3e1ca430991b4905b195c138882c96fb4a2485a928b172615e45c4856f16f942d65c9928b251242d45ad81dd16da4a445c48563175a145c2b790fd20324bee0b0853100fa078a948c56303ba4bec5d650b5a51218f45c98b6d25162eb428b81dd216a2e24215856b0a9e152c34e84b30e3e149c94850b58aae15c485a86cb26054cae8bb853aa653057c1b250b5975a2afc1af835121694c9e3a1883aa64b01e4253532385d60cb2957c385255d45ee0a9813096fb15ec8bd8b7ca58b12ac96253218ece1d22944c73d25114c7e360927b22ee201a98ec5fd0e014be60b9919ca5174a2c97c531b88564bba98cc173261d4c5e31f83910e3d4bf60b992fca62b0d34374531389561322988c26b23694c3e215856d0aa14c3617586b2a6171b042878705261321142cf520fa41e1252983c35106194be697c8bb0a60b18ac35f8700a60718f45a38389260315c438f52f997262e2497c855716d94bfe942928ea5fb0e2489752fb8a2e4a1440352f9972607745c48b6d175a2e4c2ba84ad0a2e16142cf8b7d10021ffc36887e30fe6137c0e18538a5ef09ac8b552f584160a7a979c3f108f94bc61da83d2a5df190405c8460a5db18cc1bc8702a5d71b2441552e983ba4b9e289859ea5134a248fb8bb0a5cb48bc2dd52e3879218b436284ab09921f6c3ea922f0fa216ec26e92e18bb20f6c2e852df8ca6174296ec7dd10994b6e1af835121654b6642692d78e8646b296ac62d0a1e1b142558563257f0f2426484450f8e1f6a950c6b70da24a84288911b07b61fd495f85d0a5a71ae4257851122214b4632786d50bae174412a85f8a59f095411752cd820a45a2965c6c124f54b261e592c78f46019a962c51109b94b0e04a8480a583107487552bf8fa6176437252bda02e401426c8f76a2230f2488852bb8126030a95cc74110654ade08292b582aa04c2959c1630a614ac635c85dd0dcd4abe135836ea55b09842fb52ab8ab6143c8ddc83723754aa63e987f4a54f0e041b752a584ba0d72951c74b0f0a086a950c4af0a22446c26e87e30fe94a7e13891b4a53b4a6429d529b8caa1cb28cfc5dd227b18b489e51118aba467c403510ba222442a94cd1770e114a4e3198708a5134a4c94451cda51e15648e6528996fa) (q (ReplayFast.packedGroup 6 0x39b2a5cc5b3296f096c10952818c5a0f2494054259cbe131473e53ff9bba13146f153bf8aee12bc29c51718b620f528b0c5af0b62139c1f951539cfa39d42cd8dea9e5f114c733c41307a536c616982610d0135e62ca8de086c300fc1b049599c0636541838e3c927b38f41d38e2a924337cc2dc8e329223379471d83a71c4d24360739424920b0964109430b8d8e16e418547bb9bb2374c1838d7c8b9b37ac71f83a71c590d8e7338e7909b236c21b0c0ff011a464219fc73123950cf60b8816d00610c9e20885cc80b3012402c8edc826b45c428f405b8f761fb202cc04b1dfa013478a833d00b20cdc786805b09fe3c6c193841108163c8c09a8f12864f012c77e804d1e2a173c78985cd1e4604d63718905121a3bec26283271d91016e0268f1500b613fc78d405ba2ea3b240258efd00b20cdc786804d1e2a04d42628f130816016a09ac04b1dfa223c183916d1df5016e02685cf1e2901660268f15067e01642e78f1280b32484764804d1e2a04d42778f1b09f60cf40258efd098a0164447916d1df60c1c1b18f0c80b3131479084d30012001402c805b05f61b2c08d89110ed61dbc3d987af0796147c21c85670b223c7477b857302fe0d82490c33f009a3c5409a84ef1e360cf40258efd22ea0c9c18f8efb1e1a173c78989051e46173612a85cc920b1b8c2dc89588b9f0ec41ea433f809a3c5409a84ef1e3613ec790804b1dfa0fa4208840d0816450c7918f171e263bec2c785b9127904d60258efd009a3c548b08f23067e3c6c2e780810106102c09a8f1301fa3b24262890d0dc60d9478645cf867e3c6c0268f1500963bf48b08f2302720cf401680fd1d92173c1ea8f13098a243448286e30b723c3418e8efa8b9f012c77e83631e1a1b8c48684c507aa3c4a19fc04d1e2a055c19f433d809a3c5419e84ff82ae13bc19fc40f0a590cf627f8ef702a6012c77e804d1e2a35e46bb833d067e173ca1f8130867f012c77e804d1e2a35e46bb917b005a00ac083823309ee020c1f9433d89fe3bdc0a9804b1dfa013478a8d791aee0cfc19e833722de13dc09944ff80963bf40268f151af235dc79784f7124213fc19b839d1e1913fe0268f151aee3cbc6bc804b1dfa173ca1f813909ef13dc27f86b29e5f012c77e8f2f067a0e749df8f0c9e5f09441298f03074e3c32490cf1b00963bf40268f151af235dc7978f1322a6450c8b08efb1e4616e448289210a2225628a9d153067e0cdc8b78132a2a7020403f83f322a60ee419f93fea96b094c11954b3a2d24ffc098517582a245d2a58c1eb041d4f5e25793d6a95f0bdc13a91b4a59f175c96785d0a8a71904152503b8d72514a75ecebd207609f483454ad81ca03b422f54ab8c7212940718460a953037495d54a78cea19b430f519b8d62466aa52c61d04ea09dc41754a3879251b2a50c26102be0d9aa4fc42b0a9552762ad85172375526e31b9339870647c2344d22d0ac24ce2343c6890c0a1a1aa4cd1e90c3d525e0a98132a92b1ac429f854522260dc2a49c70129234ae4372548f8b021cbaa46d4730cbd522e7e9839b1fc552260aa8136a90f4ae4374519b8aa610dc8cd548587e21b6c280519d8a8a4672a41c5e30dc952063988718a8ab18bc1a881ff28a951fe2ed8645232551f612b82d6a8f751443725479877e4a02a3bc2ef02020cc2a3ac579235951ce3e98820a8e30bc48da51938c52464aa37d22f0fed51b62dd844528d71f24408546984b6085aa33c41707b151963fc884d0e0d518e37b86d928c30ba4359545f8f92209aa2ec6dd0d65516e0f5822ea8b31a9419547e18fc2207aa2bc5e328ab16f4a2886e6a8a7178c2dd54518fc220ca972d2e51071513e0b0944d81d6078aa25c2ef023e0cb2a24c2a70546082c1368030a6931bec9a454478aca1b0438049f1a88e51244f3855b13e151262ab85651415511e4f48a010abe2852a22c4a701c2121aa21c3070401510609a943f8212041c359543d884e1964a0d44658ca60ada22ec4650c161172a1dc2f704ea0dbaa0bc3f7075a0464a0b83caa873170c10e436382aa094c19b83628f17170c10e83e30f421e2aa1bc753043550d601a80d30e7d50ce306861d08c1000600080a4a86310742fa47778f421dda242c111060e13141978af488ff11fc24247898c9e1cba164c74b0f120b22a17c59b220550b61e587a30ebd50ae04193b2a853077480b542781da129a82bd0572209509622a84a6a70b01fc9c254238caa187aa10c16103c5507e1208850a63715b498d52518caa4942a0ed41d0a2e144c4f2541d93de143c4fe541b8c824d5aa0cc08103c5505e3d1876ea82b176c668541383360a92a08c3fd0e99503e04182dca81b1b74329822d0ba5502e305861d053d115e31f84518d961c7a1a4c45108ae187a1a0c3490d4a0d02a04c14901e213640945407884e11829f1c0db27c5042e08586b2a80b03c408c41ef83de084aa01c1170016028aa00c33b066a1aca9ffc33d0d654ff63c1875ca7f74e1c08c53f981e604629fbc76702314fd63c1876ca7e7079410e47638eae1d8a9f8c087017d4fbe35786a1068d4fb612b8212a73f469c9cf53eb86624fa612c8210a7cf1b042b28704a7cb03a48a251d9808647624e7c375139d4f8e04580ba99c33384647855b190933862b2855f19c14f8625985048fcb1f9441d53df9a0e) (ReplayFast.packedGroup 6 0x38741d38e30a9fb352c2cd8d4ca9f30e8c1d28e1aa9af024c8c8539ba7363932a67cdc90b36371a3c8c6170f21507e028805327dd347671b8b2d8b3638e244fd4fd1be638c41848d84912b03246b64791854a5404151475d8cba3782221cd7d0292378a199c7650f6e0f7a101c63f0d360e4438c871f0d421ab430b85af0b6209e42b883d704061d7444a8ddd066606140cd8db7054a0a8c69d94e32a0202243c88de90636028c6f08dd9018e19f4a138d5d083210342388de31bbe379c28086e309aa2cb2199c203072222546ed875d0c7e1a6c38f856f0ae21c646be844306660bec18483051ba624146ec44438b620f5c6ee85550c2e16bc13c816703120a8c69d82c129c637a43c88de10cfa509c44f844308324ffc64d8d038bbe32623c8c43d01a602aa199c8950722068405682030c7e1a6c38f85710b620f5c30b95070dfa1ab435783330f22043c8c8890f80de01ac29847918a4e183c30a815709fe13ac298876d883211f2199cd7d1bba376c13c8de306661db43c8837c920f16bc48789070bba242244ac63f0d360e4438f86170d5e06540c882a505465404074914506591d76101863f0d360e4438f861704f21bf43ae8791112a347415282a32a02340c17d837d1bb534760c481951b6d22563ac8769040618fc34d83910e3e1bf468e8195015a066c6ed8d7d01e622546ec9227860a051c08b489582ce185ca839227120a225414f52279bb61d743c8827905f60df268ecd1d040618fc1c88617054634ec681d3e51a0534760b3863f0722185c04f82a505465404681831b27ca0682681c63f0c2e0e4415182a52a021a6c35782030e3e0cb40c88c699bb20e546ed42038c7e1a6c1c8871f0ae216c41eb856f0c2e541c2aa87190b5e16cc13c922729c6080c15282572a0231a40c2831b023e0e647268dc11c823514718803b0806033ca82814b049a1d643a6804b008a382c92d82ad0461077e3ac81df0e9931a60ea86af0d3606841968167073216bca7185b107ae16cc13c8e4d1b0e39046a28403028a033c634867d059a3914118843d283e382a634c5b107ae390416085af113e110c6348c591a06326421e85171c8a391c20c942698d316c41eb8e41113e177ca678c5b1936145c21e8e471c8a20760b184bf883214c2221c89f0b5e535c68c8cef18ba347425f8645084614f421e84431039227e2d7889f29ae0f2463494eb8bb6318a44fc5e30bba31841e48ca2840716bc31f869b07221c6491394e30e3e15c42d883d70c2e541c3578189015a066c14883310406227c44a94eb29fa0e8c7268e4129ea16e46fa54f58b5e53a2a75c5af1c6238f46f98921061253a658f8b230bbe2c8244fcd870d361abc19888950746361244ac6ad0d5e09741b3806b02aa043c8c842038d361abc1c89227052218fc38f819b066206242d7871929c615c430b85b304f20b4c33e8835040604ec0a5814506ce3612101c5b107ae225c91c94eb112a35fc6ca8d891b02080c6c648958b620f5c44b923929d21a6c35783312a1e54340258895061237ba44bd4f51cba0ffc73948958b5e012c44f8895112e177470b5239a9f248e4701550f8b620f5c06b8e731bf6395418485b903c22c52a86d4eb0e9647543c1876b2a1a0c2408b80110401543634d86af066236e49fc83a31be60d9c0b18df7098a37f2a85c309276153a6a758e4d1bea361c7208e0b1c8a53e4a7a8145040716e402581e501ae080aa71c6790bdd489e31f869b07221c7c2b885b107ae185ca83860f0b5e0a8c14f8189016602b40cd950b244e52e412d82fb0bea01bc1fa841d232203bc15b80c329c654241cc8e1d1b0e382c06a823d29d154260a681451b1d489e91383992a11542e30b95070d5a1abc2d785b30d36014c7ff823322da46441968337021d5426a7585af0b66393470e8e311b82361c720824b01aa0964482814501e6100c17d81170ed6475402580491c1636949dac3370465489ea7586af0b661a6c1a6814b065a084c927916d010601fc11c91910a6203bc1d18e4d1c3a361c7208e0b1c8e0354201804b244d036e06d93b4aa0f010401e82a4aa0b033ca81c089014554062d993eca82b05742984cd581b2032c6b64b2d8b5e3354a0a8ccc96532cb459454ff86122bd2a7ed4fd1b0e0c0c6bf54fd860a0c1c6fa54fb9c8a166c72353c986be4f241b254f9848e09046f754f7807600e46fb54f5880e100c72a521383ca484aa79c0cf01ae352aa0fc04b283d53c63a687490eb2500e3b39402a9df11641eb54ed98ee31eaa75c03700763622a74c03724cd539e18d8904a9cb39cc2cd8e7aa9c7012c0238d60a2c319741644e079c0e38ac11e8e169c0f092c1208e069cf3103c8b04e719ce2378c6f3858f1bc139c673c8e6d0b2239c273cc59b0b2639e2a70cd8f0b363632a6fc163081e14c2a6ec67b2559536e6c584d91af55366040808306cd535e2d78cab29ab32742ed8ca4985f30cc61785dd18592cb62ed8b2ca9a72c842ee8b26a9a316bc13085f501020d9a482c5b31209342ea678d030bc6342aa67c5dd0bbe3412a66ce371c6610f46a154cb8b723772a64c04d009236a2a63c155298931de2d78c770bba31d2a62c6a10d5a141c2368504a987131c57a54c19d1a52fe73e86e31c7d52f61a88ae49af352ec6f28d791bc552eea5d859b0b3239daa5dce6f0b2e)))) (q (q (ReplayFast.packedGroup 6 0x59041cd839d1fa9427e2ef8d1a9e8f42b47a384c5213d590682d839f1fc958fe1a88ac4ac7b12b429e563b81da0b7ab1cc3bb097945968b2917f0a1558dea388613221958d628890ac95870d445615473a8e61b92b19c2bf2c63037c16f562fa94a466c1b8562d84c258ae20885f8ac5318ec34254598d2e516297ac26925e9589e0aa8132ac4b09c48b556238c561afc2de56218856153a2a6d61d067a15342a784bb086e00c2b0fc22b03e5587625c84350a95586e21580b92c331904231561584d60bac406820b2c29585e0208075007e01cc1b28328ac2b09ac8d5880d0c82095c16e804100d257d4adc532b884615849959304ac274f2419555f180620154af85611805e0ee4af8560f841607cab06c2eb255d582e31d826b053d5826a1d92af0421581e31b880b0d2e1c62b02c2610bf1580e9b9861328e158063268267059a18ec15b916d053d57fe1359470a8a7099c31d861ea36f18ec21891b6a7db1904a2993ed05454a76211856125390da631f826b06d14e7e3c7884e9a07178c681537d8b5e4e7a9a1c6fb2685186637d937c8137186404d452182921482aa0c3f72a8102a611d80a88623056c18851bb8aae46eaa2ac6c728a94c2e2b2930aa4c31bec930526580aa4992989c6c12625517640c945cabef0984a18519d8a7e46729dec6fd27794aae2bb92aaa2231b1488855f18c9e57daae8c6372be156b620495d0a42f014490b5535872256b2a95c1472a5554a60689528aa2f100ca9a550b8476542aa21c15b2a2d36c631d8db0a873051408c52b1848250e260ec245288520de2ba8c1c8b5b157c41b45ab8d9e4ac21d7c5ab075d07a62d681e8abd30394af455fd84b65782addc38f2b7556ae1c195aaaa9f0544aa7521d8dae48729d8c23b276140ee311903a8f23181c3c853a38dba4e8a9f8c0c727e14ebe12b93ae9017192440547ef84ba1fbaafdc6d92469516e127945a80b3011c02c45cf8816173aafcc41522e11e2636a8788a2e707ac8b9515f8082457aafbc6d5259d026e085809b02ed3c260da81b91e11570e17795c2abeb46648fd816b06dd57beaf78c910c463232af7d5ef17a209ac37d8c8d0c5a18ac6158c9504065702912c149244957ce166935aabe30e44398871ca3e30e4438e438d871a47c2af7c9e90c5e3232af6c6dd0bad57ae20e8530a3bf443c11691dea40f097490355e984ae0a4416f55e784ae083aaf2c41b0cf6578e12f85f8abc3105c2fa405b89aa163caf0805b0a3d578626a83dcabbf020c03e8291275e009c05d55dd8092050c3a655db810601f416b864d05bd576632582dcabaf1964240479381e605243c955d5829e1d32ae9c63b0d0557460a786e30a49002601d87b10e9a00241e555cf81be4aeaae6c7572b15572e96885eeab93008c1ea55c78c0a184c14f513b84be44eaae2c09b0132187aae1c2ed0061570632584270c72187a0bac175006156fe31884230ac2111290bc153242d4c3637d930cab7b0ddc1a8924925724ac2addc57108a156e6957915b2b6f05bc0b59190ab6b18e421392532b670ac4ad8c0df01294c4e2b49312857b145c2b286e90d1e132215ac2bd0c260ad2ad7ca931732443c68755ada6ee18fc34f871eab5745ac365860d0e3d56a6425922f0b7d569e178929eab4b12cc2c0854aab4718e412f867b23b2116aad0c26d0139567e32385d0ab3b07fc8135551875a5542a02c13d2809566e8b4951b0d65566627d8132ab2f47543f68522aafb034cabe55958eae557aac9c5b918e9564637183071605042e086810aab1f10fcac5c0872b15563603f807b03c5562e06380a4ab130a3430f5587875a556aac2c1e50435560e01d83ff23a9560620c8084aaff103c042557d811202943af87ad092555ee21c8492aaf31e8403355778e7e1edc1f155758872029210fc5c3043d55ce207816109ce14a2ab8c759014a10e41e9556f8112034c9109560aadb19bc2fc42a782c214c214ec29d0c1a0a9a3bbc1290eee0f82a2ec02b045e08c417a945c8a4314849fb87e8aad70eb41ee556988220fcaab3c163083a14b2ab2c23906cd0ec61d8840b07a5558e20a8528aac3034c21e80a4aabf0224052555d8dae1614a97555b87f20f72aacc2610109555e0b0955581ba078aaa9d43f0265554626d83dcaa9f03f4099554d84c20d9aa08c04d2821552e00b801f01090c7600a801d01090c3e18e830f0d65500e3ab9402aa931104052554780f201f42985545a87e549aaa1c3b307a5550602683ad25910c7e13085f48623048c188831f0d6554fe32885d2812305149fc408f811e024430f553d89d654caa9dc41902ae13ac2945539882e0f52a58c24f29611d3e01b874eaa6f00dc0a484050e9d54d61d685c307bd54ce0ab928a88e711ac239861eaa631064253552f8caa1cbaa96c6b70e0548762c2935088af0e3422b521b876a0f5a621d21d2436310c2b285671851487690e921a85630aac158861ea7fb03cc2639416815302a49fe93b0aa5703cc1838116aa5309f4053552782ae13ac099552583ca548e02592a2843b1e1410e552180fa01ec1ea951f805e084aa8ec0f30292130c912c119244a147aa8dc4f5021204caa8cc10522fd081611d81e50409545e18f8366a27703b489d55159b02170c6c5551389b236caa88c39f07323872a87cfff2a1b0d1411954f9a9f2) (ReplayFast.packedGroup 6 0x1a3c41c86e48da71aec36988b128462d6c5df8bc5177a26f428b8b3928ea200c40087d90fa649f437291931dce1b3c3218bbb1786292c1f8822d2bd949f62f18bc096b71b4c458942316b6145c93e96df17e949f65ad85170da622c4a118627091649f44e182c7167e4d0441387432db14d0633186670c8a17645f9940d14a149f65ad85170da622c4a1196de96b71b4cb6a88b18e7a0e2445895a72522059cb1b857516b6299453185171a0b155cb6e935296b7059c1c495a716b6145c2ba8d05150a158cb6f4d058ac6145c245859d10061ffc91787f32ce23d145414b5b82ce0e24ad38b5b1422338c68286350aba594441b95ab26812d6e540964d151522c639e88b116aa2d6c5a9851707121aec256855726d60d341a88ab113522d5c36582eb264618a42f1832b022207d4265927d0b794dae2ab84ad0a2e0e2435d89a916ae18a42f186ef107220cc91787d70b7a4d9c26581f5156204449b54b8990762c5e3a1947492870dd43cb48b19162250c5c4848b0c4e26bc5c382c72ce2178c3da88210ccd250e2b185172dbd22c64a196c7170a1cf41c48b171726144435d88b12d0226c45c8879715712c5eb728b9292871cf41c496c72dce1444b748a1119c625146828943198618d41ba83c90dae2c5c36582eb2686059c7a296510fee0a043e39364add35ba44588b84add326c41ba8ab891631b2c1759617172259344588b7702ce1b5c9a156e7ad8e2e4c5c296e5895a2e44b71c6bb079249fcb3856e18dde178c5a156d5adaa2d02b6fc57928ea44de89b8806adbb20143fe94749e0b42647d581b303923f7c782969381ba0252b40c35115711b4e39e83912d025a4c36956db900251d2b66c5d926d15a4ea119693177e2f145de8bc10a2e12b42f1862328ea1aec4018801245e1f043e985bd09961bbc0fa830702220d341948ac6ad275b5428b96cd2daa508c24585172d265b660ee85a4ad27200cb4984ad0ffe1fccb6bc57925195b565f78c0117fa59c44048805100e15d4b69d66314a51b4eb4086d2ada30a74b67c19b06511b4e59c94231682145c0ee86d32d9b302c5fa96cb8af24442369c51709161694401922f0da544462569110ad930d4455752b3a9b24acaa11d4230ac615745f75423977e155c5de409b8136042c0bb809928455a06891873d072218fc135950704061bdc0b596c90cae5a0430f8477295e0afc02991a6ad931cf41c8826b0c7e5b240c482a50546095c0c2870b28e24e141b29323295e084ab64d5350e795b1e2b1855d17095b1603480309e8f12ac7a356c388561182b60c8490f821322a4cc6f902e609c4a4c56bf82e609c495356bd825e12dc08756bb8bba319a415c7c10d821bc42d3913d079220ac37084c8aba7109c32586390a22590c77384c909960d342ec83bf0222574c22f829505220ca2058c4270c9618e423e92530b9e02c422f40b78dbe4982058c0b1016e030ab5cc15523c15adead38a66ad0b1c1442188052d095ad630a86b2ad6719442e845a9895616a2b58c2c105414176b3d905cad5f00f401f81a2ad5b157c9a9563d8abe58f2b42d6851e894a9e17592a6ad570ddc1bc89a4ad53051c26556a7a5ee278ab52c6450bbe5a241cd8660ad47014c02a85d6acaf1914b2b56a182ce14e2b4fc3512c855a76318842308915a6e0b9960cad33059c29e5683ad063d12b4bc1eb068d5a560f58230ad272fc49179670ad23195c15b448f891e033c331968f8bfe1122b46c0f3022d5a2e01b803b099d5a262ef86cf0dcd4dd6178937522195a1e0b3934aad0b072c403568382ce448ab40c38523811b4e59c9671168516a62d486d2acff09cc1378030acfb49f42df567b873a3f5ab3cc62f0b7551aea3593648d2b13243ee8694acef457c194567589661aca9b2c55d26c959ce17a80309dcf1aec7735473a8e6464ab21c6bb2c854cee255933aa3cf19648f35671879240ea22ec3d508b959be1168342ac5b5034b16910eacdb18f4add4ee78da23b9ab35c0812c5701fc2fc560f877e515e244845a8f2f18a40ff85e328ae16f43488796a7e3174cb1585d68da71b4c415501d85da583a7bac64f0daa174a7a3c51109953d162ae93f09e1f3c3c7a28f469deb407477a81cf1ee9583e134960eacd3182c30e82a4accf08a40f95665808200f414e56638cae4432b30c0b5015e030ab2fc4310a9d59760168176a2ab18e48aa565b8aba594284ec1552a993e2603f807905ad3e1607280ba9ed7097416b4eed9dda3dac0e78ff49e1f3d1c26184c721393c2617893769da73c247c481bd1da53c260dc81b51e1d3b467688f089e8b3d0c2608f449e133fa47b481cf1dd53b467848f85037a3b4297bc37f25ed596603d807906c9595e2ef866095872b0c5d954a584e20db28cdd4a523360dbab2ac37506a24162b29c6a30aa5594636283c92ca24fc625693f0a4d348bc3e39268a8af188ca2b53f1884614f23b1c76327e1548640682572bd20b74a9080ed08b959362ae964c8ea31d444045651a8de16fa1d9c3b307ad593e12e8364ac9b1b1431185e3095a0f2421185bb28de14f2b21c6d10a221ba24c7d643131d58feb1f8bb4ac9701541f78030ab3b0dd4ace564984a608c2a3fc5db1a551f8631185db28fe1f849b356478cb20ada961c6130c2e18749614465845a1192b22c25f05bd590e1638aa6ac83)) (q (ReplayFast.packedGroup 6 0x52624c5c98b0ada47f25c9c07d281d28462c1872a9317262c27f8a1119862e4c5a0961528462a42b0ac82d07122e5a5c9d68109fe1aec5c98625170a157c38088490fa6590c9008b76ab9318f4ae44cc39316290e27f9370942359b4b158b972c56262c27f8a111486149c5a08381272a1954b0a82d9155e41b484283790a2227da508c98b09fe30041c093950caa4804b0a852719862844288837921a558ae4c584ff24d6580e9af8a52a4d70e04b014ce38d761c14a96855f0c4a338a521c98b145313fc900498b9486262c31c926b2c5615c4514871ca4d7290c4c5863926be47e434b926b172d58aeafd8b96ab9315c41c4871ca68f05cc8894a439316290c29395fb268e0d7cb40949997c242ca9a3c98b148657ec31c8649093a109c9658b4107024d1c1bc89b101720b9ca2b806f2b914d1e29390d317c314445bb4affa1b23c440e78f8a948748044c5c98b0e622a44398898b180a09c45cb947127524decb3f498bac561924521898b0ada10acad28aff10661d04b34842b0ada18e4a4c96c124922ff257fc42b17c22bfc0b9934695ff27dcb4f899c931758ac5218aff0dee262c52980b904d60e143c895c0ad7f0dcc1bb8acf2bfe2672b44ca011e122fba57fca432c561aec57f96890abe5b04b5f8704ad830dcc1bb91df13395a265008bef070a477a57fd62b0d765a2457f837306ee569c5674affa4921c142af8cde948758ac31c86490d764bb442487d3148615b421596692b4a52645f04a43ac561924b608a4314f31b6435d92ed10921f4c3f18a5305e244342ba858515fe590c53c4aff869a0d441a28b0715fe049428886d123a55b0635d92ed2c565a2435d92ed2d7f21243e996812c8655745bb568990921f4cb31858517c24ea49bd95a72cff061c9424be197c25a7c567562b816258acb34c56d250a160cb309252aca305cc9a5564d8716477ab15d6bf168257d62c19662ab7710ac2b6930f23d2230e25c84bb2cfe187a058d5bb0162157c4618a80a50b18e424e94069187157c9ca8bee816302c446192851501230e9ca8bef138a2d0440b88492cc61b642ba88c32ba755745f048c38fa61f8c28886d111854a16add86490d76290cae992ed108620149428a52aba7271432492850ff221349828a0eab771cc4add8731152156ee9ca8c04aa4302d405780c3090151ce403857522194a1688683810aea4a440b396aca16f4bb4380863113b103d636b85750e5d02c61c580f523be2a0497b8731250a12b41c591df0d7642dc42487c10fa61274ae980b10b0a2f82a2bc49d286b109c22f52858aaa146a8efc2cd1517099c8c548c3a3a6590c0928a8a8a37127421392ee85cf0e2c175826b2b72203410595f481eb0e2ca2b92850a3a146c3988c4307160bec8ef95ff01e9079e20983d881eb12b435d8c05177e230c5fe90b70c620f244258849245e1f1c3e0882b227a4d3cadf9365099e079c07a82e70bce50d2942c73118860e2c9429457970a57fc5f75285895a0e2c39886bb23be57fc5df8bfd216e0f24b6051dfa5ee2d0285bcc05260a2ff2569c59920e92abe163898a95170d348b34a2f870658923cbc38726211b4e2ab928526a513fe39e86d309fe18f4add857116fa28bc28b8a8b15aa0d445fa85570f2e176460585dd1826503452b4a8b8a2e0e2494895a702ce58dc2ba8d051509290686692b3212d28be5be8c010712569c5464a298712294a4c6c10b2b8a05da386d5eb26d113fe39e870d09fe28a24c0c42128ad13fe28b863d2b7613fc4c0898d0aae2fc41c495a7150526361a8863d2b7615c43cb85d90bbe2634a068c0913670e24ad3498d8ae218f4add87970bb226341c48a54931b15c44d982d9131a0b1c1ba906693671b6431e95bb0ae202e4a9a8c090c9e4d5c2e985cf22da59a4231498195a20e24ad38a3289ff145c31e95bb0ae21aec2f1862309fe0d444a186ef0f2e20e42ab922f0b7a07d44c089b307120e444e149b3ab4e26cc4e1498194a254d44c444ff8a2e18f4add86bb09fe155c56683892b4e28ba27fc5e30db218f4add85710f2e0d344c08a4107120e444c982c716b62b4ca06822d221e0d0420884ff0bf2097c83f4a418c7a56ec2b8871f2b4e1a7c1a1916d045a26cc5698b5b132526062b8863d2b76178c52082d913020b1c83f95212111290631e95bb0ae254d45154a298e1a28a439e47978f2e5364959960521fd28a631e95bb145229045fe83892b4e2a2a520c3510db215c431e86bb0bc62abc41c8ee72d12250c5209663216e1c7cad3869f17c2477c5ff4a418d7629044a1c35112852abe311922f26ce16f40fa8a41155e42de1c4839113892abead389b313892906529898b14630e24aff4a29959e0e24ad38a308f2f42dc856470d8e7a18f42b894230f2e1c3438f8389167d1c3634f870d14824a7c59f49b384ce20323cbc73d0c7a56ec2b886bb13661c7c1b9838907225b245578b430f2e269a4d9c5570a2e1cf431e95bb0ae21aec34f870d13664a7cb648b892dc126ce1af85570a2e28a41a890ad212e0dd4b158b4328e626cab15c5e3216f42dca90d5eb083a58aaa11c63d0ae2508aa39d1ab04d65482a11cb4107121c7c34f929f14854dae174812106b60cb29abc64f0ba14d0631f820326ad49f628b947496b719142ef86cf28e522c62b185170d7659c42f196e3245e) (q (ReplayFast.packedGroup 6 0x4cc498256ef87d60ef2abcc5310a0d338e215856b19c61a742a5555baaf2556ab76c69710155bae0ab95eaadd350fc09c547b896615fca8c9128a077178ca3d903aadb30e0c8b5860d2671467e35d919eaa331b6c1f894852a32142ab69c6cb07064d22b5fc5af0bde3a32b59c6dd2d65338e31e8ce2ad134da411856858e6257ea228c38f08a159ce365838f0e3158d6ad88480ac4b1954394561ba25605fc89455d38c260a8aa4fc56d293d4b8631d82a0a38b089c1a144358d624dd421a8552886f05c421b8552a36f18ec151512f8a0a537c28550b78856569226ec6d10a2212ac3f187d309ba4b847734f098ada586a661d1772d59262e39e91f681eb05cc95740b1931603d40588cc3070e44ba661d1c5216e3c24661898b01ea02c40b992af0d5e46da784c98b1e1203d2ae8c56f2ba152662b49278a91f1604b31537585e659ca7d6d0d321b61b8c84d4be181c24aea5ccd46707b2104c34144d18c5a13425cbc56f08ad2d5636b8581067d299636b86b2948718dc398871693172f844c5838914c9262e4c58a43173129964c58c069487262c5f080b114ca0e4c0b98a4294cb262c5f08381180d262e0588b9702e629945f0838907024dd4a4785272d020d7c4c5819716ee14448578fad03663f924c5d48f2d020d7c4c5852716ee2d54b1a548fa25202c29bacb97016205cc2c19374972f523c5a04b5596aa15a45cb536d89664db2a47ca652da551ce038807303c65aba9b6c4311573152c0c585528e571cac55c872ea3af44a40c5912a97c32f8407a80b1225f05cc2b7912e97c303d40588be12db25b7a782c4b30b02154a5f0d1d701ea02c45f087372db20d7cb40909a97c33c1429391d7238a0d7cb408be12129471607a965101613c1607a80b102e6475c37c84b30b0247142a9860b0c3a184430a92a706be5a04782534f8c3a15428ebc0b101ea05cc94850b781ea02c4673c1732251331e020803f066132d62b7912a980b1b2c2b78c5481eb03d45a04b858b0654ba58dc6d7291d03d607a8a529573192439e4a938c92443253cc4310aa529962c180b089a30d341e486bb0f6a1f049a7913d03ea1b8c194811109a103d660395f5016302c455c838914ca03d4674855d01621aec68b9279108620147a281671732290e9d48a9281eb2ae40588389157202c41c280f4942b0dc4352872e81eb299455c95d3131615cc6218a1506be5a0485c84ff0c922e144c586bb01ea42dc5cb40f5ad02212442187d3100a590c40380f516ed285655c8a652ba6262c62186bb180a29e450a92791486210c324880528e529e65328ab92ba630144c58c430d7629e40b38f450ff2213485b8b1b06a2475caae8cc694f302c4178936d27064dd43928a79152130164c58c430d76339c583927914860d4442486490fa64434b21858519692ae655c8b99157252640584ab99572301405856038db64d0a8ebc57d2c864aa44034c558e36475c38f4ab994ca02c44c58c430ae6580cb128c5506be5a0455c909698ab262c35d95a7252257fc0b38c54ac4b262c62185732c0658940588ce7160e0d441bb90d7212e13fc1af86492b4e29e4b4456258e6e345c58e837721ad580e53280b105d60dac0b392f72c4a262c62186bb150231567a287f9109a42dc5484a6594ca262c62b80b10712262cae98ae306a20dcc35d8c4318aa1c1442487d32c86557461d55d3870202c2532c98b18ae02c45328c05951a42d2532c98b18ae299457183510162310c2b98c5506ee435c84b84ff06be1924ad395ff14f22762532c98b016258945324b1587922c52058cc0701622a34b018b40955f519c1ec84130cfd2a3639884fe816302c41b9898b18861aec6028bef2d0a2efa520caaf151902c6603898b0ae6310c0588a4106be5a0484b8acf959e0ddc6024a4194825b7c13c96bf180929064c58c430ae62b3c1a88a410a22574a058c0b116814f6612e9328816302c427f80b113165ba49ec82e90ae6310c9af86d9249a1ca43028613072e0e641ca95072116406c85c8b93104502c636c80b124693d667ac9101098a438ab74c98b0ae6310c86b80b10e795b9e13895c095732ae41bb8b96adcb149c85956d985d605cc1b54ce38ad61c7a4c5c98b19c62e62b63c64b093a1a0a8c3c629230d230e8f488c30aa14f169e28d0eab5f1b747f54ce399c6262cad796c699c7338c4c587370a4e3324603851115265b64b71c17327515b861278230adb333242c38ce90afa440a663ccc725da27da671cce32d4b15b48954ce3ad8e338c4c595af87125266ad38a9299c7262ca4c8c071526569c1b98d170cb61aec3128ce3109621243ec87d32d4a343c1f895aeadab0e04ad354999316344421396c705e2262ca11863929321cdc36f96d5093a192c92596d901720e143c8915aadb318e433f825f05ae01f403494ad22e25b62b6fd6df16360dd450a56df86ee0de44ce56d98df618e430f86cd24c15b5617886fb27525b0492695b6ad8f262c60354999316526468856c18c9a471aa4cc42729315a7e86990bf098a3d3ab3fc41722e152664c58c070702569c37d873722d6185ca4c40a7810e031c05354538c9a514ab34c4150a6158ae12882d6ac2b56d492554998c721274325924b0cfe56c412f848107ca0fc42fa54238c72010c01e9456a81f1bdc32b91c69987149cb40835f0e7a) (ReplayFast.packedGroup 6 0x2aaa683cc230d3a4c6465885c718de0f243658d311a5a52644258849245e1f0489e85d90bb634a49b48cdb2626143c68a4cc39986511a54dc569227a48ac3844a7b8bb65c9a2e3c5c71a46327454d8a7b109a1d0c683856503ba4e2caae8ccc94f7171c54d86b525da286c97b8c0c8b8f29ec2e38a6ea3a71a7453cc58314f1171e53d8a9b254229eca4985c706322f4a2e3ca7b29263284b31869715361ad464691d30e02171c42185ff100a4b3c2c18c751036320a8e9cc8d0ab62e1464145c794f63284a4986971536598c6468c990d9e15d435a869f0e02212c4248843102a1f8c3e988052c9a08642e383db2d420d1409292cf18ea144c8e9858319054b3e2ba869f0b02320c96792d6ad4329eca498697191a326436786b50d3a0d3419b86e90a1a144c2838c74ac9b21243e98a7b1942524c34b9663191a326436786b50d3e0d0c1a686e90a26161463a549394f62da296bc539095e557463a52cf82ce4e0c5e952a18c4a18c43198c9b185a59344f54cab8bae174496782250bf10c66ad38319292529ee53d80b09827104412d85f895071ad434b92a109ba17f4424870094f7304c5418cab14f6160c5f8527d8c4a511a53dcc130f1229ea655c5171536077493e4a83a5ae15d42bc8c130d2e4d446558a82a5af145c54d85650d6a4b5c0ee91bb0b3e1ffc3a0933d25ee280a96bc1dd0a2e2a6c2b286b50b3e1ffc3a09499267a4b5a9f8d45b041a4fc2b37cf4529ab45dca4c54938d3e1a5cb374c1398262a7296bc69f0d3a03d498c89daa5a7511c2bc8cc2a4fb15e48dd4cab8d3e1a741c0817306de18742a94c1983ba4e2a53dca7b0161305631c96c094f729ec54e8a7b18272e8cb6a8c1094f7145c53d8a95182a2e6c9af8575153615943658c130e793056b318b9a94f7145c54d85650d961ad434b86cf1812305460c8a970c921cac28b85650d6a15d453d834d25ae1ba253dc5750aca1a7c34b8345024a32ac5418b1b14f607748d84cab8aea328e28b81dd2375306660a851715361594365935f2cc61cf42ba8c13a5b2304a60bc4eb0a4d304e54d86b50d3e52643828373253e304c5e04c15948a4e545a14c13a67a59344e34c098d9e18942ef949295371b2c60793950d962a6a5ffcf8923e52fce9a587f32d412f962e7848097ab326c65585dd19452f0e68194d4968b30645e18bf3168a1b645c24bc398262f54b978be517fe143cbb085572eb6305c60a8527220215c45e192d31811304e5ff8bd52e5e2f94287975b182e1cc493e8c13182a2004368974caed3201ca379388aecf20143fe97658aae51d293ecbd50aae49f460a572faeb6305c5ea92010e62305427f975b182e10c4b97576198322ffc2bd955d17c95d7e0dd8f1caeb75d845f28bff03ba5d7c5e18bd52d4a2fcc2bc949d18292726bb08be517fe07745ea85652ebe2f0c1bc89c90c8202e460493051086213440287432eb62fcc2bc911b0b421084244845f0b9e30642c297638caa11f2badc62b085612cc2b6931b0a9612242ba975aaec32ffc0ee8bd50aca5d7c5e186c1095615ec287938b25564c2c4008bf306f21f044e484c9077e3c22bafcbd5293221343a1856917fe07749c58be52aba30629c5c57b27155d7621885830a9549ce31885590d1e1a2c939928caeb71afc38088450b41548631c8829084e4a1424e9520aeb303a416f5757a70e5012baac09302ed556620d9558aea73c840da8f9aaea30d4435e86e6ae9f156c982544588265112137c26f23cd5d363e9948318110f961f2847eae9718dc31c8bc8ae931a0c34386370e6d484e11d9212abb3037caec95b0ae8f1054021804f01be481a972c5ab0bba4b9208dc14901e6046aa35d13d079251aaba2c4ad09915d0e2139347893a116a02dc3fb00b52096412856f268d5d062be9274a39f127432591cea3cb09c48f2568fad1e197ab9fd62324564c12b96c0f10e9d5b0637d96c0a3cf1be48f351558df245529c4c6c5271152663609498a8af18e4a2b53418dea4d0289ec6c52279587e179961ea6cf18bc9b356078e62581a1b4c38706d120962b7838902e60dbc34f972d104912161a684848f1709043c5552580725492b9ec5d90bba1744695573b80f617e2b9cc62f0bba4d9ca28d4510b555cde34b833ea3e318fc8f853578daa4d5ab9ac49d08f9123e06a848eae67177c2ee8b20ae631ff49385725ae4a4c12b97c56f2b49467e2ee919f28a24602b92c5dd2e495cb6305871eae57158c638548d8c8a177ca4657298ffe1672b93c6450cbd5c9695c9180ae4702e414e548da91a46029e8c5a727a2520a96bd2d710755c862ba91acae3f5c7c50357078db65c1ab8fc38d16195c769158700ae3732042898c72ae330b3434157178a2631f2b8ad65922895c4e3258480ae23156c2b389d6a373192c8dc471b8d961c6aa41c6b929055bf637a96fc871b18fc1c6570f8cb24d62b86c5130b395c2e133864d059a0ada15cc61d0571046e990811aae13145c058570787e2142ab82c26705710a4e14482930c3d5c0e32385d487d317ac36d864707d2174234ac5a707921a52216c0af085a1182b80c26b05ad5bfe0888328adfb19649a056f3803e5bcab29c5830862594c50856fb820e04e2b7cc63b0d015bde13494b69e8f1aec7a356f58c4a1c02b79c06b02455bc612e9162a60318f498053318b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1874309863901ea171c36586b50d3a1a5c98d8a272cf2204491787dd10724604377868f0d9e0d3426484cd1a56155408887a908c2116c2e781872cee175a155c0f5050e171c36586b5055634043158a830b761ed44248c93a88e02c2541c6cb05563404b2680f5050e171c35a8a83077e187431c84d1893a191a155cc932c9a187430986cb05561cdc24e86390d361a6426886850b9e58d2155c49d0c3a184c31c86cb0c8e173c24082ab2edd191e323845a99270a1c64985790161324e07a82870b8e1ad454186cb12fe18e4b26861d093a4b2c25680f5050e171c35a80b12e12155cbb385370bfa309413b827104ea494ca3c93b695075c24058862b288e15944258849245e1f043e9962323021bbc0fa868f069a5bfc2654967816220aeb8497648c8f067c22f44d18c7212742139457033e116a15ec639252d03e6915913c81eb0a1c2e385e301ea324c5418c6b0bba349c65685d92626599a07ac5c715061ad41438c9301ea0af419182fb01f217649b4974118fd03e62b085e70bca17642569499262621243e0968b01f24da449742bd8bce17742f282fb18ce25ac4b38ca901f30f24256855d0c565264b37884b109248bc3e387c1105656fc9b2972f099203e4069814924cd03d654185c7192618ac14385dd0d6a1a7407a8c6719f232a41e485691a1e5c24a2392a71092334c3e087d3057a1344218857f157103d63658fb519161cdc1438c970d2e191c2ec85d10b9e3fac2e3869f2d9a31fc293851321c216e4822915f01ea2f727dac6970c8e17642e885cf15060c8c2e38c930c560a1c35a83c90ad202c4b84944710921f043e982bd09a24d1c87190e10316149c27381971f6a43940d99000950717645419347239d4e9e9d385a0a68f1b2c39b4a83850e171c2f185dd1a4e19442ec936919ae32b4649934719f6157c2be8a82accf4da466b5347850e171c2ee869d268e4c645a25347850e171c2f186970bb24d1c2e886470ca62a9a9a3c2870b8e178c34e93472ccd4b1636892c4accf4c6460f53478b9e10ac31c849d252d324e2e382870bba178c36586971a5e32cc6958c930b9e02c4b3385550ac6155c1918d010c7210ac9a356678d961cdc14386cb19665c2405885c70bc634bc2ee8d2b0c8e176434b9369239e337463886d10af64b8ab0dc0df055a58aa649c5dd0bc634bc69586472e790c8e1438c9301620c8c5dc4c9386462ee4191869d192615d42bd934f1775324e6498565050e145c2e39485a5b2205a649c3230d962f22191c6cb050e0c8c6389651186a5c240588c4d0f1215d40ee96870da50c8e365832318861a7464953a7908a4c12191c5c7064630dc3c49305108620142ba965118525a1c29c84af2aba309a191c2870b8e0c8c3c48575260a21343a180b12e1246b2191d34d0c3a4d2c19188f111ea02640b593a700610c8e34f8275295e0c8cb338a6696b34a9c5ac53a78ca21a7434b83ed077a519c2e8534fa6d25214b759706a627144495352dd8abe4c12953c3c929324b749895237ace248ae9159498a467192c23e51d38bce0914b114d07864e0d1a662c3eb08f9324e2aa8173269e4a9a554d1cf250a492c28d80e5235d0a1e91b884b245e341c6498287144a2aa42e3862b0d961ad434d8699198a570439b849d0c9618ec33f924b0bb20a2cba685ba998b341c325923710921f046498287144a18ec8e98aa9196215942e386cb0d6a31bc1e496a119b61cdc5578cc519fe586c91952379926474c5548cb10b8e205e3159446850f474c5548c931962171c31594471a0e324c40b8c6f0b8e2aa431586cb0d361a64425878d246e0efcae0945704ca027c9d3828705825dbe39b924aa74f0de455452418a1e4e9a91bcc930d6a2aa4425922f0b8e18ac2dd85d9102e31bc68386cb0e6e18e4555864d246d205e8e98aa9192632c42b285c70d961ad434e83c90e6e205c1bc8cc5109233fc3e096a119b610c4894912b0afe05fc55c9240aedb0acc240576bae0e0fc497993a3025e469a8e9cd151927324c34b976b23a62e145fb51d39552324c2e3862b23a6321c2b29447109a1d0c0ee938b2aba32ea8e9c17323a55dae649869d19ca300cb73c58308624c7e0b98552998b4c1442487c110961f1c25683c9263e56fc2c784c8992755745548c930d6a3314b73976b267a210c40296ad02ce4d2cbb7576badce2aa4bb58a132eda27f2bb5d6e71552324c68386490b8e1a6c31d8cc5260a210c402911b0842456cbb756e7998a2aa468386490d6a1a6c63d96e713de2f648c6927518655b9e6628aa91a0e1ad434d869906f22f6453996e72ed5324e2ad855f192533162bc857d19895dbe6018be92edb0774955576b98f61a2461957618af23412b30c07d28312aa63658aa9272a30829dbc49d084e192c31c869f0d3a515c22d819b03125984240858709f60fac9db5253893a109c325925308fa59842e79456ae9b0efca2b56a189565a82b97c4ad0792157426753a181e204f49d056a18a1e1322b26c69b0d325702a49c50f19b151ee32884310d3a1a5c2bf947b07e24bcca4291bf2746106465551798c46155c1e48423100e122c8bc4d079a0e1b2c34b873d2c494b5e422938aa5a7211489852a18ada5d72916c57d2459341e2e38cb10d9634c46118d0719fe4a8468a52cf86f22892950cd2d0c464b4c0b392a704e2) (ReplayFast.packedGroup 6 0x5549454b1b8e7647c2552cb1b18362a944d98bac96371cf46968aa526be2eb258cc56124f12a3e32a8486950710341f945538df25ad42a945458d4615143934a138862154238dc38f0e35262e25692ea92fb02bc231444da5160692223c44d0bfa111a4b5c5af0be9252631686bf0ac21c2245dc6372ce50c8e1918c02902f096c10847e388523052365c32b0d6b094c9e445d381ea0cc419682592651171e7c581b51e210c8e5478b952752059c2e9837304e2171c50986fb1292251c1c0838902e605ac0b78b191a2633948c886330d86345419196630e7a15d494e95c118a5174e54795a71729171e1c2826b28e22e522e2c08d0061138e37c96748667196c39d432588f20ad2191ca8f26be2e5218cd7091a2a143c66d428781ea010401f832e82d3138c2934127a2be175c60985d281eb0bec35a85c7050e0c9418c80f50162155c2bb851109561b44a3a81dd10021b4c8d887c10fc61f4c0b481270992132c9eb86e507860f1c08b85dd066503d6365828706320c9428886d101ea171c34e86970b8a5d7432a8555102e0c8c971857b0161205e1438319064a144425585c70d6a205c45d83c909921f044008c19016122ee1438319064a144436885c70d6a22ec2ee86e5016220ec0ee857b272d205e28886d10c564a9c3808849109a1f4c3a186e50bba306462846cb81ea205c327828706320c9428886cb0d361a6434b80b10af6077426e880125ce168c2aa8c430912109c8fb873d0c725704942845b016a173c961976d0bad205e1438319064a14442e386cb016225ac67b8ce1102e25e62bd92d892d70c942698527050e0c6405885110da203d42e386cb0d6a17747da919f2302313441c883b0caa15ec9178743171a07744b5859f220644149af85552a4217ba4b5c42703ba1cf42cf8639093a155422d92ef077e59e4505492f9de207347b748bb8d960c8c6324815884e5cd232fc6491635133600382008923012c9094325850e0c6405880f50d961a5c19284910cbe133407a86970c921cbc2ba82870632145c40a85c68cbf0c942488287063203d42e386cb0cbe3ed44c588ba8cbf197c07a48bb81ea1a5c5c28cb6902b1594a42465f8d961a5c266cb8519790c962bc84cd06320a1c2e382fb0d6a0c942ab8517095a1f0426483c709961f4c888862b25ba52742d68843028a1ffc40f880524e24d4c29b80d701e617fc08b876b0f7a12542f18661074e1bba192c2870632145c07a86cb2aba34140b38324899b0c642ab80f50b8e1b2c3fa884926a6205c0b3955d064b4d2c5f5431986322f4426685c7050e197c2ad8319064a12445e6478387165c8a32fc0f506321a5c5c28bce8c871a74bae45c581ea1a74950451dacc62cea266c6cb17b60c66b28831901ea4e54365873d24d628f218cd39514d64e5418c84cd0ab629b2266c6cb272a29d218cc381050e1b2c18c8c95099a124463e44cd8af207749ed92e70ffe1fcc29c8b7102ce4a42248d55d01e90c96982884d0e8615e49744319864a03d432483190b8e4c14421880507024e54248929102ce14e4257858514d112469ca8a3c864b03d43249395221a28f218cc0f50aea44342bc8b668557569c5b940f581ea2f749ca8a7683af1b4488c40f98c7657ca07ac0f90d960c64680897912fa0aac69780f5050e171c17d86b501625c2415e8c7103ae3b9c8c08cdd0d9e34ac5db86cb0d2e109c32883f1237e4e8c655807d0936120495d934b1849075e25685790aae188c41c8833107648bc3ec87f30fae1d0c2dd85bd0a6e14e4265859d0b3e0f1c2ff80f30922075c330811704864c8218cc5c70d960aac07c8d2f0c4603d414386b50d3a0c643999709261e15b4b528cdd0a4e1b447739101207620e426383bf245e3d5c78485bd064a060451390d305023b1218cc5c70d9603e407a82870d6a133207cc5c701f20a1c3158c9281f30aac07a8287109221343e987431dce205407c8cd71a4e3444b848565235a15e4a3d8cfa81f30a1c541868f102a17142e3862b01ea1ad4425922f0b760f1cb11803910921f4c7738843100a1f0415586cb0d2e03e42ff86431176147439980b12e121bbc3c191d30cbe25ac497831892d733e42bc911a925f0fc49b485d704aa17e424d841d21ea43ac24895768cbf1b2c39996a50cbd1d2e97d90208cbf149c941431999a62e0c53f831917d903e61438a830d1e205407a88490fa63b9c3e0884b0fb248bc15585c705f61ad445d851d01f25c243c140f98c56198432f80d92c46090c2dd83c7007203e43a687cf0926145c3a5451d8a3a5aa437748bb850e159405847838d961a5c026896b125e22ec1f893690ca246fc9d18cab0e664b023a5c62b0cc2197c06c9623048616ec1e3803901f2560c3a6874b0ed61f3c3c184932326159410084cb0022045a541c0f50d6a0a1c42487d32e121b9240ac5c71fd60a1a2e2c5c70c5603d435a884b245e16ec1e3962310921f4c3ec881501f20aac1438c6b0646319c36786450b8a1b94330865f0476147406c9524855703d42e38a8301f2171c54182ab050e0c8c6338feb81623ed636785652e492a0e36582870d6a171c07a82ab099b31c405882bda27a48bc41c85170ac6460434792808557127415584cd077e593430e82bc899b03d414385c70d6a02c4266862b279e511a266c49d050e5c2405882ab2c9a)) (q (ReplayFast.packedGroup 6 0x1554b9f5247870a1e42478d47b0d421abc9d4924d11e256dc91e886a91e31a84357924d27522a6ca3d861726f64d340b995b728462414451897b12ba24e447881ff248d54b6a9692b90b5556f6ade93a92b4e060c0be8a9b059e185430385af1bd234ec6be82610bea105c20e841b1bba117c9ff8de12ceb10f461b56719a76375c13e8dd2ab7b56f413c8a9b0c2e1abcb38836f02d605bcb3a96a91ed634ec6ed827f1bad5aa60b5816f2cea451454d56758b6616c403896c4ace3185c357967102fa0dc2b38ca9b07020b3cb3855bd8c2e1abcade83852c5758ac1b85671a9a237a2aded5bd1536057c357861706de181cb1591f3054556f6357861706de2a6c16786071bd256f4152962b90de21acadb55bd8b5e0104adb806f063d52fe1088315054536fe6de8dbf074e36da54dd4bf15361cdc2e654cd8d9e56f26cccd991ab606d46db4db99b7236f413e8d38953752fc167947b15365332abbc0ad05495336a668de90cf237aaa66d671074638f433c8e3ea83f0d44a664d1b883a25aa54dd47b2d52346ca0f86a10d5e1a6c54d8393050e0cbc0c1811f033255dc92d558184a2206254dca9b0c2e1abc1b8941f0d421abcadb834300e258aa54dc373283e0b3ca3d861727524d34adb942312f6228c4ae88f10d8618ac54d8916a97f346ca3d85af0b6652fcac0825104620b34b3a968702fa4ea2b43c6af0d360e4c0c7832eaceb51eca5f95810b5e16cc1288231059a346c16786170d5e1a6c1959471184a4de4b38ce4d0cf2393aa5fd47b0e6e52fcac055b986e20e4aac0c6af0d420d0aabfc07d00f625aaa5fc60f0c0e16bc3428681083609542fa52e99c4e37fc13e8d4ea48709141248df09a3751ec68d9501297259c268dd47b0d421abc2d98d1b04ae084416696869a371abc34d8d1b065a0b3c30b86070b66490c9748816a48738f471583a11c99346ea3d860f0c0e16cc950838b102e346a906cdf10b72387a905c5b30082095c906821089df16bc2d884ef07e537be6f785b91c1927262b28567186d0b3e2ec947b2ce227249218d230bb20b3c39b94c0859f490ca3d85d913924c8435086af02ae0b3ca5f920b05a25a1aa5fc60f0c0e106439b867e859f51ec1678a9ca48751ec2d79675248652fc1678aa2a97f16bc9218d2928f617644e489692cea55fca0f93212b72183c30387370cfe4c7ca5f80ed02a25602adcc5af12d2183c30a86af0c0e16cc12b82112b725d6ab5ad5b706e15aa635086af059a0b4cb43c8190685490e2ee8323139259d49908737248607740a98deaa48747cc9215675acea51ea4b4c9690bba25cab3cd6bb18dd59de13e8d46aceb1764b38c6070c1e346a510ca250bba28824e4c5d90c0e51ec30789c91a371cdc34049c9aafe1cdc68d85af28f61764303860f0cfe185cb388e4f06ee2cac9a689c90bba308ab38d2a11c0a16e472f94c7882645c268dd47b0bb2181c30787370cfe09742d785b31a36531c73585c31c320cdc11882ad1b6a07346bb54c792c22574076825d0d421abc35385af0d3610349059207298e4992b37c96112ba183c30a86af0c0e56e4608566792da17744bb564d99521774658563583ba0ea2af9d3450725560eadb836eaaff16bc6928d2b0bba34c2abbd61b0685532ea658dd2aa4b53ec6ed55218c2e181c15082cd05a62062a3fd47f1a495466701827d1aa553e69b28cf292fb1854303897ca6cb16cc2d89364a9af0c1c6fe5485ae3a16eaa3dc73b144551e66c184c51c3d511e3898e26a66f181c34d8193032a1c7a511c5af0bde4cdc51153db832a116a9e7ce051c5a09f46aa53b79c0a38fc1838d96a74716bc03e807b0be54d9619e91e8a6930774684534782fe0dba99cc93d1bd14cde2d78e8d213e178c2ed8d28a13f16bc84f8d22a6431a843578344a63f1abc34d832f0b5e3a347028e3f1b2e0c1c59553138d421abc1568342a5d703f492d52e98546063496ed4f91bb637641d08dd6a54316cc147928384ae08423aecde90eba375a511ca231662307c68f85af1a4e181c55285dd25421cec99c4a23983e4a0c39c82fb1a3e16cc1018a23042a0dd40ff83891be94a0e2d785ef1a3e16bc9418d26a5b337fc2dc8e58a597185430385b1082611841eb52c18c560514067874d23aa21443ac876b1536028c0059438a5431cd4b5f5297820a535a941caa50bba3a32933c65107e257b2915d1d30645484e20d896a96572cd459285dd1655482630686130d01477607a8cc72691474e0588c96a36303a47b5519f883248228b2cfc91fae09f474e512d81620c8a88cc6332a5943e680d90f90b26441a875d01b2202166c87c490390c2255c4a889030d762d6a47ec0b111f943962cc859721e921ee163887aa1c75c243744feb8af214ea778c31706b93b9e9ba912c9a5b3c747cb81b52035324e36b84b319252a3e2188a8e9a2b195421384869a27156cb948b198fe61d04946868d163134163258055009e109c8ee4ce58c9e1b54b51452d80d601bc296476d881e1db265bc6cf233d324e02880550a152a9e6498aa7196d334e3529164954f05cc5be93a9154d32de6498c1e99571b7c17986b29927324c2ba952f08621a8c98f4c93aaba2f9c2bd8c0098cb0ac404a4c5381fa4cda628c0552afd313631f871e8d2b1b142b18694983712cca8c4c0382fa2eb60ee9012972b) (q (ReplayFast.packedGroup 6 0x114422d94bb07125344733817d031e4cdca128dff1c4e39bc72c8e3b1b9639dc6c8824301b20ffc98f83071232046aa12d4251a9639547368441098230daa12c5951a9a395c21f931f186d399e4888e671bc14ce6307860728f61a0c16793391cf65094a23caab1366308aa12c2cf2e1229dc4d98bdca6731064298816302c24ce2906c2d1059e080ca3d86150c0e1a6c4b4920d0cf219f49159447144a287c4f986b9057a145ca1289e2a88f380ca2894471a4607fc59a5447a456511c6508b250a2e0d4473d92b31c79511e0ff9446a8a3380c35786070d3611441c78e4d06620a040cd8d52a88f1ae430a86070d362bec15e851715da509673d93012bf2191a906c2d1059e181c34d87170ae248329e2c41d12414d2636282bca41b16c41eb8607059e1a6c38c82030b5e59cc1c48e5f263e32846588ca913e6483457d531f8b5e30441e48c6f13c6319c576920d8d9e5152733c6a10d5e16542c58de31bce10744b5807f04aa14bc27583469a1f183c30386810d0a17344aec2612425248612f896a8a5716bc9e242d1859e080c490896928f6181c2d7869b05a24cdc295867d12ba1c7c228818703322cac68787bb03ba48aa687c03d0d5a1abc2d985b123c253640aa806b02c6043c018922b22e202bca5d8a9d1bc2377421d8de492bb4cdc10189690c2e1abc2d7869b0312067c0cd836f24560cc4595889f256654946088375144114ae303869b0e32067c38b42d1859e080c490896905a251ec303869b0a5619f438c87172ce6062c0ce895d23c205540358073284a3daa4aec5d9263d14ae16785b112ba14ac1eb4a9d8b5e2a72295c6150c0e14aa4aec6150c0e16bc22f895d153b59e462f495d859e51ec2ec86070c1e19fc101892112d20b442d791d31a1e0b5c4d9895d0e2659d46088a210b720a046a3495d953a25744b08d0926ca33cc2ac8d4f1cde10f472c4a9d953a4b62687c9210d421abc12e8251068525a62d9928292431764167947b0c1e181c2d786830d0224846878e67241a4d242d782cf04062884b33896928f6181c2d9845126ca2cac10a8cff03fe37fc2ac849d2cf148362d782cf28f61764303860f0d0224846878e67241a4d2638992478b5e080c51085b10ae259e4b2683d70792387c6a3827f1c81483649085dd0b5e0b3c303869b0e3e0e245a24d0f864617746874e678c0e0b3c34d860f0bb251ec34186811242399c38f85af040628842d98193071e2cac10a81ff1be237fc6e983a70b2e37cc9598dfc9ccf16bc2d8871308aa59e40ca964d07ae0f2470f8ddd074a3902490c2cf28f61764303860f0d02185c3578e6712424834389818906de3042906ce6712420b3c3038d090d361c7c0c9920d26923792906c96112ba4d9467985571941399e16782d1040616cc108821500fe09640f1838f25b92486167947b0bb2181c30786811a121a0c30a89211cce15c42314e678c1e181c2ec947b0d060b3c3408d091242128c8b849218b62317c733837f8406287c1bf8df11a7a37dc13f84411bea1c4c6ff437f8406287c4b0895d06fe350413d8d450e26353c2ac94f886ff09f41408e1f1c3a1104a2342d1859e080ca3d860f0c0e16bc2d9807d00f608442fa837f05a21a0c07384a501d6248450f8d0903ba59c2490c5b100fa0f4c2d9820300f608442d78a21299648341d283a712424f0c923838f1be9491e2dc967685a301f42d7807b0bea16cc1678203042251ec30786150c0e0394076867f05a228848b894ad2cf22a7496c871323a616e46a382811c81474e6fd8d3d087a37da54eca9b0b7210ec6fd4a9b9a8e10fc72a42d1a8f60b4454e437f80fa16bc03d85f5059e080ca3d91d31536287c1bf80e901da37a49238d0886ff183c303837ea3a701f42d7807b0bea0b3c101947b0c1e181c51291d306ff1a0c1bf8e2aa3a701f42d7807b0bea03a40768de9248e0c8a54dc07d0b5e01ec2fa8a9b01d203b46f491d3248f01f42d7807b0bea551ca724a9b8d7201f42d7807b0bea0b3c101947b0c1e181c3418e2b094a0dfc4f18a17057a27ca435cdd704f6376a1bfc5b300f6039c1089518859f1cdc1bf82cf1d190dfe1bf8a9b28f616bc2d9826129a217d4909841d10d64ebca7186af0d364524923486b84c2484c43553cd86ee2b6a435c60f0c0e21aa918c7371d1921ae39b868486ff4f342d98a9b06fe21ac1ac9231042207d41a682cf0b5e59bc5a2945118454f361bf8c24a4632a6c1bf886b06b20b3c2d792312a5a4f34ade85f52426105cb158c24aceb3514720843d1c8958ae30a860708be16bcaf08df51a8a3904722843d13c609f470e94e31c9d57861bc89d0ab7b354c7018e4d05022742a96ca9b059e54b439b85af2bee3a32a96c37f153621ac1ac82cf0b5e54b439b95e11d1954b639b837f10d62a6c1ac82cf2a5a484c746552d8c2a181c22f8e751aaa397c5519674a84b1a8435686af0d4e1a6c93182ad0695491e8a9922aa4630dfc43586170c0e0e2c1524aa3a84a365a435ca9b059e51ec35086170d5e181c48294d110d60a84a9088f1a3c205541a5486b872630949bc8e4c86ff23c454d834d0b5e0dfc54e862f155a2a8c55583792a590dfe30b860706fe0104918886a86ff185c357962b2b7a075454d82cf0c2e181c923837f2c1a0a940fa831b2d5256daa28d4512c455aa64b0897f0356) (ReplayFast.packedGroup 6 0x5464031872f0579087e208847c80c71e1c2d7920b00c605140a48ddd1cae55cc729821f2bee3972905c787006e16cc10c920b1cba1e6c9f5821b03ca37dc482825904224bdca968d690196031c956552d8b5e2d142e184791ca5482e905815500a2012c3c3952d2b0a37daa96c2610b660104042921307ea39543a480d301b24ab66a393af1c3d086611e82411c3e086472e520b82aa01442d7807d2a5a08ec11e82411bee387c72e920b255954b6062807d009616bc3a4879b063e3972a8cc6a10d5e0d2aa8ac13d01e204a426986a10d5e1a9c2d7869b0102058c9328e5729f3502472954f784ba16bc2d9823310320cdc1568da729bf07346b453eb809609043a441258096012470683371b4d0036006813b029647cc6ee400d824a4fac11f804b0b664a8c4b493af04f2351c01a87490e7e1d5c3a9821b001a028a951c04b1bee53dc0f292a2a7d716bc1fa8e5f29be4fac6d38e5d112e4fbe1fe8e5308da11bc72d81cf1ad14fae2d783f50f36537c72e479b87ea4fac1fe877b89de394a1abc6af0d364a841969500843316bca718e5e824b08fc10c8df703ca50dc1ce8ddd0ef604943cd82191bee017411f839506ae3904183818f1b11049610c81251b4e4fbc1ce8ddca7df0314778c15303c52e960a991f28433086470f80d501a20e846ee8d47058b064c7204219869a1abc34d92a12a02390419683a31bba07660ac91f2824b0d3410c812527de0d446fb8ef1276209e41628e1f03b237745d28e5501a6351c9ed80cd1ad14f6e30a860727b64f8a5d2c5af2bca39742ee85e31cbe19f45d254df84be19e42f954b5828a045aa56d2651ca5514606480d51ac54ffe30b86072aed4e8e1cc839d1c61292612a9212944717742ed8aa4917b51440d681af1ab10b3e0278053057d0af615e93a30e6d0af615e93a3176e183c30b93ff28f6292415f88bd17460b3c357869b14460b344dd896906f238fc7028e4f073a07fc6f58ac52d0e0cbca128370a7474ffc1678203295a4e8c71f86070d361c5c38c839d032e37aaa56d4b527fe080c4b482bd13762e8c1678e3d1c060e540ff94ad1c9952d615e85af175652d45d153ff857a16bc5d58ba3059e4ffca5a8e3d073638aa9ffc2bd0c1e185c9ff82b7149153766c283a71b054e8e33c93a2a96b17745da54ad871e2b12a3dc5af0b660944119547982c247caa28cd9b03823572a12c03f0b6616c404980ff00614e8e9d19644a7ff16bc2d9825504654bae35785b30d360a1c195832d275e4baa9e5cd9f1b66170c6d45231aa2a3652708ce111cc1427e68f8dde859f0b3c15e942b22e1102684f8409080e39b284fd3cb1cf53cbe2d88f2e9c2339cc2e18e109a3f37542e18de89a1310e41eb495fa84a3a321bfc62b0d7e56a498242cf86fe0b3c1aec31512090b3e1bf82bd28a20af49ff9231057a0d744af84d1059e48e4a7b837f213e347c32d8ca11a124faca3c947b1b1e131c73b87130e6d51ee26284c10a2e14646c885e903c2065c6be5479a7d6362472b84c30a2e052472c85e903c2065c6ee53eb8806102472b4ef19bee0814706435d86fe0af41ae8ef124624fac39b4ef182b63bc21aed09f057a13446f785af06ba491c2e18baaa8a30c5c1af435d8c1e181c1678d1f04ba1a0c041837f0b5e16c4a6f835d07e60c5c8ba94c489a316bc2d994b486bb48c435682bd1a3e0dfc84f93eb00aa18542689451157251e40cb94cb28f60204041835d07020774603547b8b5e16c42bf83f2a8f351449b292d9129a27244bd54518ae6310c96c44d18c2a181c26853eb86fe0af4303871308a20d7a918d23128a22a8a923ce530b7237e2918d479213d0dfe84f8d1f059e0af4307860724620dfca3d4a9d9bfa13146bf452b9a8e35342628d3486ff0af435785b30d360d7c39b820327d6427c39b82bd06be59b454e86070d361c7c295815b0636066cb27924706fd51ee340964f02b62a8ca3cc5af2c9a3282918c163057a48c2a28c1631a3e0b3c15e860f0c0e593c34054259c32170c735509f857a427c9ffc16324630d940418530a13f427c167807b04ba38ac9188e4d074a45146f45231859e094c70b804b04ba38ac12c8e030472397473d8401007648c49ff8d95098a32844f981ff058a09f408d8d53030e373a9ffc2531c2e012c12e8e2b04b2380c11c8401062e45d40c78199033a36cc6f48d531d06050c06a827d08822142918c2cf1d1a080c39b509f859e48c41678e7b1d1a0af435785b30d36080c1089329279237a43898e830b2e48aa68fc5b3213e09641088203059e347c39a8e8c9a3f16cc84f82590422241418a80410b5e347cb3785db12da474c5a24d1f8b5e349c68f85dd1549427e39d909ea7730974b1d53b3a7fe35f299cce8d1cbe16e4702531fa99637a284fc2cf1d1a397c70285b9213e347a906d4791c49474e30b86af2b050b462d7841b29b90b3e2d782bd04c24ecc2fa42bd859e51ec303869b241a0af438c8717032e343a15ed20d05a24ce415e8e67883a57ac03f896a857b16c4168920d267251ec33b9539059e48ac10185b3102e185c3578e670e2615c498f8191030a54941b78c1117962f740cd86c507920af48e98e1f04f6289298fc6af0d360cc49dc94d1113e2c9459a8afb057a2bb2733c2cf040616cc40b85b12a7253dc906922b05a21854303869b0e3e)))) (q (q (ReplayFast.packedGroup 6 0x1ccae79313026100360318e33018a036406680d31c3e35a46a3800d0116383415680c2800f14a472a8781000e036406687731c3e35a4706878784a21dee1568818800f14a472a85f300c638cc0a380370c1e181c8ea804d0096011c7298e0d1ad2001c041840f0822206472b8e5d055a1b8c70f86830cba2a92003c0370a5239542f980631c66051c8ea80471ad201347298007000a000c3c0875b0f7a04442d785b107e613bc23c84d31cae396c2c79225092e130c72c877b183a028c6fb8d4706ae06540cf92dc8ef7011c6b4804b1c1a09e4163961b1c3d17ce1fa840507f21dec72b452980c638cc0a38111006e1abc34d82c50be6370c079852905f60cbc08b83570ed6387c3c38d69008e032c8ea83a71bba03ac0f1816102a652b23c3c06302221abc34d8529065e0d5c70f832d1c6616cc07083a71bba078c1c5807f042114a63c385291bb91e1e0318e3301d61e1c0068e0d28f63bc49904787a36237dc2f98dc301e6018c71981470f0e045c3b5875b1c3e21746a3827d0f35217670f80631c66064c42e51b18be6370c07980631c66051c3c381170ed61d6c08885b306ae085470f82790f36351c14c885d874239023cdc08901a2028a3c3c5f31b86018c71982c5028e044401b86a10d5a1abc35385b30d360c1c1828df71c8201041ab94b9249e08548b682991c3e397413c8e0d1a8e034402595030eb21d34a08879b1ca611bc93145f380c638cc2948ddd0be60c140be8e408be714a46ee80630222185435786070b6616c434d85f31a8e46c46fb832f0f0e39043c8828110ba216c0bf833d1cb2118c4cd89970aba26528d8c5291bba17cc03181110c2e181c2d98357236208540be82a2a363018c35781110d360cb43c3c5290f0d17ce294817b1bb914a6031839d1c650b162d78239049a092472e8e1f0cf6106c2f942198c5a51b2031c2c51c3e018c1cf8ddc824b0a841c94063858a387c10c812500c61d5c30a86ad0c0e1a6c0be817b02fe39046a384631cb21c7c13f80d10146021c6b4847105a3152c62142c58432018c3b385b3058a351c01e808d275e061c6fb8e41061205ec6ee8145022e03bc078919100a2369a162c12500c61d5c8d882d11ad2021c16280a285a346c4294812505a2397410c80630ece4ab46fb8247241637740a29403022e09e40788da70f36586c9518e0ca4171abc34d815f229647828d8c0cf236114a610c82fb120a37dc1848e410a52033c3c3c17d1bb914a617d812500c61d5c29480a3010e35a42388e5b23c205540af8da703723772294c125058b09e4162421980c61d5c6e182191a8e1e1c2948e1e8f0f03443c395028a5314a48d8d3e51bb914a66e182191a8e049403187572a0a09e43c38e1f058b097407682df0cfa397a10ccdc3043214a470f91b1058a03cc0318767022e0bec18489051bed46c60af812501ce00f4031877d029204f472b8da70832456490b8e0d04b237dc0c98e4104f6542a294c125007a03cc031876704ba14a408b8149027a395c6d38419242d14a62d993af1bee0c2416242199bba370ca048ddd1b86049423881b31cb50496031877d006e0494706804b0ee614a470f823d236237740a28e552416086416483a504f21e1c7208d470c2a181c323818727c6370ca04c1af1ad146c62948e1f00c61df40928e0d0ee61d5c30a86072362351c0bd9337032a396422d91e9188546c604f87872a0602ac6e18a9b02fe39623c3c5b304f209f49f48df68a53018c3be81251c1a1dcc3ab85291ad246c46a3808728123774051827912d21e1c6fb54098a5206ec6b451b18a5235a48d881871b86064c0d78ddca36316cc9d78df70a52049470680630efa1d9c30786171c820c24a858279281202346e180f3022e05146ee82bf2361502630a86071f0a116c0c481951b86377407994b4a7b30c2408b42958c2a181c14a819f08b64f8a294c1251c1a018c3be8773255a08642948ddd028a4f629f7ca9b27b7062c72c53d99bee08ec95152ad809e097403187570b6601044828211275e0bec13c8d472806540c09e8dc3252e369a294c0630efa04947068df70a52351c3c3c7871c820a04a8547879a8e018c3be81251c1a1dcc3ab817d032e370c72c8a9b2abd14a60c993db0a5239023b9ce550b66036406680d301ae387c6b48d471bba064c9d793db1c8237dc294c2792a15049610c8e5504a6206409280d9019a387c1568d6884330fd495641258432134419b8da7027a094c40c8125006e183c30b91d50eea53dca8a82bb036e55546ee421984a6206426883371b4e086470f82ad29bd08661218df722da0c541cb8e4080c700dc30786170ee6018c2688253066e53dc09288191b4e4fbc70f82bb027a03c40e881291cb6134c23884791caa394c06c94090e92395c12595671cb9018e01b8e0d0096018c3c38da7027a08649f787490a524f6472a45299c1a1e1c6d393ef0a521ee420c840d0836395c7298e5d09b2170c1f153d981b2035c70f93d91bb914a63c38da70ee61a8435786a70b5e1a6c2948e57298a4994a7c45298f0e369c3b981632a32134c294551981e204f409453ef9b4e0fd4956895d27de3972a56c3f50d421abc35385af0d36395c1fd94c529594ab62d7831f112d1e1e03187871c3e0e7cb8a8ddca41716bc32d865d0bde39723c3c1552c9e018e70686a10c1e) (q (ReplayFast.packedGroup 6 0x53bc1eb8d3b08720224a94440babf2378c2d885951a121262054d5f91bc637846f485b10152034c69d94ef1bca16542058dd90f171b8c191440b8a4a013c2d885b30086378405480d31a76022c01880fd1b3657e46f1877b1ba61e1c6ea81e501be37a4203825d22c6102c6ef84d90f1502a63bd8dd30f0e37540f285252bf2378c2918de91bc2101c1238039009e010c2d985b1015234ec045803101fa366c0a19522815337540258db71bd237842038dd3048e00e42d8808901521d243ab8317aaea0f5a054cdb701123754afc8de3029e050c6ec8d9b09aa10e48ba82fb062e02a41408dda8a4b37a46f084071afa149469d80d310ca36a40a381491bb25d1c6f14da98ef6374c3c38dd503ca37a412380390f0e548c6ea48659bc2149469d80d31afa37a4203877b1ba6091c01c804f0086183c30b86070eba1a0cb3882a110ca36a494b8d9b027a16c468488509b53219469d8d7d1b6e540c3ac8da90e9914966be85251b5305247204525809e16c42d98043011600c40778d7d1bc237a43bd8dd3048e149406c8dd70f0e37540f28d031ca6045c3b28753256236a2729c2fb2d721eea681cdd30f0e37540f280ef1afa1ab4357810f030e50dc6ed876527b114962d883d71bd21dec6e98247007237842038e5323aa1fb43a687cf08721164afc8de51afa101c2d78de30b2a130c24c8d030a49394e0268da89c8357e46f14e339bb237a43718e328ef737a43bd8dd9049a531c6f084070b6616c4afc8de3029e1b8c71993af12d234ec13c83d70b9e034c21c8ddf009a2142719c60f0c0e1d743418aa48ef737a4a638de10b6616c412c890529ce084417d83151afa57e46f181491c6653bc01b8279080e185c3038d3b0546034ca0193eb0ef63752719c61525de13526fbc26122c52ca62d78b2929e9377630786070b5e17bc49086849b870e2c1084da98b9e377a05ec007298e001c05e8da78c1e18545f24d898b9e39826b4c5b109860f5c737843908b2562c6a54d47827a5cb2670c5af19c1342e1fd95d499c319ec88b485d866e13423f5ce7709b236ba2e2d66122e113562d883d686c71afc3159484858b0d8c16284d509ae36a2162ce6309b636b2094c1532515018e02881050b89001e0038d890b5e04a442e84d31a16395c6b4815101fa13ec729804d07f633840c2819d0322066c6e18e411bba351c0a68035019e018ca8281310eb21fac3a6800d0b36395472f82c51c66539c19b9147247133860038d891ad203f40a8885d1a16396c01f8e5926ca33826b4c85d1a16396c30a86070d36369c6b48df71cb2397438f8c43298a116a72ecd0b1ad239640038d8910ba396c6fb85291bba060c0d68dc29cb71a843568e1f80a201542834d0b90ba04a42758da71a16217409484eb1b4e35a472c80071b12185435681791a1b15442944cf793c25c444ec45298c2a181c34d852899c300fc3039191024625f42288c42994f33846868ca70aae33da706c5850e6d206640c832290bb001c6c4954f1b4e35a442e91e902f2342a42ec0071b12553c6d38d691cb21854303869b10ba3774294c18d031e14a242ec0071b12553c42e8da69ad3001c6b48d889bef001c6c4803f26ca35a60c88d0b90ba3772294c4630a51337e027933e953719f4a134a838832505244bc4190a5d21760038d89035a06d46e185231ad120662d78d0a8ee703f48c845f381fa549a168c6770bdd04a672d81291cb217cc6e185350c2a1ab42a580071b12181c2d9869b05a2080c228871f042a063c6fb8ddd0b1a2062168c6150c0e04a43b984631cb21ab4168481999be2c1c0ff8a008ee7396c0948e590be6370c29a86150d5a152c0038d890c2e1abc0c681991bba0dbc2c68bee8be7001c6c485f30302351a2f9c0071b12185435681290a963964303869b013e118c0c185298e3e310a291c04f284908062d785b1150504a672d80071b1204a40038d89030a06cc6e1412983223772031c279050209fc6fb89691c3d003628f97090a45001e00380631c66044412482451c3e0d5c6fb40078a5239540318e33028e001c6d380f10252351c10081170ed600343c080d90ee6387c706932128f508060318e330b660bec18383051bee390414c82148253001c6d380f1009214a472a80631c66051c08880370b66034c006811705f60c1c6fb83572972085470f8e5d112e2172006c0f1009239540318e33028e00dc2d785b10eca1dac3b891d507ea0fe472983f309a604a2003c5291caa018c7198147006e01442f980070ed6003440c8d69008e1d243ab877d22c237dc183952b022e370c0778011040217146a3958b05022a6c9ed8e408b8b16cc2d8803d0b8945862948e55001a00dc2f980631c66051c40c8d69008e1d243ab80070ed6014408886af0b6616c434d804122c20bec196811701de03cc0188dc3011a351c9f7958aa2c3018c08883571c3e011c7198147006e16cca5c82151cba217613c9160903314a472a800d000e1dac2f9805100c638cc0a380370b66206470f885d1bee010494b8dc301e6045c17d830522da52e410a8e411c1a397413c829927d6351c3ab879a90bb001c3b588191c3e14a472a800d0be601440318e33028e00dc183952b022e370c0028011252e1d2401e877d1a8e09f4100481980a2018c719814702220d5c6fb83072a56045c6e180ef252e) (ReplayFast.packedGroup 6 0x4ebc06486a10b5e142c18b88950f6635ec6c98d7f1b02362c2dc85c309b6332a44acdaf03723a023d9c05d00c2001c26381190eca1dac3db87b3112a320c64f856107a1225600383bf248e545c6f743179b6606e418b4523800e0efc92385c31bdd1356216849908e2135429181b31b9d148e216847108de13540d987870c2e1abc2d78dbb1b8a170c1b88b4489ab06c46e6449988363382216c0d528a236a406b8e23085a06e42388e28885b368403184711b7a06cc71444098472092c12682470a46386a18bcd7508e23a22168c5af05a10c562d982390486084c6ff41e19ad639e46b941dfa70e557a054c3fd23a9001e00395f9000e59fc003842d1e5e02a40ea85af0b660c5c0ef8239081239ec0f0824b048224141088e251c260c5410193af0462126407c873d22a51026003842d0b6253bc20444598b66381c9d792388813077c2048241062e02a422c80a903be102412383170472092c2918007085a3cbc0ea85af0b6608c442e84d522a6166c6fd82112542080c07c873c8a47185c30385b31be252fc48244d58b5e16cc11880a9093206dc6ce44998b66084495080f91031116622c81b71b3d116642e8e0710ba48e495083991c1510260ef831701521024482831507323932204c0a92472134419b81b71b65078673d82471bf9077e18b8007085a3cbc20480a9008616c40f08e6d1cf6035c0ef845929de539c8b883d71a9a061403e8083087237240d6955f1b5a1d7c3b987ad033a4ffc24c865b0cba0b7c712445983c2362473181df0152001c2168f2f1cda035c73d84090b6254246c7803728221f3c6d341df800e173c18b834d0a4622540f08d4d0152001c2168f2f1cda035c20485c509aa10e48b884591b92077caaf4459800e10b4797840903c2148c6a68317069a22542e284d5087202a473680d70b66020c0c295090e921d5c0558279042237f4140818b29f507860548cd103c202a46688317000e10b479784091b1217140a685b1165a00dc3a480670eae1d9c3d083d7000e10b47978d890152166c730843908b2352c052800b001e50e428783dc965b02a4668859b062e001c2168f2f081236242e2814d069a16c4a7783d7165a22546a584391a1356543a44cd1800e16c4684842d000e3cbc20483171b121714054814d069a001c79780430b6245c41eb806f08b253cc44a874900ce1d5c3d684931cc2352caaf8dc7014a562c89f8d6d09b24a5c6d54895806e00e401a8e411a691716432885d2991148e003842d0b6253ba18bc007085a16c429183170b8a53bc6a9478b81e61d3a2e2c007085a148c18b80a91e5e16c41eb84591a9a352c6a186e30b360c8a291c6a10c2e1abc30385af0b6608e42e2824b049a091c1208e1b1be63824109821125420d5c02987870a46543a2e2c2390b5e16cc71e8249047e09147158e171c06014c119878704264a841ab93210a4706149754317862e02a444a8007085a3cbc20485231cf639cc71e80a9019e00d400385b122e20f5c2e7807d010610e4734804d1a1621443e7893d04f2126432d82de8a47001c2168f2f0a4638dc18b80a9019e00d444a84090b9e38d402694110f9e16c48b883d700fa020c21c8851093209e4163865b05be386a291c3170152033c01a8895000e16c42e2878b1b1e0f5c2e784391cc650443ac8522965b36340c28dc68b8b0c5c0548895000e10b479784090b9e1e2c2e28e62862f02a444a8007085a3cbc20494e5165a538418b8e390b8a173c73145c5849a02a40678035000e0134a088759006a1d243b385b30b6245c41eb808308720294428800b04f2045c10894d6862f02a4003842d1e5e539459694e1019e00d435088950812010c35685af0b3638dc371824d062e3624730804d28221d243ac87671c66143c6b491711ada01bc04192970b8a141c7088cd09c67183c30a94051b56014494b84809b13173c00343178152001c2168f2f019e533c6c48089006a16c4a088759062d2cb605480cf006a2254003842d1e5e16c41eb85cf08720614a678089014a1d6459694111cc6166c7304b2d9c6609345964523814a562c0448d6f0a463722720cd3d29ce350a719c24d048e38dca738dfa8ee701443b94e0f880a124c908851e885b001c2d89539000e531c2164da981aa033c6a04da7aaf60f5a432c04d0096383a216c42d015252ec19147eb8fd6399226ac4d5000d10b6054842d069a52ec2d7912d2bde323c64686b925c910b62168864912b05340a58e3890cb369c003477b81ae22523aec6150c1e1202216c0a9000e010c30a85b3009e173c8b880830eba13549778211085a4a5c30b86af06e21deca5d85af10ca2f64594cc8f0bba3232432d4bb22591dfe19180b115e51dee2048e7b1d0638f46e78e691ce636547018959009a035c01b84c3048a046a216c04f000e010c30384d5085a4644357917125961ab40878187274602a23aec0070152185430385b107ae11840cc93a28b8b1a8435785af0b665432292ce7b2a2639a2205c67d0e7902f62d794f51652288c2f18b26815302a42e28006815302f400385b11aba54e4a638de90ef6374c1238039009e010c2d785b31bc2101c29295f91bc602a46eb875d1c660364205877f2bba366c07e9191011659c44328253276921966ea93b105f645d2205c0d90a4636dc3ac87cf10ca102c6f248658b62))) (q (ReplayFast.packedGroup 6 0x64c99b855103c20334065821d083208149d7849909aa452420781c11b95103e00383bf0b5e329c621843912fa464402a923100aa001c07884c7282e224472183091bf108160e08dbc83c31ab430a81950aa2001c99b82c500ba355c6b88d5b01e2131c6218439282e07140f042018142001c30b86af0b661a6c10293af00be103c242819322920dbc1008d6f1aae359c6af84c506122b22100c6af0142081402f840f090a064c3568615032a154434d85b3275e452499b8007019a087424c82011cf6363c6fe8e471cee16e418494c2843b07046e342018b6602849d78007013e53141008499043a36446bf94db1b2a1304ac9421d800e0efc262821d1cd2390c6fc924729fd087607884d904391216045842d917a36da207c5b3275e001c1df869b01161abc0bd81871bc635f46e98d5d1bb60cc426283dd8612033457a8de109324c7a02fc5b301424ebc045805d00be1ab435782c5021e05ec68142058d5a1a6c050809f01161abc30382051bae378c6be80cb01b203c46ae8de108de0b14a628ddf021e05b426c8189030e1c7c10e42058142185435686af032a05ec99b8551021e0b14102840f1ade13641ee440f89a603340658e231c4a080426c8e20840b018420783dd019a032c71194c504090f766b18d6b07ba3352207c6ad0142027c03086a107b6141c10280cb1aae03c46b780d904390b1601e85b30b62337a10ec05d00c2001c262941718ea48942908c7d18e6156431686b90e02463cb4e4205800e0efc7128d83241a389c078922518fa156c63940a18116017400383bf0c2e181c10280d1085a1214a628201043a38846eb8da11c4a13641628191032e360c90682a301e2505c05089e4858b001c1df86150c0e118c2078e26843b0b1410280c70116031410e8787228a357210ec2c5090a126421694c50402022c02e806100be031400384db228a378c6ea909f1bbe0eb426c83e10eee1efc008821c89b70b1404580c5228a366a162c485093210b4a628201040a031c04585af264251ec26d82c51b5a36cc6d193cb09dd136e29a8dd8858b4c84a3d84990d3653141008607058a136c29194c10816063c0c8871e8a4716bc5cf8ba716fe148c29245358b5e378c6f4909f09df1b8c5d342c592d2080c990947b0932531410085af081653045d38b7f278e136416284711ad5136e00385af0a6a2a7427793c709b639ea29ac6af0d360cbc2d78b6916d62acc291895889df001c262970929b62dfa242c42d040a0344069808b018a001c357869b1bc2388c73691451c6e4c840f181591b1a0d5c19784c5090a37ea216c42d040a034c04582951bc1136e2dc8b9a885b0314a10842c852b058414a442d840a0344063808b1aba375c238846f011612643c3909f1bd2377c0278d9b0832031400383bf0d421ab42d78de70a16136c66589252996481c12b835702ba467a207c4410982309a1eed4c5040108160458d3b000e0efc30a86ad040a06440bc8d0d1a9d08161028d4907ba354420782010859103e1028d4907ba35442078d36885b11e46a580cd1a65103e0458d3b000e0efc30a86070d36103c69c817f02fa118c6a7871f2256310a207c1c108f234ca1eec2051a9234dc0458d3b00c2031435086ad0aea0f74a10850487bb34d40788007077e1a8435786a70b5e16c434d956924ca354c207852b1a9a135c1ee42059a6e074410243178e4e0af2102c205011634ec18b8d4b01b235042168d35000e0efc357869b02be05841ab8d43264214ac69e832f090b0c1c559442d81160a5469d43179aa20c5c2388d3287bb31dc2904317840a34dc0458d3b018a03340658d4b1a820c5c0f184991aa634d4357869b02be0584a6283571a860cbc6a695911a790c5e0668d4b011634ec26984d91a9a058444b4295818a078a102c08b1a7603140edc15903c5022e06780c9011653cc69981db1a6e11c40dc8d5083b7033c045842d29e612646a980c91a661e1c69f846f1a92170c102804f252e076a102c0070b5e01044a885b91a79076e067808b1a72022c06780c91a6653cc23881b31aa1022e06b808b085a001c3bd83bf052a0e64722408b8192022c18b842d0b664ebc6af803d0c1e185424381db2a7600f404585b3085a4ebc0648d5f062e076c0288d6b000e12646ba85b900c20314357869b1ade0f741028d6104a221740428d6502a212146ab4205800e0eb42dc95170f721df43bc8205079e0bec26291751aad0f7601e808b0b6610b49d780c91abe0c5c0ed80631ad612646ba86170d5e16bc24f83dd10ba1fbc6b0836f0b862d121eec0c9011635bc003842d093235d42d993af1abe16e4357869b1aca206424285971aae066c6b841db819235ac003842d093235d42dc86a10d5a35641ee84191ade141c26c81db19810f760648d59000e0eb421684991aea16e403080c50b5e13bc6b794c509b20f7466589230f72170c3bc8d61079e51ec12884c5264202140ad8d5689df0324003842d00be031426a8d612a2e170c3df878527e51356029947b240e4c8218bc007085a1264064808b1aea16cc9d78d5f0b720804206846d062e243433e8d76862f35cc0038d7122560c5c03184ef1ab635bc29a84c119050c5e6b981b91ab1022e2378607085a13540c3869b03121c7c003804f06c21ab430a84710a96018c01e808b232203bc3c384990b66) (q (ReplayFast.packedGroup 6 0x223428b832521c23d5c7628f1b06a60d541e380c729e11cb600c872d10ae21ec2428017007a010442dd06d1d660a048184857802e581c453472d802e00f4020829d090a01cc03a84d510ce0d9c42d83511122426a242c017114e0064038803d008201d439882dd053a215c4538731002e1354020801900e201d416e887b090a255cace889c890b005c03a88a700ee1cc42fc801900e20b7426a887b090a01cc1b396550e59121601e8041205e3ac4140906a802f0e3c00b442b91fa251a00dc01910f6215a00bc389002e218403b80750bea01cc1b388c7119622245a283511159005e1c488a7003201cc0388017002a193c24287310e26030c0f1801b114e01c403b842b0b0610c42538482890b0e24039807103c601d41b388c1119622241a88484915b177485e4861871201cc03b87130a622182455c6c726a9229e00c8882914718dc3248680913303d489a4895807e010418183051e75224601f8041206e0c247a5486180ea01cc1b3803f0086232c4448287117d217e1e490e08fdf0e14b3247bfa9aa201a3d9c55f0d8218c494c88068f0b3cd47a8859b1ea5119613884648efb01246a3477787021352215c63d007a010c215856b08c51cb644985e311311ba602492948dc707fcb9f454ba7520bc48df822d0dba20fa29ec27f205914d68fa928e8a4718c494e44d589aa585a242c1dd1fd911be7e183091fbd006e0bb96ae8033006400d88d2864b01cc01f804300ee3d2c85184c50a6242ca143c3511e1d006e00c88bf0032006c0398017002a01dc143817708de04c429888fd2e12160c192807300e222b42bd81e3175911be00b80152bea05da192c6d727c1006e00c801b26be229a00dc0190036232a143c0191195006e00c801b114e22fc03980770e6248f403880752cc611bc1929423119a23f435d8565050e1212192d663281a443c116867906491216996933d10bd0a1e47e85652e121aec424884d0fa61d0c2cf81d5090a0ba4143834d2d5e590c37485730d9e16044924485807e00f41c981a0803700644648019117e02c403a80770bf2006445f801b109249f4410880100e601dc2988517007e010c29185e31eaa437c7dc84c721fe14d401e8ec30082410c01f8f5500e601d439e83650e2642c4b0b848521a20c1c140885a8a6b00f47618089007e3d5407980412086010c86f807300e201d403b846f0b3e16740a295610eb21da408b952b05f60d9c85845238dee22cca0685230c4e18a4470886112b6080ca1e45238a2e00f4020895b12a2240c2ef864504ce18fcb588660803701cc03b8531117e1f4c291801b0a6a178c45945358a2e01cc038807500ee17e40f181dd2029148e36785df2301006e5a2807500ee17e4a0640198a46006429a88aa8033148c29a8019071222dc00c85230cae09c400d8a150b06148c00c801b271e09c432b8a150aea0dc4357838906e614d43bd912d27ce210c40294730ae618e4a078421223622ba00dc389070a0dcc29a865704e21bec039807100ea01dc0b38173003647dc39691f9228215d435082bf2c8e11dc15886210dc5006e0b3807500e6195c1388071003601dc45784ad0abe4d84421880526a614f42ba842126a21e2436b914107e6591c23e867d05bd0066291853504e246d41b691c1105a1a940b381730aea006437e8777225a152c315863310c11dee37e873c8eef48f439e4019803248f4242873c803322dc32b8071003201d403b873105be17e415d82b708f2174411946e3a25a22dc2a5ccc3115d14d636c82f12b4e01cc00b807507020d9c1a2921d0265148e0398075122e25cc45c93a92b4e4dec4d9838102e625ec39b88a306ce24e42af835121711486362928089df5c2460444db8dbe03d417484e288df11bc04284db0aea598c4a6857b125a44a4b31817311a5136e237808509b615d4b3185791299136e2ba96631271135607a82e9198d1216133863f2a0d11be2ba804f00aa44e4216c053009e187430882be881f30749fa952a87bb0bd408742c58bb2081210ec1dd261508169b48b44840315d494d40a18c5a528a02ec08b000e1ab435785b30d36028402e8d9b032a06340bd81931b5e35ec0878da5098e0b146ac80cb040236846d993af1b3a45242dc94fe8403017406680cb1b5612646d0405f800e0efc551405d8142022c00383bf0c2a1ab430b86af0c0e1a6c02f818d0302066c0cc8de50e3e15441b7805d1bc2116c066843b1aba0b1408f8bc91bb60ddc0f0cae10abe2b7202ec08b0142017c0c6805d030236dc45e818d09321abc0c0861703320dbc2d7878708de427c5a2405d8142017c0c0808b031a36dc07b86af0c2e06641b786ad0c2a066c2a886070d361c7c6f2805d00c2001c35085af0b66375c06580d91aba3784162846f023e377c1d681e109820804a73916d042a52e41a3918b1a3e2ea45cd8b590eed0806303869b0e3e379430b829f1ba621ac4f841e18c2e181c0f0829f1ba621ac4df41e18d421abc2d794e722da52e41a3909f16d5017e050808b00ba018400381e102f6061c0c48d7d1bca03c426381190eca1edc02f8dd7019603646ae8de108de11c46ef95511bcd017e0458ddb1afa028400383bf0d5e16cc34d93af00be374c19883dd1ab90786050808b0d5a1abc08782c5085a1ab4357810f0402028401e805d018a18542d9869b032a) (ReplayFast.packedGroup 6 0x97412c829c9b3718dc32487310cfd364e6c0832b05da08ba6c6c0f1244d362e1b7943b0d5e0be46ac4a8f8ade4c5a280c4b3225215fc2808a8e9b1355740994d83aac210f4a164d5f82e6357a6c0c2e906551d4612b832a85ff169c18482ff0ea216fa088c111069a0cb22f6c24f2d29023e04780ba844b08942f695ae9ad7106c2534d5b8dba1944b51926707e24da411582550a021aa4668843325e6121c20d80e12ada0252280d36924ce095411583f10dba1944b518d5b0a025c1c097815718ee35ac24345cb8b96450a6bfc571016a50ca6bdd049207e170c8114d779d2e3b1426c8ec09ae70ddc3844d7185f231da15cc2b92bad35be256968a9adb0ddc563479b81a208f43b9d2210f35001600287729ad700148cf4d69800a56da6b2c00523a5358e002936498a300146284d61800a3b9a6afc0052c5d357600292f89ab70014bb54825800a20926acc0052371355e002919a9a9b00149ba4d47800a580a21ac0050869350e00296d29187001446140b7800a02da69fc0052b750b9e00282e69a6f0014b25454d800a1532699c0052be1347e00292169a1b0014ae14d0b800a481a19ec00506793426002913a9a070014a4a4ce1800a512266fc00523393356002937c99a700149a14619800a1862668c00524bd332e0029260998f001492b4cc1800a498a655c00524b5327e0029196904700144114c93800a444a2a3c0050a8d31de00291a698eb00148cc4c1d800a4642417c005105d306e0029158981300148a84031800a00c2042c00501092ea6002863b2891299675f827d20791aae37b8a6485ef001435582f905ee09ac8dc4ba78d5a1a8c354869d2dd12dae32b864f04612d660f593ae965b47fc0e681bb1eed123e313848e93171bcc4c5485582be2152469c04d1a151bc617591dc89231ac466940398072124235fc6bf0de105d630d88d2813302640ba4077809a01da164c55905912a7637d91e4953716cc6554a8f8afe306a50ac6bb267525ee362972e92e718b4a35495b8c5a596a4acc0f52295002609e800892af0fdcab540438866010a020c0f5008125461bc911891471cc445147e38b621f8a4a6c4b52ddd251e2c18a8e85eb0bd4b5e494381ea4daa49cc0f5264524b607a930c924b03d4a25491781ea518a195c0f506550cc607a8330865b03d419646cd81ea1b32481c581192523f607a94b68d331a6434d869d0d2e0c42470c6cf29191bc6378933091a7183496148cd8c9656d2423c0f5108d232e07a914891935c24b8d48c78d7240ea460c6bd128522fe1cd967a917300ecaa0401981ea51da004c0f1022d000e21e80090eb20294001800f003122de1da95389167546ca5948af81ea45b2456c3372569229e453901f03a63bda453c1bf03763c8244ecff7073a426a44ac34b06860424b134893800a05cca4a962e9123001430b96b4911b0e0cad348899112156c2ab8912911323e42b28936910701ac02a805100de1a5c34e957890ff06ec0e68f6c90fb131c078813d282d21ee34b869d0a0d21e6035806903c521d62ca900a90e3155c48d4867900e51bc89e4175800a09d40ba4861a39e492c12f849d0c96109c23e9615082225aa207d1cf2496097c24e86390c96109c942845b01ca0efc003918d2d820b5a0f2c1e5081d215e23d84770c3d0cbe07a832e90ab4f0c0f1485381ea45d23f7c0dd22891dde0aa951b280204c409b84fd287d1cb623d95b08dcf0014aac42b181be4aec21382b080ef0ff403b45e7806a34222f2c5b9098a2bd22ddc3ff0076035c0a5874889ab00d4063873e890b4dc42c3442b809a1464287955a86ab0d049ae834486a7001489d867b0be10c9635b86c323450c2e20c8a9a85bb1b4428994828593122c9478577100a1ff4b864273a81a593204ec0050d5647ec8e34097873e0e6c7f6407780724e4a03ac0f505de0cc2039d709225a143c5f4407182fe05f40a98105026204a4a5480932b4e44ac0bb404384e6030404e4041870644d201fc105069500f631f829d054607b41094033800a0144914401b8d82157c94c963c803300ec21e83ff25910016002801910e900163bb8004802b187422f4005802a0b04002801900361fbc43a4017860e0ea200ac07500e60d9c00a801900e2001416e801710fa0d4439e9062800b001400ac01910e1001600c8883003201d40398367064a21f41bb86c30cb601d403b835106a618ac924884b1092213c91787950fa61d1401f85d90bea1b9c9b396230b761bbc34886d103fa10041868149098a47dc33c8677000a0ea400c807300e200cc00a80c303c63bac04b8047059100160a48033000a00f40198ea91d6e03542cd88550269001606792c1000600140519387287100fe1a8835306ee492442487d30f2a212c91786c3003201cc038803f007a00cc00a80410086030c0f18fe1061640d475c90a11e923c2c9b386ef03fa011c20092c086170d4401f803d0066010c2f385e5061644947a18eb51e0e05140678047010e488a185c5e50bce0d4401f80410b720c2c79c8ef91d1e1a441728145008e4474b84874e86a7006443c4325802e006443f4017864a01d400b84d500e60d9c242803f0082491444a8890864b1bd400c807100ea1cb416e8637002e229c74c82030c92121404a842b00e601dc29884d506ce09e401f803d0066010c449889d10a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187492a88589e6b3d2482f839f1fd11bb63768f3a83cb3e947f48f351f9607947e642ed82e6161a11bd45b046e0bb4195499f84ae267a7b8c4332b4118a6311862910c5267e4cf82169ec33dc47ca81b303723d827b8cfa31ee2071480c4f9b9f363e9c7bb81c5203d3e6e80a81ad03663e6a7fccea10882400279dd4eb18b93ab68448f3b1d593bd67fc901a9d9f06f40dc8edc9d833b0477a41cf9eee407c0e78ef68ccb3b3c33250238846006a80acf6503723efa79dd0672056283c83745c78b8e3fda771cee31e75402e68683309edf06dc7bf4f3d8192033c7494ad395a6403a79bc4272bad3b8e7b78f3d06063cda6ccc69b0d5e1ab466048bd917a366276aced51ebe07347714ed5838e070c76a4ff9874a435a7f0cf1711da156449b4a0b8ab2282a78bc8df129615844994ecd9d9a3c5a7ddcfbb1f4e070c7bb4fbb836206dc7b24c6588ee31927d0d08b1e82131c8384f019e023e8477281b51ec93e860d781ad1db93e567dd81ad1f293db632d873c9b4f156c6d34ef39ee207347794f1f8b5a1ffa76dcf6d03863e82760cec11e3e3b6a046c08d0175005630680149f8715042b94fb99f32066c22f41f1a28607c41974f998c0e185422d4f8f87363f427c2c6070c2a118a4cfc32d133e0ca2237c6af0d5a11ba417c269105d3df6686832c9edf3cec184830520493c7e0dc8f1e9ecf0e7c82e4f5981b61fea5b5c1eb16d537667fc8dd914ca35f212fc25f1c413d5e21396189eab09440f84f518c0e185c1524297a2da0d1a145c28b052e187a7a5c6070c2e0a8a62cc60b26051bbe30295d28ddb178c2ef8c588d171bb434586ee9e930e6c1ce8fd89e8707b410a431daa960c740bb4f3f98ee120279dd02720b20c1c79f4d4b9ce637ec5078d4a83c30784575429b8536562279cc65b2e66178c58f4f2fa9163ca61ce839921251e2e0a2878a983b009c60e4e2b842607bc79443f387e65d8a014c0292cb937c698f967110c53506003829d1a8238747158a0f1be13ba6b4083229d97109c24047fb9d961fea60ec02b02ed11be0878c1c8303061c0c0846e9dbf0a6c146820718ee187a43fc87f1da9395e32a848308fe10bc1f947fb9cae3b7c0e68f5a88df11bc3fd4ecf9d9e3ba40de8f7c9d8702cc04243d1880616e41e88ec2801f00ec3a687590882552400792c89e5b57140184f298b661aca793c27b10c511be2378305060e3f123fdc7fb1e5a0c0c7944ef181ba3bc21e8c3d10eb13b3e0db8ece9433164c2cd90808dff1bfc50c43d18f620f42716ce2f1c5a1aca710c04f1c413c8618e80ba9d97395c0dd81b71d953c5e7ee906d0746418a785c25704ba0ca2777c87f1ddd3c067d38ef703823dda774c1b503723c02569cf17036a3e3a333c66715a641fa333c59b0b2e41da08ec25704ba0cba03bc11d00ee1daa332cee91ece073c7ec45fb8cce17ec3324f07a0c60e747ee4ef9858e2622766c2c11d993b9e7c38fb103823c32766d259074a0e847f64d338dee193cae28d329d77051475d45f78bee33940424ec5874a432275ec0531d793b0e13e80aa940709f45014e55810e3952760c1bd036a3e6275ecd0d006207ac1984e95836a3a5275dc149027a3dba75cc13f029a3c9a42cc2c710b13ade2d986af04220cba054c04d015116ee3b385ba9d6b18e4ba14eb182ae14ba754c4d9124d3a9e0b095629d4b10e42b94e9988764ff274bc3ff2add360e1ff8d829d1f02246c1c3ad1b05117e303861508bd39867f48fd907423fd2189c0f506261aca72fc2911f09397672e8e5f049608f48284e5f9cba412c12090609cbb08fc126824920990d261a480ba974f13d45d340b785e202da72cc6db0a0d395e0e381b103863b3272ad757014529960a3874e80070ffc001485b90b63a9c5324e538caa16146624e458daa202a721c2c7130d390607a85af0dba518204ec6af013938de2af96ad22ee4a4a71ac653268138ce12b828f05bd172601280c2852707ac2e48053082e457c1498c752a8538a6a1f9496807f4ea417886d906860d2c01f823382aa36220f8c1f1046538962b18f588e2f181c38b4e23941a15dc4ff4e2181be0212709c9c7199215f46744e119fda42cc2cd90aa9bf3109c32884809bdf0144029834084ab014c12a8084943f1b148998f44943b2c7458985771609286e36286c9164914f675e853d04f60a04757453d8a7a3a9250cd42f21f5283e1408a038b72218a4f5c27d1d75271e2bd8579197d1bfe2c9859121e91a3618485e4859f183430282ce8bd316e420185e88bfb17f434686ff0a6d267e176821090c7287c50789eb1436271c4318825133e280a4f5ca1d1432280c0ee8579143652744f5489391264c626afc4b30d5528664e388630b06357a4fcc0f5070631524edc5a1108a1c1a4cfc99f095a27aa4cfc1dd0af228644ed8def2aba27e4368851325ce2004b3687d3223a267a6f7c55713d528662bc8559251a077440287fd25ce16844fc848b0b0a1b5c19f8a189bcf05fc7ee4ddf87da0ef26eac6bb21c53736b8486d29b9344dc9384dc791ea25bc245894e9b8b189c24586668f9312b421183c927125da46de88110b1e1f242224dbd879249fc9c44dbb89ce149a6d6c081264936ae12d8261065d36a6313848b2e4d369e3189465251d36962bc92729b474f7459186c9193936861da83d49b3b) (ReplayFast.packedGroup 6 0x417a862c40307ee43a27b1c1b1036e06fc7b14d6b81da19ec6b550c38c1a184c341500fa03e163c8074e5f9cbe0a4401395e69f1f144c2878c329ebf3e9c0e38ef69de7071c7cf4e95a1be3e3c7ef4e91836206dc7af439d87320e7484a482f88f6037c3398c6481cb1be4218882f2161023e072828b011d121e74f8e951d210f5e2438ef281070f641eb80832a3d4196148899ea07f23246434ea388ae00f24f5cea3207227ac8324fa5a2023e5c26c90ec9ee73e940e18f72a053127c25091629faf42042cb8fd899ef421c83f85911fad282eb888a0b19ed199e33393bb1fa616547ea501980fa5cea755c0f528c13a8e7518eab050240a2751c27f04f63a8a76bc1b703763b5a4e4c9c92e5632ca046c0e701193fce7f985170a1e29f27f9ca730a2629a27bbc413081a0ef24e3c633207d05c60b88d65138e42f2509cf9d1885271e0b8869b0c0e1c7c5098007077e3ad40b8869b0c0e1c7c4e38c43222d284e39c8874938f358c0b848759d0a39f42cb8dea82e348ac0b889c70b0e0774226901285cf0b9c43a41719aba05c2302c50f22210aa68618f7682e30aa40b885870e76401a158d0e31fe505c615882a9069218f431f860d0c0a1bd462a873b0d3a03d48048171142520fe1d08fd486931cec38e41719b5a05c40b68123069206aa154cbed0552161c4e381dd2026144c2c5c50f17b1113618c844d18fd0aa65f682b118aa1a7450986370d3e1a5c0ee82a9089b144c2878cb085533fc41cb8a5d1faa2d348f382a9107d0ac61588d5d180e0ac46ae858b0e72406422681dd203643141bc8565137d43160ee901717b6143c5f5444d8b161ce4158844d250e401c80484710aca159c5dc80b90356553c596444d8e724a1c37c844d287a296a226c7392012401c2368dad089a077495e8c3f0ac631f280cd0fb21ad1136aa7844ca01343448755007a00e43922c5c2b11aba162c6034ff3a19a3fcc2c890d49eef43347f9859b2189162e2c58737250d21d643a90f70b22164c8784875a02240642c790088b170ac46ae887485cf162c17348759eee21d2871d1352249401625284a301093dde39b90e321a21274250846d03ba331caa790171eee401426c8beb0ace2eea308c66b0c21430e89985970b32430a871c2b11aba438a2f4c2470bd143e61348030a1ef43dc2cd90fca1cb406c8808591220d438e15886f90862514c52e50df872e0e547e750d1a1ca405c2ca900e90eb1cdc80342e785ce21d4809506f8df24722803d119226d162e2c4858d0b16401a173c5970b3243ca158c2b105ce1ce470990de85cf0ac487c82e7056241bc871858721a1438e79d83791a2d434639b9106a0df444c31d82f726210b9e15890e3138e0ac42c382e68c2319c417642e785ce441a176c0e7011d0b9e87e90190b360e9487b867d210d0ac615891390e724342158d11305ce1ce4837861118861bec8d580b90c8206ac0d382ed2a9e0ac40e742e79886444c88d906f05ce18461bc89f085cf1bec8d5826b22761844173912d06ee2bca89dd4a725dd41be837911ba23615942ad8c8aa23744e488d87390b0e44da89cc7372226103c6215137a03e165c8815113a17a444c88b511ba2363372889d113217a2fe42ab8bdaa26b16242c68ff0a2673fc42ca8feea24b3fd42cb90cea23715dc68051198b12163480b5113a17a444c88bc737203644042c890dea1c743347f9859121c5444e2ad8565179d43ee86985971fed43e670990e38b0e4352870cbef0abe2f4286fc587220d4346709858721b142f619180b117a13de63358f78a16318ec8d450a18c161844342509390325afa82ec64b093a41749254f67860e09f44ca48bf917e3d9c7f35089a112321c2ac8c32a113155c2b18c4aa0ef52f462e4ddd8c1e181c6ee867e9f3b001c1df80b91f093e360b191e09ef319c430f434981ce0d22796cf8d1f3a170c7bc4ed9983a00a40828f2c9d5f107420c8682890f06dc0dd8ed881ab192c24340cf81aa033c7575071800e100c1fb8e68a0df44b464a506b920224fc1e488dea0c315bc6b1505dab66120282cc04f00aa11fa828c22b0061413618e8f00a0970b4c16a8084962f2c5c42645fd8e0e17f438250498d862bca675c44f0d09311e62383c919d5410e31c96c6a07f18ac4314f059e0a15ca214c42908c140ee2138646a06b196c818c5f12a8e45f4298445d8d3e03d4af9442988521172817d0f9205e403c2c690faa05f162c2cc901ea05b17c4b7e9384a057191c2b95027a6121c1a7b2cf650386071c76e4f659dca07347b25025864602c461550158f6e0f827e6d15f071645b27e5c4272ec53b3e38b8a1f1d09073e0e78ecf2ea53bb67cb81cd1e393b4e6a68344943f358c62142f78d5e0bda001c0d300052256358889490b33b4c77642378582216211ac235046d13562ae8a1e808f011c26a4fa38db24e62729c42f1ca53ae60a28eb8902b192c40a48918d5e22425b5c24f16d52536217894c9f2b189cb47411b806e046a783c6b927a1179e06785e689df1aec27748c38df2230a69fc6f91a7d0b9e32082e68367441c80d81b31f792a0678e901b035e3ef253aca8114da29d42ad8a6a8e2f1a6c38b4a91911224044a5855f1265025e04b8f0695032a042ab8565150d2a06540855f1521077e06981de9e9318740f98c769e77388c50b48598c22)) (q (ReplayFast.packedGroup 6 0x37841964d679bb637040d78d669bbb02046ee85f08477001c1df8aa30475391e7b582d900fa37720decde91d1206f46ba4e1d88be001c1df85af2cea385c72686ed18b52f562d78bd48477001c73a8d550476000a46ecf171fc2487c2b388dc9c03396c02a8051000e236c83590d10fd5361e0038e172986361a6faca0f1c95354614f8e469a8b392471d83a11c4d1e46357832d0f22117c00383bf1c3a361c6fa8d452cea3d9c718468d800e1abc2d993af031a232c6ff868d1b21283e0038e891aa2283c700516788be15ca8acc6170c0e0a8497488629b1f363c0034e17800e37d42dc8e4c9c13385c12682411c11385e71e823f1c2d179e0038e4d1a8a370420185e698d34e8c63440af815e062423751399aca273a702cf51000e393c7468d55141e3812793ce4f1b2e0c247024e47939e393a715c6170c0e0a7c00383bf1c92389c7418dff25b23c9a58acd41139e14aa571c00715e62c545714d3d84f609fc69e4e1b8b6616c42b9833d0341370e35086ad0d4e16cc34d8dc31c55382e0ee8c909bb3001c1df80f30f1637626e8c145029636122ddc0071bd639d47028d971ba238fc12285bb2a5537ee30b86070542001c1df91389ba737ac6cb878b1ba136de21e8d529a3b38ec1d18e488f0308fc11e8e1a899b0ffc003803b01165384a678c9901e6045c3b587670f0213341228d1c899b13343a4411b9bc635f46db9167111e046a435cdd3263e21ac4314db99a8214ac1d28d348f37097433e963a84fb001c01d8e471b8239b46a28df51c3a382c200827d00961e6a6a4d4e51a73283c64c4d359ea245640034c999bfa166c6fd4a039d06165c73d45c59a820e94295c0071a8a37d45018e4c87a306246a0808b0a560f4430a85b30b6215cc7e180d5067914ae0c48d41011614ac1e8c439074a0f42295c5b30b6215cc8a5833c87a3001c7238d871a8a37d472684c507a102ae8b3931f213e3262048c08b000e00ec1df85c51cc61d2442887670a5634d40488d3880ef001c01d85c51cc61d243ab80770156179c6dc4077800e0efc69e852b1a6a352403b8d52a323022c6eb80d11a75363e26084c71b1d463e7e1818908bd457e00383bf0c2a181c8af517da9fa34ea8b9d18b0ae537862d993e8920b022c6f080d91bad049630b8607120a049246dc00711b623dc1e48922917b014445e4e639cc6001a4e7d379139e2b628b8d3e3117908ee702823b1c3139b66ed814d1c8d00e670280391c31367e6cf9243048637ca1ffc00707fe10047364d998d421a9c029878710ba3662221d5090885459e00383bf276545867408e6f0b2637928afc713205545666e98ddb1a76283c6f451579bca372c0d68daea2a3183c30397189b3f490c70d4659809601246cf42b98cb20ae28a5c06f00d2129a594c32301622ca28a4c52702e1451e31b9480a283459c6c083410dba5b8289fc5c3124d44eeb848eda927f0c8c49f85dd128144e699c93cf10c53ac630786071d6144de3078607226e1a024b5c06f00da25aa89bc95d0d0944d636c9166892710f42494df988ee192c23895b30d0917e62f790190bf2302420d8df899d718e4675861ea00b40147924eb189d63ac2899c6f922ad3da62fa86829ebf3d7c0dd81b11dc93d767ae81c3036e3e7a7aecf6903623d72758ceaf1d6143b68768344a2371bec7ad86730c3d43d6b768a42a0a3009c00e802504da35627fad0d721a616548654fef8bea1a1a731c3f70802398a7a6c29d2dee0a8a72cc3f11cb1197632e90f49da71b7c76940bdad7e4edc05e465d8cba4412792c60d24753aee358850686ab1b7c1aa4eb9829e051c7a64ab3a7a63fbc7fa41439d72050a087c2f9021d141634b869d0a0929968288ab291f70c8c05888fb11fe446a276c4ed247d050e75d8a6502863c9215ad35922e60ad26adc5af1ab51bbe10186eea24b096c1074a958bbe178c54a511b880a04d27f7c5910b1e3fba377c26b0c7e1bbc62c861ea18f534c552505186a22dba3f2c35116fd14d62bb848b0a690e1e1c390508dd7144496287e50dd53fd6863859b1fe90356027805501a9306e1a5834529b2306a828d6fd295e31da55bd11b156d0fb636e96b32a7e0fb4828511b86a22e2a88cd6c92165445e9c28d08a2270ba419745eb821258e21f3c5eb07cd43ee0aa9440a1ef1b0435b8bd8a1e31fe442693628d871b0c29150edac920d2a875c5e326cd135e8698f8b09ae436284cd2490e0618cc431505f891217ea824c6c120910f9e1f396b29faf1adca48938c9eb709c4b804f3d870e4eaa730cf3d1cc115ae2b596209e7b417c84c83a720d13cc60e581d11eb533de67b85891fad299675c8ebb1e6123f679e80c71ded07b60f688fc819709240658a6488bf001c1df845ea1d343a428b94929b5b36b4a2650e9ae2e32ba872c6af12d20cc261ecf8f18793b6e5ec851317993a467488eda987b309c28b8c3c95df2bbc28b850f16052bbe577851315ed0e761ce8ff1072a3f92871c93900523df2807cd9d053a0c6c1b346ffa1c61bfc80750e38dfe405a779c1ed25053bae7798eeaa03f06c480f50df88264bc2336c46b0cea19b4ad94f7381d645127b1cf631ee53ede7c881c31f6d4346868891321a2158c47650878c6e1c727ebcfd7210d4356174832ca1a315942b388d69daf3b5c497502da05a47ca82fc3a50746) (q (ReplayFast.packedGroup 6 0x2f4a908deb1d1a4edc0458dd1080600e20dec2030c2a00043568ab9000e0efc303902a82b712641ae4091840609e408d92a1015e000435086150d5a1abc35385af0d36056c55c818b071636647c696b929b248e4221805d225e19642b99265087241c442880911a75067e7458deb0b2239f20adc38b29a102be08d85b3275e067c057889f00021abc6b2815b0662001c1df877f03ba4c7c56840af8d5e1a6c35680010d4206242a9819f023602bc22a823b0ae502be000811b033e0a842d993af02b61abc19885af2d724784057816327c639c459481bc85431abc34d86ad00021a840c48553023616cc9d7819f0c2e080c406857282b71abc19885af278a538c24c8e711e4e1dfa08dc6170c0e0a840ad811b054604946dc411b82b6000435086ad0c2e1abc34d81890aa6046c2dd81248237056c150811b2a22056e30a80010d5a2ae4150815b0e261cf4821857285430a8426885b30c2e181c15188170949134615080010d421ab430b86af0b661a6c0c4855309a2205c2ddc20322e5134615084a5a5ba1abc78b42a1a33e056e000860f0c0e056c15084d10d0212940928f4b01ce1154a988aa289a31a6c35086ad0d5e25747168e4f074238fa150c2a1033e392c2e642a18002056c357895d242636ac12d819f04f7185c30382a10c1e1a8439393b7279e26920adc60f0c0e1a148498e8b1cea164c6f540018002056c13d84a38cfa102c1018571232909f6448839284f71a843078729057908ee303869b04f9056e0ad8197032a0644000817f27ca0d5c7a8804381d22e940f1846f00863e220adc23b18d2128c10180010b6616c412e827b033606140ad91e1023e00c465580df00860b5a13dc23b0c0e1a6c25187190002080c4b485af29c615c46b2800721ca3e34b5c84d11a6a09ec85e44d1831245c2251c4a3047631a2266c007077e1abc1958f51139e385cb3a90771c6112967468007077e1abc2d7933906623c9ca7444a3800208ec6b284a3000e0efc30a88e30e6e12940cd81851f72179c7828526894b16cc25293af231e0682252c8e30e7a097435086170d5e16bc2d9869b27920cc4b5c834b231e20d43c38d66894716bc9e294e322a642f211dc001000e0efc30786150c0e067c323823b04061c4c1c78ddd23c2128c8a995eb0cfe40c2251c007077e0c8c571941f204908ee000823b033a4a840c5835d22be1abc197860f0c0e39321aec5af278a538c8a9912d11fe16ea11dc18b033e00040ce8d9906ba0e2c11d915f07a3097430786170c0e19fcb198e468477366495085af278a538c221823a86bb366435086af057723c41af427d84061e6c38c427baa4a35248be407781da106468540018002064403b82148467273c13e4215aa22375c1cb8dda8237185c303829f000e0efc4354077833a000600092fb00ee080c00086af0b66046c997821106624acc96e411b80ee0004389838f2566173203bc0010d421ab435786a70d36046c03b8d6502fe065410a8eb12aae330210ac6170c0e065415186af0b5e17bc09283311629049635785b31b82085208dc001024a181c3078eaf023601dc96e81631c1a14ba092c73d023701dc96e80771aca000408d8de11e9602b40c48c1708dd046e30386af0662185c6a840778002046c03b8001024a08cc0cf818b233908ce000860f0c0e058c39e8eaf0a6104960cf8dfb02374cbc6e140779cce000630b86af0c0e16cc0008077032a0a8c055832d042a227c05d8d410a560e840038e391b0a38f42f28df2817716bcac696610be902ae35788551bc20cc203bc00125ba046c000812500ee11b435782031bc20cc42b893c329b2129c2388007077e185c2d785b324065924a8880aa80ef0004357811b040601dc0928de1066215c4303860f0d06378435086170d5e16bc2d9835f2786434439d93e301760aec012823321d904961018f668237000496e811b0002185c30381250312463c1518de107a234d2092c11b000201dc0d086a10c1e181c39b873d0d061154092411b888601dc0008007077e1abc16883ff120a463c1ae832d2972227c6cf811b0efe1334a7d8c992332533c13d80f3241a223c3a7435d80ee000435086170e6e3d9c8c58125970a15ca03bc60f0c0e39b4303860f0b5e17bc342921300f601fc0f18a0e8003343c8d191a708da398c0cf81972322110c0c58713000e00ec30b86af0e7a0dc48cd85730872128c2528077233a3f3472e886500ce1d243d18757024a378c69d80011af9049673180071b7e5904a6e84c51bb101de8c88443000e0efc30b860706ba04941508df105f601dc11c8e07010a0d6c268519d8c2e1abc30382a12339469e389860f0c0e1a0c39e51a39a1e467e38982d122bf466c8af519d865e185c35795b8a3371a845c28736a33353846be4d0f8c1e181c6878e6d8d022a8a687c197141f16bc68785ee91c737ac1cc8e4e817b1abc19780bc8bcf001c1df86a10d5e539c0ad825d23c2593c7a88d35023e32ac3c38e2124720d2c20f95990bce06fc50745e79a6a001c1df96751cda385c47185e6a32f539c96e50d18c0e183c34186170546001c1df8d411be20e9470e4fe181f229726dbcdb71ce52a8e00383bf15462f54b5f4f678d5e16cc40b8f1786625342726c67f0179046e357832f0f76046a5eac5af17862f52725c35d1bf5359e4e78d669b83) (ReplayFast.packedGroup 6 0x456202dc0011bca022c0028007077e16bc2939547265e134c68d8e831652016c0428c51083239947379161009a0eb460b8daf027e02ac7cc80668157013400380011d06100c01d843d12ae353c3db873f0496091c22c8e2716b237fa033c00700023a0c2018de50116183c30385b301561a0c09d82112bbe019c13c91511a9e539cac08e0910a104ee0038403000200ec1df92d91bfe0f3412392c680cf00046e195df0355016e00380011a363a0c201803b027605740b181571b2238ec6d780f1049a1ba2002c001000e0efc30385af0d36016c59480671f0a00140cf85650aae363c1b091e903f6066438f41fb8b5e33f465385dd19e1067e00383bf0002019c02d8eb517a9001600383bf0002019c7c284390b5e016c5948d7910ea379473b808b029a1644740846d1cca067c2628d9106c225f40029156833f00040038bd5117219f41258e2680cf16bc02d8b2900ce02bc04885630ab2056c0cf81bd99061774642419f80ce418405740918002001c2d780770aae056c6b1809082b7418484440af8002287a033c0010b5e016c5948d79000e1a8435686071bca39dc2c88e8108da056c0cf820300ce143c26297090792364466680af0a0d019e00380010b5e2ca46bc8de51cee1644740846d1cca0eb4026814d011621d4201803b077e2f5433e8e270496019c3d183cf25b23784488419f800216bc02d8b291bca39dc2c88007033e5c241e48d210f7e358c677419f800e00042d7805b165235e46f28e770b223a042368e65075a01340a6808b10ea100c01d8bd50cfa389c12580670f421e8c1e7819f09a64dfc2ee83e0833f016c00380010b5e2ca46bc8de51cee1644740846d1cca0eb4201804d0116053401d887517aa19f4713824b00ce1e8c1e785b721d253b493a8d63207d056e00085af165235e46f28e770b223a042368e65009a0534045800700761a8435680770dda30f426297090a0e36442f491751bfe539c1908d1c80b7016c00080070076181c2d78e831bd239ec0458a03080213040a68c8d11fe358c6408063192a310c509856113e2056c09a88b90afa134c73488291d11056e2d9823903f608447014063864616bc64786cf191a0004303820308a227a4a2a877e80b7000400383bf0b5e17bc75a800100b60b44767405b800235e402d8063143d016e0008d79204a0ffc2d785b11bca39dc737808b029a018c02d956908220c9c2698921063e38543c088fa80c716bc2f780010c0e1a6c38f8a430712301a02dc001000e0c8c0588de51cee0534732805b0a3e1f9c3db958680b70c8c0588001192a001c64683c11bca39dc0a68e6500b610f46a786b90fd6018c8f492751901046e72d896b00aa014c02880010b5e3a0c70a8e650fd644fa05ec5af11d6239c2ee88e481770154028896b1cb6236c29280530b5e23ac47380770a224f1a057c45122e902ae2d786ed18b6288c6304091988e177462240778b5e30ba02fcdb3036a35d2025c5af0bde00040038e771d0636442628bd480872f5474640399d0a000601c8879000100e6000806b00de14c4000896b00da16cc01c820304220154028806b00d201bc0038e5b00961c4c2b8906b11b63c842928d350086452c33e85c48087001ca928d3922f900e6000806b00de14c401c804b0816010c10a404b8002396c4b5805500a601442d78e7d1b6a257c7548e6a808700040c5804f117900e6000804f00aa1d72000c6070b5e1a6c00080390086066c0ce819100be080c38c857112d2538c69a84a3040637d4350804b000e387403b85931a9501de00388191b6e409202fc00100720644021805f1506102c24c809100ee09748144091833e424a02fc0390336017a03bd4c1033e0c8a021c039032200e4021819b00ed010e02180010d4216bc2f7804b867e0af2021c0390322012c01c804300ef06748cb86170c0e0a8c6dc404b8086017c168804a80bf1abc34d86ad00021a8401c81850aa6459a025c0430c2e181c01c819d054616cc40b85af0bde35940c2860f0d5e44dc342832b14922a0c1194043833600e601c805f009606540bf82030085012e02f8039012202ac0cb8d6527ca0d5c025840b00ed02ae048805f0072000435086ad0d5e1a6c24c845f02fe154c2b9405f80721abc2d7805f015e080c0ca80bb024a3504198852b1a7a218c2b880ab113e268c4d0899d132a32dc4cb40ab840602aa05dc0bb007102be02f86170d5e181c04882a3015e04946a08331227214aa057c05f0c2e181c04882a300721abc2d98817066202bc16894a122721e42057c05f0d5e185c3038091054616cc40b83310b5e17bc000913704f502460ca803880bf065c01cc001023602bc048803900be080c4b490e5017a227c2b88ae312d2077469a40bd840643944b485af04763e347388b2927361dfa03bc45f0999017e000811b015e00e402f840b08be386a02fc09100960244003803b1d1637ac6cb8e8d1aaa022c0a284031c0a54044b482fb04f2500c9f581b91c3221746da404b86ae381201cc0010d42183c01c8713062d00e608d92a10d5e012c197803904f9012e01c811b2542000405780910d421abc0c58d992472012c1c782ba80971a84307872f000e1cdc1e88deb1d1a386403b808b0806012c02f8dd28123183c30a8499043e248201cc11b254202bc00382790122062c0ad81bd0946)))) (q (q (ReplayFast.packedGroup 6 0x30fc6208bbb16a2187c5308adf05e24ddc4ea9127109a1d0c421880503ba0ddc46c937b275200fcb318167030e05cc0be8183296215d461c855b28ea38dc2d085391d3a3ccc7e4840501a612c40a481f90e9d19b616c90688cb32eec1c4861f97762984ad38b508c2f516c6c94615a09618ec13583852c160a8c12d8ec28c2318cc381460f8c1e288c54f85e31541183e54c8a95152d181e13690f88bd3407c7df45e783723fda2f2c69f0685046e08d8f628b9b09ac1c292af031246da2e2c0f52c2516ee62994890659076631d81d88b6f3e24941964f065516ce3448bcc8b6331dc66280308b5f0de44e14553862a11ac902407780ee4dda2a3c4a92d3114d61bb8ad4818302b40608f708a573be454242058bb2177c10242a1a8be112212acf5b054105961a3816504a9000600091328a5300048284525800233aa28fc0012d251436000911a89db000427644f9800243ea047c001011d039600080e489ef000433644e9800220ba189c001062509be000826e89c7000482e428b80020a2a176c00105d9136e0008f7889a3000483744cd800242c2262c0011d5513060008610894b000476c44a38002554a24cc00118c90a6e000829a88e7000476f409b8002026a237c0011a65118e0008e2888bf00046af429380020a4a22cc0011165110e000877688770004396442b8002215a20cc0011539102e0008c1488130004a00440380021aaa200c00109b50ffe00095b287eb00046b043e18002138a1e8c0012bb10f3e000898c879b00046ac43c1800246321b0c0012d810d7600095c486af0004a07433f800256c2190c00128790c5e0009154862b0004a29431180025702187c00111990c2e000892c85ff0004aa2410b8002042a17bc00108e50b46000830e857b000418842bb8002566a150c001294d0a2600084f684fb0004a1f427b800252ca00cc0010031090e000941a8477000448b423380024eb204ac0010129087e0008546820300040804215800245ba101c00109f107ee00084e883b300048ad41bd8002187a0cfc0010d65056e000864b0c1a18740ad41818c1a184c33f415b9bf2120209dd38d26c24d8c61940398c7609ac01c4125a81a2d1208dc1bf1e6102f63f28ab4817737bc76940af8ab214d2055c50d19ed001e2ab8006812319ec88b408b813e23f203bc63b05ed019e351889480c71004862405f85123bca025c29d1d5901161fc842a80871b1c17f403b806e3a5a01cc6fb1b15001e36287c8800b05ec0c040038d8a36f2000c00300de01ac2988003000a000400383bf0c2a181c34d811b00721c7c99b818f02fa118c6c791e9017641ac2ac88f88073000c08d8001000a001c1df8e0115223e140bd91e8800700140008007077e1854303869b000600e40b0803b00861c7c99b818f02fa118caa3932f0a62024462884bf07ea36547398d531cd2373c2638e8e8087001401c8161097e00046b18003000e0efc7cc8c428077001401c81612bd500e6000869b007200ec01c80030002358c00383bf1d6a310a01cc003008a363c0008005000e0efc30a860717aa00e4021933708c636b2021c73d008500e602280391cf6000c6c780011ac6001c1df8f991ce6310c2ca80628087011401c80031b1e010a022c0011ac6000c0028007077e14a201cc5af0bde000434d80390077290c15e40398006363c0008d63000a001c1df86af0b66310c5098f991f0a205c4ae81931196227c3bf8af90ab62bc2001c003000a058430786150a62149c3b685850579000e0028001000e0efc0018f85031a0112001c001000a000c7418039031e06340ec800100ce539c6a240398002000c74180071cee10046c8804b098a01dc01d8d4f087a39bc01c867d1c4e1024068877d1b5e0174002403b800239dc0258e83000a183c303817b032600ec3418e2b024a02b4237805d82a65132001c0011cee001400385af0bde196c001818f02f206346e58d4f0112017c737843d01a655843af87ad00b9017e000849912ba3512001c5d9000239dc00386070b5e3644262814900be353c01c82d129c639bc713843d000630b418a824308a25cfc61a405f800a064c01c85af29c600046a2957f228a001202ec00708021252022c001000e0efc75a804a8077001400081930d1a3922002c001000e0efc2d785b3000a01b4029805512d600ec6f2909f1bd225044a994cb0422080c4b285671f3a239a01dc00500d601b403780010b5e16cc022893f0076165c02e8f9d042214c44b5805500a6001c2d78dfd278e16e44a9405d807600142d78045127e02f42b189068077001408d803b00b7134c2964045800a25ac028804f00bd00ee4b5805520e2014402e8053008a0004003803b1b5e38547328e83027e09041d685c3202a1cfa002c001000e0efc2d9800500b6022c7cc84191f3a5054055932f0a6235f468d821102c6131c6f48eb729961eec57a40ab8002022c00383bf12fa3e740028f9908323e1421c805b0c0e16cc34d80ab265e14c42ec821102c6055c75b846f1ad2061c38f889f139e361a055c007265e14c468d81571b2a36cc0dc887d1d1239e4734408b80b6022c048c0010b5e2ca405780910ac615640ad8d630379022e02d80050002149c9978d1b1bd2022c73984190a6244ac0b18c430e2e0c2c49e408b800e10ec2cc902480cf000400383bf25b2) (q (ReplayFast.packedGroup 6 0x1cc76d40ab815641fc840858d1fa91ba6393869724d91a8651e84ff169116ae2ee85ab069a211a34cc0f51a1a067a344c0b91ead16a6027805520b234548a54535954e15dc5fa45298aee49da284c689065513c636485a889cf404c6d690f289a3192418b40e58c761be429480e4860f0c0c4e786f9060e2f241908a5a860f0c0c56789cf060e30948fe8bdb0b0605b40ee817f09a22fac2bd850f0a4e404a268c8cf24021cf421886f909a20c542738606860f0c0c0ee83fd22522fac2c1965f17b615549c588010f8244546074303a79a0ddc18383031592273c37c8a2b064248546b69237043d0c1e1bb8ac90b0610c444589cf0df218ec2688529060e0c5413480e51ada2b5c19e856901624cb427381dd109a2b2c3a1938a89cf394c1f58be1128d0ff69e68c24860f15b428d43038a6a2cba10fc21f15ad056e37a85711d6a0c4424e88610b9e056a16dc4ad08464afa14cd22d0ac243c210fc29905b622841918a37166a474441691f9043e0d5c1b983890dae2c3c5998b03084e369c57442998606268c56b8299161e2cd4183873106462a942bc86b315ee2ba48bc8b22860f2ccc18189a315ae0c1c3598ae8860f0c8c14c8b0f0af21efc57b430385322c3c1838aa506062ba459a873116660c8c1bc8da71606487451b4303966a0c0c56b43078cb61cec1838ad705b6228451b8357253e52bc6b843078cb62b5c1c4873c86070b6c4508ac1146e00fc9d48357044e05ac63a429986460a6418185830e6d0c0e14c873705320c0c5748af716660c1c58183f58dae1caa183d499109a1d0c2b38c18860722844498ad6853322844128ad685233bbc0db887e851f5634a2691f31ed10a26175838306d5090636f8e1f07e9086e35e8375260d07c60ee8e9483331bd431b83cc831f1a842789288830746fc6ad41418c62408a07bc10522f502a6144850880b7016c0288b2c80b7016c78680692289022e32d975880b7014476e805b0152022c10d8ec881170664749803500aa3c54011818f1dee022c07b83fd07ee3c8ca9c8f1281ef016c02980511dfa3b740a081f101ee0e8c77281831e21063e035818f1e220e848f980be833306340cc83031ded02a6010806d05f6090477d820f01520a641488f11074202fa054c06d05f600841208efb041e016c02980511dfa08fc76e814100aa3c547498035060e3b24a8c83050eea3c4414780bf01a202a4a5b8f22860f0becb79430387463c42120c051060e0c0c7648f11031e060c780405b80a23b7402a8f1509b2016c78d421ba74254620f8c23f0dd1076e19690d50d4a185c96f81f0828b214c0d0413f81ba076a05fc13f1fba02fc0a28f7f03863ea20a2c13f1fba02fc7bf814503a2423a0a2c4e72116086c0a29073027e3f7405f8f7f02f23d0434c907d07f209047819557210a1364261859524490906273908b027e3f7405f8f7f02f23d040bd8eb30d3241f409e821b0482130c97d90848d3304fc7ee817d20da05e47a0814520e602fc7bf944f1ee6421483184d91b1a1d943b89518843704fc10d8fdc828b04fc7ee84e704360512273c13f1bcd051609f8fdd028a422c09f8fdd08f23c0c0bc8f410e2e130c84284e70d311c5e09f8fdd017e3dfc09e824108da41f234cc13f1fba3a9c7d044fd81c6508219ac15d2a9e314c07e917522d21394262421b817e3dfc07b80f1066a3ea2062d3f70f7102fe7788f0302a6078ca2680c501c641f475980bf038e3ea205fc08702fe422cac787550ec202fa008c01104350cd60bc8f4084834fecac7414582f63aca09fcf6f027e06fc847413f83ba0514842871709a613d427e84fb20e61c647a08037066a0fec026813f048204d4b849596866b035c064907d08e23c0a120c699066a38bc0aa8443115a03d482782412a9a424238cce2f18a613148ba4717866a04cc0aa869983aa025a19ac1050e2d052e8969224828b06c40df8fa92a7a423a09fce2f029a052c09f8145210a418c7bf8f4118a603f4aa7833b066a1a64272819e8e2f06c47d4471383ba18ca388d0af060a3d4a381c59b215d164e2c9859121491ace1c294af0d650be617c816b255d1ace05c838504d64fb2357d737228d1ab631b87312ce51aae2bd91ee8d4f201c3fa87c12ed20c244bd46698c620c94384428b8cd20a2a2a2c6552ca61514bae46a184fa45fa30bc2510c2d18ce31983228d37177c2ed8c0c881b509c20d840d26ad18ce0588522850718cc308939f0505148e5368c9716ce2f4434d8af312020bc4ad3854b2752598c01f89b326ee0dcc647816702e605bc0b58575044e32544f48c81006241242918c2b0fc632443f08c8c8d374e545e8468da03a07aca098ebc8d1306741974621858e26a4163898513c6195c160966326be26f413891852752059c310817313ad1886a3885750dee10ac4ec86210e22278466189d28cb312c48128f8f0cb230cc368856f185215546168b892905196681284b11f1e19642b78c4b18de15dc0ee86d3178e059c9c88b5c8cb3409432d856f096219642ba8577189e1a1627f929a8cb312c48128f8f0cb615bc32c8c4f16a613fc9af8a628cb315540ee94751b9a20040b387d305ba2d5c62f93911781187e5e288e9104a31221f6d6b300aa0fb22ddcadd223e30ca29cc38f1809041e09c81070b7512c65dd81f90702187a0fccc3b0cb2) (ReplayFast.packedGroup 6 0x8de00e8618841f007466841b5803a332a091c01d193d035600e8822810b0074649406f803a31da031c01d22c500c600e803080b700740424055803a18e437b80f500aa016c391830b1a0601bc9a5934d0216127425e8063076a476a037c01d07021bc2036c3a500d7286483a405b80b6192439740698b261c0c854405ba69a1b5c3198527093a18e402d8063803a09d413b92f72ca24d2c1c0818521c64fa444c405b8c3a1184173817b269501563249373084e102c1c086f7062209d432483c124960bac2db4053a77e14ec21184b080a34a3c24587f0809f19240de40218c4629ea00fc67d1cc1007600e8021046e007c4b6873b00aa014c33b9702803f00744bb894f004208dc029804f0e6e1cec33e866b003e5c14443401f923621bc4b086cf0bba4d24a2a88f52cda229200ec2bf00d601a40f18055003e0074027894702ee15aa011c62d05b5008601080d519ca08dc02a804f2402251c028849d0ae614b431b9673249e008c3198927124623dc2588cb71251008e0378ce500da17d401183d30c6615ec02d893511ce2424302895280b701540299057101e0b3c6bd85130b724f7a028c055009e251c90080d519ca08dc035806900da01bc253890d0b5210e42b884530aea14b431985f70246016c028896280b714b411b806900de129c21c805500a6048c82b863318f20146312804f00b60154029805100c6249c47b891d1e5a07046614063809e016c11b848900aa01446bb8035018e562c3ac8063126a242478f913080c701540298051101e3cb482b82cf00c61784aee41238a5a0154029894b12ca24ac489850f20ad035611b806900aa013c037820f2402251c09184a7036a252c4958527111203520dac06b00d2013c028806d00de5724148412380aa013c4a392010caa083c67286f7046e12240358069003e01b4037849d036a47c438d8637210e0bb4091828f07120c740d141b5809e016c02888ed129624ac49b88dd251e15dc7cb8805036a47b2107d201041d0a460f1904c841f083c37e823700aa013c4a38a91123e01ac44b80d4841f08dc107829111ee159416b42918dfa013c03580511206222415c420f8dfa134c02780550a5a03544a3888881ab01540288fa48043253c06a893b004225fc2ad82d7129e035449d802112fe156c11b848900d60154029804f00da2584315930510961f6475288f51a0a25bc53d896d0ca217e42ea402181aa24ec4a7823709120154029802300de21c4010857111ea452c1e9891b084618dcb39896114360f2496a80a120aa437449885c3234a25b2010c02100da47c438d886f041e22944b081ff208d03564a7823700d6007c011806f01aa15fc148849d11ea0b7c4bf86370ade59cc1e9891b0a5a048c71242df846e0a4424e88f501aa15fc4988575129e122448d92d329310b5e027823700d6014415cd44d1a590a4606a857f046e01a403784a70ada0b7c2b68931129e246c28785650a5a440206ac431129e08dc034806f01aa129c48d96a5126214b4355423785ae08dc1488887009e01ac02a805300a23cdc15c8dc723e62b4a16fc96f05be47c44bf42df80d201b416f886f058e02fa16bc23700d601a40f182bf003e0074027805120b2160c0bb8f00859f0154029805121de415c26c8f2c857f0b3c15f8872859f1b641b242bf885a0b3c1ab4291846e0a4416b845b237a0afc2c1801f003a05dc02780511ec90afe91a86a500da33940378fef26ee0afa22dc055009e0144b898431127615845968f6502fe3bb216bc2d71a0a23d216bc237246a1b6468288a88523015402786a905ae0a4444342d7809e0154b89842d11010afe034806d1eb60afc16b429180da01bc67285f51b3508de11b86fd05221cda1cec5690a450d96178924c852341641b2806b00d2078c2c0804f00a201bc29787fb02e623142a083d7009e014414885951dad0d9611b86fd0e7a41642ba806b00aa013c03785851a0a5c4c297861d085a21dc37e88dd00d601a40f183650646237c93b893286cb01ac00f801d009e014403683d70ff605dc0c5947106ca22d4289839c846f416433d82370e6e252c0358069009e014403781e303ba1614297892b0a2624ba11bd05908b608da354c42d2e25116e398806b00de14c422d86a914ba0afe029804f0c9a0afa354c055009e1874b89445b80d201541c484291106315422d91b5268a05d222dc05500a21a9475d44298b0e0a1e2b792fc846f08dc39d828700aa013c4a384ff0a46235c2458290846f18f42b88287121e01b4034802300de10a41ea80b908b60b7c11b863300d601a40f18666850f01ac00f802300da01bc4a2873b19ca258c298890b0d5215c4b3683671136048c1ea82868d5323a44858cb712a919ee33d90590e760154027872506462a94148848b1d9623aa148c06b00d2013c02881e3052119ee4b8873112ed182e8d285868ad7013c02887fa88fb19ec23e8cdd0d52310463f8557197e182c2b546a98ac631fa33dc47d19ba43f42b78571197e31fc2589111199d182e664847d19ba300c671447d8dfa1cdc881416182c25c1c0ab870c82c34da4af584b70d52469436d86512d4601e40b181610cf611f423f860b18ee08a404a467ba6d21cfc33b867b012d1cfeb3593688e5b0b644c780be8e4f31b466c928f19f91c6627f8bd68e2f420c2c8908c8b1b))) (q (ReplayFast.packedGroup 6 0xe4442a94d9278614b4000816d034a06842b881771566448c0368503064e469418f406d9c2616340364177815a14b42c382f50b0e0f6418f894d0c1608ac018416d90aa53649e1852d00020e4431f816d236e0a7c0c48c4d05ce22bc305831e82db18fc37a835d10aa53649e1852d000209ac0148177085a04340b6406d80da404a0b6c26107220c7c01e86dd03120d2c2db83270a0d00061c8863f151e15bc34b869d034a0b9c2db831f02da000428383ef0bc101ae84e82bd010219e433b8077072218fc0358a8f0ade4c6c34b869d0d3e2e641a1916d064e502c14f83bd0aa209a416f406b857a020433c86770e620e440358ef102a6078c0598c59090609062c384fb2e2501ae37a863f010245d409584a5057a19e433b873100ee0e440d281a10ae21c2c0568241156601a4148828b074e01aa148c83f07423f642c78fd28517166c2c883a120f109062c384f504822e644a6406980d23f947f1858f1fd104ae15e86790cee01dc1c886f505e2448c35986ef0b9a05eca3382a90cce0e8478786150b76156485390ad0b363f9a040c077057a04ac20e841b07220a2c04081e324ba0e34a6c83951c21051634f8697068904ae1c6812b10aa4acc1c88261051614b418f8033028a579437f936f0d3a421c2b78e59090907b60ee8fc6828b0e449b7869d0c7e49bc557838d210e1bd401e818907ba0514a05829f1bbe17820a2c1ed05220a6a095c28b028a04aa145c38d072201ec16a80b3007905161c8936f0d3e1a5c843856f071a18fcb428841224617342ee916d04b605fcaf283470bea055c30586fe825718fc37a828b037a0e449b7869d210e15bc937838d0522164c0a2819b031204aa148d629053e119c8b6825b2bda17d2095c2d30b26397c2fa961f052204ac1ee41458d3e1a5c1528145052d0a2e1c8936f0d3e1a5c843856f0c7e1bd430e826b04ce1bc4af2828b0b2605141a3832702e905160a984a502891bc61c8936f03da421c378829c8e075c246114077857a0e44b0380768de30654766407780ee2d32373c68d18211aa6b849349222217642bb936917051a3665b8baa8cf70d641068d808c875c24b6544b7872218fc37a84510a3612dc346820e8a371b7c26243878a1e32ea1b4c5710a350af61b4857116360e441b4857126021a74b3686b3057a5d745fa436986d20e1c547856f0c85197697d885521590e1e1b48aa5057a09e430c8c4909fe07741c6971f19da0d441e49349196e176467a93570762428c42a900086d30af458d856f19f50af615e8aa506d20e1cb848bc50af244446054387857a2a9435d97090aae12b42b8947510021f0426483bf0d110da655282bd06d214cc27f873a857b2f5ca9a839117ae09ac15e817f070d0af61c88bd704d60af41c3c36f05e22db215ec5710b76108c1c88bd7106e155413582f91c1615e431f86f502ce062429d86ef1d3e0a9440282570ffa1684244843d1ffa0ec423f838707a107c629185bb03e259b432d865d25f6563442a97590d522f645648351057a416a32ec65b0cf61974354c2c7137d1a66aae941c8cf7148c0ee865b23c640c42918bd915920d4415e8fe48cbb148c0ee8bd915920d447e792b30cf60af6aae8eda83e31b642b8966d0cb618f437a8389136617dc98094711c860b640b585230d3a18747a181f110aa05ec7d1805d08c107c60ee81f11fa23f0415e8f2b061228b22ddcc3708c71a64aae8523187a30cc2dd85270cb62d3c32e835115ba0ba407a86d90dee44d4aa7846309464354197964100f238ca32ec5bb0cb655742938523187a1a645a781dd1fca1974ac697590c42416a34ccb4f0db255742918c3d0b76196c29386f703ba1974310867b01ea0d6c1ac84a30d325d643f78f7b039a3bfa34ccfd52c6224ba33dd1e310aa3f5232ec65d0b76196c39e8a31177119762dd955d0a4e196c33d8523187a077480b8dad27ca451405f90190cb919ee619955d0a4e148c61e90b306a22b745a7926b177116ee52f85bb186a30c461b86a9169d16ee61b869915ba0ddc37e867b184e148c61985bb10661d049c686ab8aaa47f462146a98e624d7a34cd395177119ee90e8c368ca31cc49004619979e185653586152b4e2d9230ac3891912322c6438615243a31ca30ac6b716ca18545788bcf05e2148c88f883326ee186230ac4d3191618545e786fd00aa4bdc4f388c90a4e15cc62183790702433230ac6fd14d6185464546198e824bb44f346158e7a4d7a0b0c2d9017d03461f88160819f033c7ec80d11d3d181e309860d01c202522fcd28f2552447a19fc33f24a117de1c49290803b007434c40e5803a03920ccc01d0331178600e86068b6300742d845dd803a185203bc01d00ed00e600e80388bab007480245c3803a3cfa2dbc01d22910e1e00e83868123007404845a9803a5bc20b8c01d02e1129600e84a48b270074825457f803a3d222b5c01d1ef915a600e900a88e700742394099803a026204ec01d0139153600e8ba886a700741a9452f803a1b9a296c01d1bed116e00e8d5c879b00741e64435803a355a216c01d1a990f4e00e8d468783007421a43b5803a350a1b2c01d118502de00e80b686af007469f433d803a153218ec01d2b450b7e00e833c85b7007468442d7803a1bc2167c01d19c10afe00e8cde857300748ec4291803a3352147c01d19a5) (q (ReplayFast.packedGroup 6 0x1dc01e80770052009c00b86f506422f0200bc029004e195c9a08421002e01a4b8484ad0a66000432d85e3010e0d4434588330fe614dc2ba8684810f00a40138657268201dc2138ac680d301dc01480270dea01a203bc0170c66000403b8bdd1162304203bc6330002005c01485330cb601dc514848b084615e48e188010ffe2b245e987d30fe6178cba8868f0a6d01de319801700020b245e682c900e722c45f14017802e3032011c1010216068200bc029004e18cc00083910c7e1bd431193dd002e008c0fa916d0b7a20243da8805104201cc003928f1b5232948d28c7a80e7000431186f50c7e0e443198029004e005c9ee802303ea16f43da8821101220140398a8b178d01ce000916d0dea0b0433085ff0c8a206c1908c63234a07e2011c26700020e4431f880d054a0a7c04f82c1178e108c24582a11b89005e9ee8623043e099c2ec807703ea0a9414f8073013e0b04211848b08921f143e187cb0f8220143a2928f002e32c45e18c7b0daa0fc496f4017891645e4011897b0b220c2400b40778bb2188c32d8bd9000e01cc8b6807706421bb203bc653281a4cd47ba835f2c7e149c18c873b216501ce133880d178d01a619085ba805314cc31980290aae046a014c3910c7e15c405c94070d12126c1ea8029034e06a40ac944c804f29341c88027007a14cc000865b0c7e01a403b857101721614a03852700e611b424d92d12b96183c87f40778a66196c5e384ff0e3a01ae900865880d3000432d929b00d213fc5e3406987224c0434b952e807b000432d8b1b0ae22f2a013ca5d000218cc299865b004e293427f8a58804f4a6c2ba8a4d0916201c8bc88052e62303200fc7d90f8e189c2248663013e0b049ad40018c660af43258077057a0e4431f8001004e007c097812d00d20174035908708ae19f48ba803d017202cc0568b9900da09a414f8207093e016a036c94d006101ae15e80770002009c00f8069025e0e4431f86f500d6021c97a806d0a35021eb7c870b025a017409786df072218fc37a9175007a02b4047820f081209ec0cc828d04c6021a047c26905e60a7c8b6847306ce0d0a01ec3910c7e46dc134803c810f0a7414f940b016602b413485e100b6083c7bb406b804e0af403b8001003e01a4096849f0b2501a6096812f0c7e1bd4341867f059a0b4c1e891f30b2601a4a9384fb09ea107c28d917500d61c2c54d85c280d70e4431f86f5035602e41d9808e80d31bd431f83d107c9007e013800100ee0af431f801f0d0619fc5d28d9b2a9e149c1c885b7010e15bc3858ab31c261e14035894302aa01a41828aef0746404a035c5272a9e0e446cd80870b6e15bc7098ab30ae21bd416682d304f201ac945813306ce0684084945d00d2397c1d181e4803f009caa78001057a0e4431f86f506d2127c07c801f08d2076404395d11146129404781a0810f161c2b785b6803f009c15e849f01f2128403b83910dea1abc2db801f0066055419d8db10e16128a00fc391057a1abc01380f90b6e15bc709954f000201dc86a801f010d03e6ac68d1e810f0e44357954f0a4e421cb7c856f2d72384c885821f089a1c448674027800201dc15e83910c7e1bd40139087071a4dbc33f96f90ade1a5c34f84f710160d1495980bb010e12140e740878a0a11b443d4027800201dc15e80270e620b4cba483910cf601fc03d86f50aa6021c08b8d9d053a093c1a040878d2e1a7c60d4027857a01dc00080270e621bd404380f9022e0b342a99748822f4c5c0c481951eb103e639883910d2e1a7c07a870b01f20d2c1a296010176510c2db81a522563074b4440f98e161cc41c8912303b205ec2db850508ea21ea043c2bd00ee1cc41c880f92bfe2972005c37d0f3a1e7c3b4875b0146002c04381171d8d02ee9f28f732e91020680185ed0549009e37a863f004e14c475782cd265e0f44293954718a212fc04092b301ea0ba40fd847e810318fc01385311d5e0b34997852707d20d52013c52702c6020401780270175046e2ac85ba810305740b192fb265e149c1c8863f0dea00f4056820f01024da436f811b0a1611a418a835482370fac05d40818a4e02b436f932f0c7e1a0c166835501760fbcacf403d8dbe1bd40d581a10ade1c2c1ae83cf041e08ca000c077057a0e4431f86f5010219dc33c80010a4e4cbc97d95eb02ae057436f8163023600f43778ea3028a068208dc26905e65a5c14f403d815a149caa3932f017600b401e8d37286100f60cc826702e9000615e80810cf201dc1c8863f0dea00044a192f5007a01ac28d812f00db12d410780ad0a9901ae17480f52a9e128c19d832c807b19e431f845105d217341c892f512861cc437a803d00d60cc47f08189032a0a6c7ac920508ee046a035c19b201d00f686a819b01f24502000c2bd010219e433b873100ee01ac000806d025605b401e412b857a01dc04087310cee19e4035800100da15bc0c2812b028900f61c885b72b1a05ec01e41458cf20e4431f86f50ade1c2c0c483cf236e0a7436e825b20060d02036c39122460594036958d007a0e440ca8145189901b62db856f0b0e01b455941658dbe059420885070d620d120b2c16d0ae20e4431f8f4d02da066c0b2416d8dbe0e440b64165815a02cc36f839107b205940b6cc4d0d3e341c43d41658dbe06540b2894d0859000633c86770e62) (ReplayFast.packedGroup 6 0x186200bc5850056023c00b80af0aea18cc2c180e917d62fe428980778ab201da074c73117ce2fd428991cc815f2a943988c20802f160c057863317ee161400b8be8815f160c32d802b09fe18cc30c82c90b0a2f32047c08f0dfa0fd42c2808f811e02bc2c180e8811f023c05780e9acc62cf2047c0af17be15d404740db8916470c58c87fe803b12cc21b801c815f18cc2b384d321ee163493d8843109a20143a1928f01b602bcb909662815f02bc9c540db8c32160c28e40c18ab2157429140af83ba2d02047c7bf179900ae015935f16960304047935f01aa4a6c2ba84d30a4e18cc28980af06be4462057c63311762df4164848b015e186206ac56f0a8900ae01580c1a6be2d22015c6330056023a057cdc9167d023e900935f167901deb6e928e80df077488e93270b4500ae996884d0e86159c289857b2359007e52e801f14a60204527857b03ba02bc52d802b060e0352015c0af14b600ac52b864900de007c03b84b9097629342f0808f062e292a015ca5303ba02040158a4e815f0004037c983015e030403740d5a6162932060ca5314b2020452785130da228ec1cd86d91016296c35b948725d901be040852714a607740408a4f0af6007c52c851300de3e248f980b38b06404a037ca530102293c2bd801f14b2144c03740af9306294c0408a4f0af6007c52c851314ae0b64163852700df160c840401f94a629440378081149e2964529851314a2007c51580ad9712447a04dc55b0bf9007e0408a4f14a6294400f80f50102293c5298a59071e59b452582c914ae451c52e408f94b202045278511254e2952040d55d14b901de11d8a3a80df155c526406b8cb60b1c0b0402b949a008e93e856525ad007e0ee8a5b2556293200cc6c52cfa132200bc1dd015d000600b863f0002196c00c873b2ce5006631f801708a20e4400c86a5003e0834a2c83310336367200fc0170c7e0e4401180190db2026c80e84510c660004b3686d70cb2122cb3987210d4a15545cb865b0b8a07d42f7802b04ce4d0415b84212bd20b2c035832d28564ca406a84a702ce01dc5e184ff01d23d144ad87f71a32191400f406b823e01ba015c63f002e59cc00c86d9172e4bdc000865b0d4100660118017072218fc228806b01360ba433d80190cae2dac040819b066100661c880230002196c37a80170c7e01ac04d867b200613145cb81bd0776023c25b96390056006411880db2bd25c3c2159662813708d48a18267053e3ffc7aa85c480ef43241cc900c80d7005c80e807700d603d45cb92f7072218fcb3680010cb61bd432a808f015a036cb7e80b30e5e026c08380c108e236b43fd40db81ea3164084806e81833b5432a851f1d2102ce03384c4815b19542c2820f003a394c217894d07d65112047c26d011d01de31f801708a218ccb3680010dea122c32c807704da1954047c433037901de244807680d7005c80e863f08a218ccb3680010dea02b403584890916196403bc20f1ca60072035c0230002196c00b806b051a57a431f8451032a02cc80e86332cda1bd404796910722008c000865b0bde005c31f86f500ee036c06086550379036e762900c818303d437a82f700de11a413e8ec0811f196c2f7969100ee41ec7ed95310e2e195423481bc80d718fc00b8451033640741c880010cb61bd400c806b1e16460c32b806f268101ae31f8017072211440cd833105d203d4194966d28560f6435880ad0ad2571c14f940b04ce0ef43978189032a1bd406d806b09f21fea035c4fb0ff5008e1c8863f002e1144000865b0daa193c0118f750bae1044b0295e318265b42011c7890c9e1b5400b8391172e18fc22880010cb61bd4047802325ea01ac9f8822f053a094cb67406b802e18fc1c886f50002196cb368b970f12023c01192f50aea1b54228863325ee155426284a900d607540ca82a3053a09b40fa820f0cb2122c2d088030ffe48bc3f992190c324e245f8406b80021e2400b86f50daa13141c8863f0cb62e5c07a808f00464bdc060829d01f2068418d806a81f3193c36a83ce81d332ec96a8cee8183005c31f8391011e11440c4819b01b6435419b87fa80471b5407a8b93270a094402d918301d2008c06084c525a213cc9c040c1ac9e185a047c64f0daa18fc00b84510722000432d86f504ce38d41168229011e03e41528101022e0d7406040d5863650ac06a81a0822f03d40188109924a4f9401141018cb659b420682c104461e242ba86d501ea1bd401683bb076e0c4c16881db25a2176420e966b0202116428341018c66155432c848b1b8a209c3a18f290b4103e6056819b2bd215a419483b728564b42047ce3504ce1e2431f8391053e11dc15a406b802e0e44492863f08a206440cd864f0daa18ccb3680010cb60b3c25a83b90cb24b442e8848b08363cba00bc017072209ac31f80f9011e01ac15240f9aa6a005a047c0170f2e005c1c886f503de095c03586ee810f3ce410f40778cb6183a035c1891e7901a69a9853b084616ea01ec6651da20e8442c40298e8e14ea00bc017007a15bc30c80290c6600045fb856f17e215c42b7865b09fe22c4035403d872200a400b800123e2313434e803d2eba196c27f8bf6807b0e44626869d0052005cbae86188053005c000865b163615bc67980010cb62c6c2b7861919d215c462788b119fd009e123878a802f))))) (q (q (q (ReplayFast.packedGroup 6 0x4c04e80f9093a192c00c80a3015e15e460340af94ba0ff431c84ad143610e46128c0715b6234446a862b0e120774425884323764e9c917878d100a146428a85370c02040487389d101725c2c8b680ae8203196c16080d90d06483c2ec81fd2c4503e624e84270c721bec1b0831124a6161c07c84e302ea35fc39b40f98df60c4413b8275041e127431c85cf07d613ec8ed94570062066c0c4810e815f0b3413392e08147155c915409d813a004c05187370e5a1acc00f40a3813a1cec000872c813b028c04e80130c7a0e242b88348813b028c04e8c1f000227444608c228147027400c8013014630942af8c1f015e274437185e3184502be612855f07fa0c8460387391ca23a1c0cb81dd1bd9028e37d80130642027400c922b014634bc5528fb51a4e152c5d840a3a456155c39980a30a9617bc9bd91090bc603e2051cbb724fa212c91789bb21d62ed204ec01315b628e404e863d011d027658e8adb14722cc400c8b3724fa210c40285792d5a059c9d48ac4808741fc8d0904080371ce4396401997ba2bec009801916e614cc014801b195a010c2ed8ca90a9629da021ccb313e60dec0ff86c70085006e2998029196627cc1bd81ff0d8e006c2ec8043ac461ed44249098803714cc0148cb306f607fc37d86c720860c441608265050500663598013802616ec2998bdd005232cc04e83771292210c40280190bb248b463f93692c99004e00980af05f20e1413580010036157421184ad0032176404e804305e24abc0b3816f1e8a1fdc05192690c760fb4a3f8d2e80870274363801b0aba12b41e48019002602bc08484c9099e0e1413580010c5a108c37981010bc61b840218113245e49a49c4863b06021afc6974101802600045db809d0d8e006c2ae8019002602bc0848d6f04f225d40804113909619a45db41098faa2014b4140f9944634a2057c01b013a004c0008c250032234413c88d50201028e1e486c70fee1fd43fc922f0f8221349c484cf061219a200dc013003202745e580a3015e16d40008c7105f209ac37d85d906ee2d8417892af02ce05bc00d842107da133463385db18d5028e2af80a2815f004c00c809d0d8e02bc3e0884901f200046b98c7081f318ac05140af8d8e0004638862b015e16fc3da88491ae502be0008c710c5612b436384cf0992169c18483010e1221244c586e118dd028e0008c708027004c5e5801317ba006404e85d90146285c0579369144102be29989ff1c461812051c62d03fe001c6034013802600642ec8a6716c25034b3c4013803217640098a7704e62dca009c019013a03e4057801301461a9a057c5a71e8a256c26a87f50f8202bc4bd401381f2027400c862d0026001c50b40138aba0f24256862d08461b1c2d3801308961f143e0897b099202be180898b0dc22892009c86910da040451383890aba0f243168423002611143e18805100e028e2bc8a16802702240fe81f702ce0f24256862d08461b1c2d386f3080e034c05187590f561d341a78115015e1f543ef88050f32201c18682e105ca0dbc0098265075e15f430185c107c504062ae83c90c5a108c36383770e1205044258849245e1f1c3e09389089656fc05781fd0112101c069922281f318b404e81ff000e48aa00cc0f9186e006404e8bcb18de04045b08c710abe1b8c4f183852d6d040600088c113c503e607c8867227a202440281cb1e8903e600c809d0a6602846598915123203e464b85610dc6108c363848b04325bd4b9f8d1326562c641e2884b03fa1ffc40f87c70b4217ec7ca848f029a1dca07cc5790a45006604e86c7003216ec31680f91966158437183770e12212c917962303ea32b44f98bdd070a582c1668a7681f3006429980a180522f7200cc0a100325c246374019814203e462b855711de23cc256809d0d8e0064638974f2e7e0d8c8dd85ad109207f41e387ff0f82167426580d7022a483a00cc55711de23cc25686c70002278c31781ff26ce0064404881110260f1c1e188050e861f743c785370996180421281150226167c2ce80d7092a483c3e787cd00261d5c17181e92ac208f414240f98af2315a050c4ad013a1b1c211855d12e6219c89e852101422044202858f0fba02bc07c87ed0afa003207cc0d30f7a125a057c4ad0aba0f244bd81490991027657d809d15da12b42ae85332222148450e85d926d22caa04ecafb2e12087a034c16700d100a60148389055629dc014c0290712581c1c48a712b4e2db2014c001005202745374029815e148c0148618815f328404ec5230cb6027465889f30e762304163872d017e2bec2f8838305d627e4446939d2c9e06144cf8508813b186404e80af03e226aa057c619013a27bc16489e5243a261a04ec0af005302741c48423091603048e094a50aea059c014409d8cae118c31e8389013a4a7a057c2c714e6178c4608a2d01ea0e0c17580af0182108c1648dc514d2207c36b8403051e1fcc2a340afacda118a047c427083100ae35d86bd0d722bd200bc08f002e598c5a580af0c6600ac00b96630af62cf2074c53517cd00ae0158731002e598c5a384390c66005c0158731015e122c29380e92276077427340e997d207742c584e6815f00ac398808f196a03a438c80ae81d300ac3198017196a03a4b3180f90ab2122c8e187ff0fe6201c59d40f98af203a63988bf709fe) (ReplayFast.packedGroup 6 0xd4788801121a600347c5803b1e9e171c0e08fb30066130c0124033806a003400890d31f1600dc86084d900763d3c02285c701d603c409e80490e9e00cc85f80c512ad00de01a800d006d011601a801121a600341fd90c1006f11b457f40358022434c319803521b2163c02690ca8067104c01940358022434c01a8633002211e48608471219649747fa817f01ba3ecc0ca8ebf00ae011c319801121a600ec7a7800d1f1600cc078813d006e0124044874f00ba0eac0224033847200cc0af805a80bb00dcaee957080af0374a0c4047802200347c5803b1e9e04f485f969f087a0402008c01121b200347c585e72aae00440068afe8023017402b80472aae3c44008803b1e9e00347c59479284202fc07182c31caa3afa023c05d008e42fcb3481630065011e02b805d00e23fdc0088047219601940068f8b00763d3c078813d035a077408c8fb30ed606243de84931d7d01c67fb8011008e432c86b85990a45017602b8011008e432c0068f8b00763d3c078813d00921d3c1fc8dbb2181015e02390cb01ae0a547fb4011802200ec7a7805721ae131c85f8415054d015e0068f8b02fe070c7d94047a89e011a026c00d1f1611c40e890d8808f3fdc0068f8b0b8e06e423890d8807700440bc8fb3001a3e2c0e08f11027e004201ac4050059009e0bd8fb280233fdc00681b71f15003e0dc90d8801b00347fb800f037e4362006c00d02f23ecc00890d300ba432c202800f21b2163c0c8818d21ae3afc21f957c801b00448698f4f029201748658405001e43642c7802709a600343f48757006a3ecc0bd807102fe3afc788958f21ad00d68698f4f09a6432c20290d90b1e03cc0a5402782523ecc00781cb21b1004627e80111f66003c86c81c92aae3c42008c011004b05fc86b4011802215540d4800f21b201c40e98f108023394419a400f804e004484d80471f66003c27585f32a4e3d3c0a3957321820134a9d90cb004a00d427e8ebe804b426c11f8249049a0914829906d21b6009481e403580763a9c85f400f804e003c01a8ebf01a6015a01ac00f010600d4860408388f23c4402cc0cd021d00d601a90bf004e004484d8047032a06347d98f4f21a6435c0a78e9900af01748654035804e004484d8047001e06540c68fb31e9e03cc86990d7098600d483687930ede1ebc0a9805d21963fd406695ad1e22436c20b825e806b3d3c02b806101960364084402d88e2432a007d0d3004e003c75f818d004e065486b8f4f0986011c7d98f4f01e6004484d814f005a430402683fb0e9e0924122906d20ca40f2016c0471f6603cc01380e30022426c0a7815308f2044c02c874f0472093460490da801f004484d90d3029e011c7d9802702a6003c86084fb02265664aa780ef1e9e11b4865802d020210f485f810b00661d3a016c0352136434c0a7969f021611e401983b11e221d2421c95cc801f011c7d98089006a004484d90d3029e009c0a9951b1ca201341fd802d11a647543ac876b014a10e4007809f1e9e5a7ca95968d207a0bec041409faa9e045c629400f8022426c869814f07f600d4026802d23aa1dac0238fb3004e054c9fc8f4f2a9e0644269800e805b011c7d980890022426c01381530492093408a803320da436c05782db2195003e86b90d307f6013404f80352136053c4698135001e4dfc3ac8ff5217e3eb4a8180eb005a0ae412d885a808f004484d8027025254f40bc84d321a63ae47a7817b1d7e01c40bf8f1121ae031c261805d21ae434c8658ff5087e383a008c0c31e2200440e38fb28023030c7888059004e394422180f502a604a407b953d02f205fc0bd84fb066e434c7a790d71d7e4304829814909860fecab280c7008e1d3c3a9801081873bc401340afa17e5a7c6c1409388f23c42013cff7004e22745ca81b11f6501ae13c806a8067426c12280ae804f3fdc06484d309d613ec86080fd004e00cc75f80930c6502be057903c8127434c1fd804d1fee053492e859721ae3b3423880931e2210e4229958b217e5a7c3ac87b101f1024e84d8f4f006e434c6b590db1f5a09349bf81e72d3d00ce27590d31fee18cc92e859708e2435c7888189035e3eca013c6331ca2110c07a809301fa13ac86984fb21820fec0268ff7019249742cb90d708aa06247d98027073e02fa013c15501ce14bc86d8f4f0066397cb4f80272079024e275809324ba3fdc23880c281273fdc07e8e51088606ac34f81a1256e041404980c383763c42049c5412eaa024caff91b52b4e030c306843b23d6290405f40fd82a203f427a8e510262045e28d9174822b054407e8e51047e0914829903d115e1162089c405021f11b4865402d9ca200b2057d09b1ca208fc124824d20a641b405790da8217013402c84792181032606b80c90213432c2388f10812305fc7d9402d81220d4c1908d6a804b22bc728802d004a426c084810b04fa3ecc0e18f8a82130ce42e5402d915e095c72880fd01fe040ca2e82ad1ec900961a68025005a07ac12b856b042504060ef93f881f30eb41fb83ca815f54e401682928067097420980ed0065029e77581b103763b82051c763014d027698e881a80330ddcba892b92241004e2998013013a127432584270032028c31c80af0dea15c40ad83111d6a35fc2e788152e2605d427482b30d06182c20b831f0bea563445f40af8a66)) (q (ReplayFast.packedGroup 6 0x45d477140bb83ba000455b835f135e0dd405d958d0712085c81981ff170d02ee1ba83891fbd02de31089dc815b02b45fb40af88823a6a056cacd17e22fd446080011385011e55783d92bb6011a054c2d90a5602fa04fc00113950266143802880cf0ba4720910f045a02a40334095a4022dfa049c6df07c1024600b801e80fb1b5cb0e801c80db2f6c1bc89be80c7157c2dd405f89ca146a027d46923421a02025c86300262832024c5d90d360492022c0131a4500f60ff8006806b00d45ce8045174200f45bc8651174501160228b87172207742bc8b9f293a2da2022c03d16f200d45ce865f174500f65b48b91008a07745c8803d1742143c8dd930b170e0de41bb8b4310c65a6c55d40458af62e4201ecb9f172200d45ce8ba30e62144c31b84d32ce6149c5cf92db157500d65c8803516f2011401e4035806a16145d14045806a2e8c0248b691722012c5ab8b9f1746011436a864f006a15d426e87a7000259b44318abb058e0dd41a8963480972e445cf803517462d0c1438b87059201262c28b78807b077401e8ba0808b2e6c322865b173e17bc2ef86cf008a2e7c32d873d00022914431919310422d0c3e98a2f2ea22aea022cb9f16d22e44b8481dd0e96441201ec02316d100d65228ba3006a2e845a18389238100d65d1929b0cb61dea018c73b0019003e36a86f7221e08b4a06962d0682003cb3582152b3100be01882eb001600bc792836f1e4a526c37d863320121bfc03e8fc2806300bc175800b0d0e428407a86fb00620cb4ab381fb09da48ca018c15d2bd500be01882eb009200bc00582eb01ea1bec01a81fb205e18ca01ac527005f002c0178031030a4cca018c2eb0662017c8b5402fa01218ca005c2eb0df6027c01a802f0016526c018803d01da024c036825506de05c42a1844f0ae500f6005800d072e02fa018c0eb289a4514056400b805e00d400584290e6d002e01886710cfa00d400589392a9e00f437d846b01c20d84022400b806200bc01a809f05d6002c0b88049830a0daa005c02f0e6e1bf404f8031006a05c4338867d05d603d417d86fb0b9a14e498084c103422e5470980492cb2002c022827105ed002e067814310b2121c332827f0015012601780350e6e00c4175867d013e05c42e686fb01ea4c0426081a1066212841ad8259005e0bac37d804904ea0842018c6710cee19ac01782eb01ea1cdc38f819101760cb2017d651005e1b641759333006205e42e94031805e00c4391867d00aa03d48a3809f0ae618cc0558397056100c6025802f0d46015407a9147013e013c03180ff012211b48b594af0c3a09dc01881e7077902462b980ae80c74bdc01786d905d60cb4b2c804b00aa03d48a38573198d013e01786d900960bac32480550df658341b7860d00da4824176841b1d9a596429681a0809700bc36c82eb0ba605e41b5402f8df603d4175819f005e0afc25c91cb086a02643388549009d00be02a86fb01ea0bac0cf90df228e00d42b980630c1a18ec33886750cde0dbca38810d097a00bc1dc80910186012c766409184221712025c035020e015404682eb013e0964061804b001a02fc1d292bd1ff212c2025cef50095018e01a80f50df6018c04881550945024607a91470e56018c07a914700aa15cc7b98c4308e20f5a031c6fb01ea0bac0cf8055228e00d449c81032c72013c0368c430ae60dac0bc88be806b027c17580f5006a451c02a86490806117c36b8573036a0a3ca38809500ea018c49c8c530122013c23385850a05024617580f5006a100c02a86d7051e192422f81b528e2025403a91470ae64a7c031893902f202443388ecc80c7596412c942b2652018c663407585d603d419586b500e9025617580f503b2048c10586cb203901d60f9816f041d00d601a916a8093136c39b849f00b6025403a857f0412066201ac27704ea4ccc0b58031006a03d405b918905d6083c30e809f0df603d4062820300920ef2062c3eb0a05030e0bc80c312b101d607f807501870964196406d85d603b40498f5a806b0bac07a916b036a1b6c13b8275016e09c4135803500f201fc99980ad27923dac90495fd02d601b2057d0070c6500d6056815502be027c39b9651005245ac13880351dae5c2455540ad824224e2052c36b030a0cc204fc2eb15062074196409584a6093c195409384ba1d42048c0ed28f902261ac835b00b5021e1af90b881070bcc8e2407d8c961492038c3770e6a0032032c087218d018695d8be100fa0fca02ecf97036e406a027c6f7009d016624491da80af144c056404d8726273c0064049893a079a023d46703ce1a1a022c64b0129007637c801c807715c432c402d8da200b2012c47b004900de37e8302800f18b400340358c36181a019c02b1b4500b635d86ea804f1c5422e402581be1262008cd2500263402007c6970bc900360068f8b004a00447fb80c9001d004600890d3001a3e2c01384d709b24304049801121a600347c5802709b2430426b80590049009e012800d1f1600b478880c70382009c75f402d804a018400890d3001a3e2c01d8f4f01e200b40bd817f1d7e435c06984c321964894238858921b100b601280610022434c01d8f4f001a3e2c7d981c521b200b40ca90d708e23fd4a8e402d804a3afc069802c804b004431980251fea497401a8f11001a3e2c0e08090804b) (q (ReplayFast.packedGroup 6 0x15dc269802b00c2161c5d6402b8c66000c0078021001207542ab850f0aee4bfc6374021801216ec03080a100c200a4048400f801218cc0018513004200ac03b838f01ea134c29386330a26000c2bb80610b76003c62a81dd0b0e1b4c5e5901302ce0bac0c8958d2c120102007c38f01ea01848a38a8d001e440c41b8bc48057134c31980090a4e0084289800300c200ac2dd8aed15ce155c54686492db618dc28986d100021f043e98a1523022b9402785b9208900ae319851300ee000a010c5130006134c32d82c9007616ec007c0610aae149c8808a8d0e750026b3686330006134c0048b25019a144c0078b210e62011a007c5130da215dc32d800f10421f4c010806500561b92010c64f0daa137457a400f8002218c16386290cb6595c58f8035001e28ca004c5710c7a10e43198003095e15dc04680cd0da2144c35c82dd118e20e44198831077e1f643eb87d127ae137c1fb83ad00420f7c3dc87670ef2002407c85572481008602c8020811b59b410f966d0c66000c00984d30a26011c398966d0c7a28d40478ad4808f59b42b895c90a4e44042ab808c8007000403080030c7a15c4b3680471612266c58980cd013243d45864099858e1b4428982dd0bc6231c41c83bf0fb2417c8ed4047acda02da001c06101a6000c023800100c202646778a0918962a942458619222a4b543ed85ff0fb2461a04cc73b00c2032a023c0610e62313c6798b1319fe1b4404c8bfa8007134c00080610006031406486371176011c5848ae10c3202bc293885e8193134c000806101524d7c064821f06be2adc28996e48193018400080a909a60e3c38d8a2f0c3202bc29385551cfe03545528c4919da1b4406440d5802e00ea069c2fb0159000e0308c4f0006033e0568b12800701846798001141a0e3c38d88bb0c324f042aa8cfb0a1e44541e4800309161f6c00687c70502111a066d66d043d032e546861881931ae428984ab222a1a5400187dd05c2032204cc6b90a2603d41c78c550aaa026417584ab222a000c3ee80c983ea20ec98a832a818b0bec05bc061015902be03088c9070e1862055c57b0af232ea046cbd9000a2b22039ca3b002e2ce2030c56f2256031421882870156160c06a975d011a18ccb0e854f0e621ac4351806115962fa45f38bcd2cda01cc25840618c66163439885270c6600040ee857b20265634816817d02f614f4030821681570a1c062853915b50236143800122560314218858301aa5d74b0e854f0e62264c35186b10c660004a0e85272cda0e3c90d806105ce02348ca80ab016e0ac41d29011015e3fea030c38f2cda1954000966112b205e42e98dad024e598c0308e56818f001451240c5850e00040028323139a0dd42b78287000a44ac5f48c230af607742c185270b1a597c809817d219d030e0c3836480fb160403e40bb81ea087a059c48b01630774059409f800227ca037d7090aae5d12002c0050c65012e2c28182800b012caae80048097012c35e82fb06a2077405885130da2447c41c883d245e1d1404f800100de02ec31488630bc616f417e8287015a1bcc2578f06817701bc17d852706a207740588513071202ec7f8406f80960d440ee80b1223e20f43a285130af61b44037848b000220ec3a192e70aaa027c24489bd0c7a476c1df88c710c502c600080b1050e2704061804a8163012c05880011382030e4608be2816302c434781dd06a2012c29382fb018615c401480ad2e12155c32e90108187077417d84b1091602b4059c5790ab247d494640b181625c2401440b183ba0d44025911d107620f43a18745013e00044fa97650051027e1ba82c70751012e00282fb03ba012c1af88552566027c05985330186405c80887310aae02c2061c6d92e1200a44058bd68167001405997090c32144cb8480b1050e2d545e640b3800a012c17d88552566077480b80ad0e622a9c059409f85f64acc0ee80c3013e5c242b7861881870bec9598533018a5c24014913b01864802062c1dd013f030c80b404b800a012c04f80c38e6202c42b784fe813f0014025873103ba0d4417d800101625c240618557018a281c143809e818b0014025873101620bec1a881dd2e12030c2ab856306ea187c06292fb212a0e240be8bf50b065882062c3751fca3f7c2938389216e2fd2061c65d1fcd02c604c8bd6809707741a8800505f63fb4ac692fb000242ccb84804b042e40dc87a8c9b03fe27b2025c0010ade065c014800d06ea26fa007c00f2cc500160ee80b1000a000414382fb06ea012a058c00505f60a1c1c480292e1202c497d83510177215484a40b180525c2417d83510161001600080048163030c7ef400583ba0d4417d80b117f615bc5ee89d12e120dd405d87a710020ea416082c714ba307c31b864d04de0cf42ba85a30b3e12242b1974917964494b618357030e05ec00280c3a5663fc205dc9d106ea0d443ca87d3223a1a444558c1081630bec0098c10815b02c45fb8bf117f60d4405680010c6e1cc432489c3009e07fc30c90372e124acc82240b181760c8c0588028817702ec0618cf319fe0d440628001141a0dd40ff973919f2089410b8389206621540ee8fc4818b33fc67d88c100022832061c6d92d0a28c417883890bee26cca3894af02de05ac29582d91e86030ca6c9605018a0fb487640c5972a04b46c440c39f46) (ReplayFast.packedGroup 6 0x3082064c00117d5031e0008ad8818b000467e40c180022fe205dc001197902de0008cb28167000468b40b180022eca057c0011a6102b60008aac814b000466e40a18002309204fc0011a5502660008bae812b0004638408d800234ba03bc001144d01d60008d0080db000459b406580022c42030c0010ae501660008b5e80a30004575404f80022f22026c001195d012e0008b70808f000463e404380022be2020c00117b500f600086cc80770bcc55c8437067a150c1e040338bd206fc0e58fa6805b00041fe402b80021cf2014cfbd220e072478e4021936226ecaae89ad005626d401089af005200b428789aa805b00044dc855b162d00864d6802b004226d2015c02d135e00ac4db402d935a15dc019802d135100ce00089b924ee26da016c9ad136e00044dc855b00ae264402a89a6805700044d68513137200ac4d4856712f24cb2015c001135a144c36886f7137213442c1849d061e3f2c2bd90c31356149c1ed85d90aca42047eb83a1005900a600089b924fa26aa010c57b0a4e26ac00089b90aca49f4287884d0b061d0c87e91310ada122c4d4401380023db2007c00100d90026000804c800f159c0ee85a1108a5262002c0011a2e15ec66e4003976e0006000955d0011000600480070006000403089f513ee004c4fd8005133259b425889e5001e27f2002c003000e00040024013800e000400180090e6222ec4cc8005800a27f2004c0070002002406389a4801301840008a0d142e15e404f8557095a59b44f19219100a1ff44158a24800f001c00480610141002600380032aba01840148bcc800f002489680070006004c010802b0e621924ae486e90b0a2fa2015d66d043e0dd42ab8aa5058e00ac2b8800107124c04833869f253e0b62015d55d17d10086003966d002601140044013800e59b400480050042000c003912d001215c4b36800500261b3cb848557084e010c015955d0a4e07741639011205a41fa015cb01157e012c59340138d7615c42ab84ad0c7a004c419883b0fe61f5c3a1806f077e15e429b898124e1004e2bc86bb2cda15c431e842700261f543fe806f2c1e49c2009d1811baa00142ab880526a600842ec8005002602f49b49201157a1cc4b99401382ce00142fb8acb040a48043988ad48013001c00180612cda033cb368061001202b410f4009acda018400297090d762bf43288061000a59b45868b5b00562c2a003d12d000e000c030800900262f7a015c6d70b0a4da41f8818301a259ac8a7401380c22fdc5de8bf1196e0b149a440098006001c00482eb071e03d40308013197633fc36b8236802700240098061005626cc5c7402b80c22a22009c00100c21ab45468a2f0151002603080b7043e2bf40098b12800f00cc00389b3071218cc0018061001200ac85a8a8d14f900ae2938061089a384c2c3847c801300cc00389b3071218cc00486df05e20dac1da81671e8a20143fe803b0056087a01dc005007a2a6201ac6cf1ba900ce00486330066308c3218c1080670244004402bae120304a3a4007801212b4319802b000e1ab401a803300a100d601a802b000e1ab43198009000601645f440358056001c356803b0c66002431a800316fa122c01a8b7b11c22dfa01ac6d7009e0102003c00317060024319802b0076011c3528065070627e4003868d0069001e691800703ea0292032c047001218cc015806503ea001c608406581ea0e3c62a86a528b20cc4b2c942b033650542d4870313d5011e0048633005600ec01a800703ea01043738c22808303d41c182eb061606d403a828e80770024319802b008200ec0234059801e2f9a01dc6ad095a00ec028c0b31549011e61186a91821010607a800307060bac023804107a62e0a020c04713f20614020804f83ea001c01a404787060bac94f80f5229a5844ad596d9295e4d2c387816b08dd00ee0308a8d23ed00ae001806100562b141af821f2e122a3490080bd2dc900ae001803b00561cc400280948077001455286330012122c25680b0801f122c0308dc9151a0802004c009000612c45e3806100262f2a004c009000612c4007821f15da00ce0308013951a4802007c00309620a24812800f02ce31bcb849760801f0e2436b82d6801344b40048375000a003c00184b100022a941c48621001a1cec2bc8585243a19b2007c00518de5a145ae4009800a2f1a001c6330006002400780330026010c002857709a6000401d89ef283a44444ef403b8c660024007803303fe0dd400990f509a61cc4293864905f618dc000804f008e143c81c81970075011e3248731000a4dcc5b7403b83fe07b2009c03305f6004c0014033806600ec0028d22807700ec021c57121e900ee0028c5c80670004431800306ea00ec2ac928f0fea1f0472284d30e62149c3248637000a0bec3798001009e327401993df1a324904278830101220e2481c403b80560014a23402b800a2ed2007c633000600240078061005200145ec400f800a2a9426980470076149c2ab850f000a0004007886306ea43341c48c0c801f143c26985270aae011c01d80050aee000400781dd0da626dc4e681670bed003e17d81ff058e010a004c00f0012087a010c0131649002631980030042003c05d800909a60e3c0159147154a011c01d95ab178d011e2ab850f0aee0142015c4d30a4e18cc010850f0006)))) (q (q (ReplayFast.packedGroup 6 0x546c2f5949700fe01e42869640803b18c42b39026802f0074007801713e500760078017000e00749f38a16803b003c00b884d0e8600740ee8565271627fc007801719ce274200ec00f002e285a007c00f142e003c08289f30af20774a4e8a24801f03840338021001e001c54986330aea026c3ff869928e9006e7cb9107038a3ef2007c00f002f008400b801b291e020200dc63303ba005c00389c10af64c2c4df401780722e12007c021002e00ac00740179386008400b8a091402077402a8a9313ae03e42ba932d108a039200bca0914020774010800713360d444e1801707520b044c48465140a53344314017800e1e943a080e12719003e9af80a8800f0ddc00e8037001e2bb40038379003a00dcb53800f86f2003c00e805300fa001c00b803706e64d2c9a694af272a059c0b7816b0c26040c04885751e7616c4005801a812345743fc884d24f21adc512407d81f215845004053800e4bdc00bc037003a003c1bb801700a62c74007800702060ddc10f86b724f2210c402800700fa448a029d6ab006f003c1bb8379006e024406d821f01da266c9968843100a4a3caae805281b718cc0488567000e00e401b800f06f20dcc0ee80db14124cb4426874301ca15d4b1b802081cb167cb84861481b7159c003830b09520de42bc80e50f7e1fe4426932d13dd024601b801d001e0de44eb89d913be15e408540498a26027201bc01d000e0ddc1b9826b2bfe01241b6937702ce1ac45588007007254bc2ba8377043e1adc007801d002e49e4421880522ba2c1caae803680fb059c0894049a5ee001a00ec007003a4bdc003801d06f2012402a8067821e0082024c00f000e040c31992cf06f227cc2bc8ca2803b003c003837706f2087c35980ed133615e40ee949d132d005e07785610ace2c1a00ac5790ab6036a007c00702e6003c95782f1002a0ddc562800706e6116c0b984350a7e29e2007c00f002b5944003400f800e0dcc22d8173086a14fc1bb837914f22692003c3970732003c003801701ea0dcc06e80bf14ba2d3416682cb1286078c6f680670bde40840248c1e801f5784003c015001e0de400a89c503ba1b042b2800713824e2c3ff8741138e1c02003c379002a27140ee80070cbe16bc2bc949d2779005600a8091009d00561b9800723be007a003c0f306f2272c60081dd000e03a400a8c0b274e15945eb401598022f9c2448015009e159c5eb92d7293100565f3931b17ea4aac5eb400781e630041bc89cb002e0dcc0038489003a2fd42ad807d1816005432086f70caa0c842c2833e80fb30042bc804f0f7e2f5a00ec6d701ea100422f858105de12441f5801c800f04545fa807d154e15b45eb8007009d04560ee85790ab616843ff85ad17ad04262b2855b0c3103ce1bc80f3138a03cc007865b24fa1594426874303ba4e2c08493d481e703cc24480170dee0dcc08a804f0c8202e498d811917a61864291855b022e005208cc115009e02e4320801721ee03cc24486f706e6046493e856510921f0432a8427286a0efc2e796a11f9612042c283ff002a2f8a08cc64101724c6c8708bfd002a1bdc08bc655084e50d41ff8be4822b03cc245863281e703cc1bc89c5001e49f442687430aca024402781dd23864e2c2bc93d52d4a16ba079c091009e1bdc08a4017803e03cc0278017005903ce9e686f701e60456190801e82233d1c08896428227108c7f540cda24e087a055cbe914fa09c40898cbb0646033437d80ab19b600e49ca91f9043e00ac1bb831109621b0c0b393a916fd044e66d858319b629f401c9350802b02e48c58783002a07d41df837e81371fcc3a0809a821f00ac9b8410daebe406a068cf25235e060201cc63301a2043436c80390a26143c5b7410d80721b6436b86a50af604341b9929f021e0dac8d98f93036e073480b94a91e35043e352929f0db21b5c391836b23663e440db81cd202652a478c410d807215ec086838103ba1b641af857b021a043c85980eb26162992087c6d90dae1c8c80993a502fa3eda086c00d0e46433a083c5670ab62d4a068c6d70a4d00e601c86d90dae2dda01cc6d90dae00e4068405386f20ddc4cc40398dae1b6451f86d90dae1a9494f938307020d7c05e934502e605f45ba81dd0ab63f9a01bc37706f20dcc2b3821f265a210c42688050e8600e401b8529159500e610f81dd08725b9c083851313322bf42bc80530b42059c24580391601041e0ee859f28ea15ec57e4037806e2b32072c5792431013e5e5810d009e041c2588bc70d6e2efc289809d177a15ec0ee8a110b0600ac2dd85270aca4c2c87e901306f205fc07289bc813b156ca3a87ff0fe61d0404e410d8db22ce2083cbc7020e2ef45df8579009e042e0ee949d0b7504260159200820f013c25985810cbe2f1421895a50aaa16ec5e384ef269e2d12082cbfb02072e3c54495a70a9633e41c08b1300ea33cca668cfe81ef15e468840b381ba0032038c0f718ae0e740594001800201c2008c0010021040600086aa8037000400d40ff80021c9a07ec00121d103e60008a0a81ef00044e440f38002273a078c00114e903be00081e081db0004b6f40eb80022b0a073c001148d038e0008c4281c300044f840dd80021cda06cc0010e71035e0008d2481ab00045a540d380022e32068c0011701033e0008a86819b000466c40cb8002) (q (ReplayFast.packedGroup 6 0x2e43208625005a00c408281090af2276c213848908c2007c0cb8036802b1894009802d0062020c383884d0e860054082863303ba122c4ed85a50aea113401d803d0125005600a8c06802700040108007002e004c021402180420ccc00080770072010e035800c80834dec9d495a702fa406a00dc04100360252020c023009e01040b9804327522d82020c023189e018c02040438046299a020c023189e008c62b804110862014027857914ce2d8403493a88083001c9f385ba807f2cb4453809b027d00e6003806d06ea01da01bcded064100d602f95328053037404c4027ab1a022a011c01b00461b64b12952f0aea009c36c8b850002003c009955d0c660774014803501d6024442680f11fe64e5a01ac63303ba001c071813b1fe64c22014c6f72752569c9ca937b04e200fc047817d030e05ac11394b101c64594072810e804f1b645c2955d2a5e15d400386550dee18cc0ee90f70b1a00a40278427003e090c0078611109a1d0c084859e8047557431981dd004600e400d8007004e041c01a8081109a1d0c01b8b750af64b9a01bc107010221343a181dd0af252749738b62806b2e2c055829916b9009e3198027004600e400d80eb006a1adc5a44035967a2d240248b3e804f1c4c319955d00560d7c01180130072006c00380271fbe4e9401a817f02f6425c07e8106806b3e040e18faa804f00ac1af80230026006c00386f7006a15540cb818b00e63e7c427874507520b040e58f5d1e6a029c5d396fb0e46023423b819f01f2009a01ac02b06be008c01c801b006a04247f3403580560d7c0098039274a064c0be80fd020e3e0c0e18fae8047006c003920100460d7c01587130c66003401a8fed274a05f40cb8f871f623b9c85c81c50b2a42ec23890aa804718cc900801b006e008401140378036001c0308041006e2e2c14c8b4900aa2d72020c01b000e00349008381167900de35b80530a26027430c403586be00acb72401b8096006c010801326be007a00dc633003615e401a823b05d212a401b80552aba0404033947517e61ffa01bc4a90c6615e403081dd0dee032c02085571b9a5c24bb2816710021ffc01b87c10fa61fcc03796d7077e013c0898103025605040ca81112026161406440358c66010c0658041018e155cb84976506a2015c40080c90fa616140c180351689010e319857900c20774178955d00ce010c10f804d0d9212b42ab97650da620043ff81670f821fcc9488371099203fc306861d077e026c3234043aaba014402180470bf2015c2dd808f01e10146aae82f10af207742568dcd2eca059c40087ff25220dc43e087d30fe6183403796d7077e0504028911f0961012e31980610162034c02589670af212b42ab87ff0fe60354b6b853700420164210811b01cd01862c180392535006e31981dd0caa1b645c280c50c325c240608021221a55742ba80bb0036019488f883b019e1d0c04781010b3d006e32a910d0aea008436c81dd0476015400d8101069a167c9939642806f149c05e92fb00be05a40308037024900a6003802917de2f7c02986188047077459e8023167500e606e8013007101ce19287048073160c8fe80df221a1cbc01c856d00e5020e2b3839c806f004c7cd4001a5ee09ac1c2800101b60be437d94af021d00061c28021006e0004010800300420e14ad380ac806f00840368385002600da02fc0f500be063a030c06101c63d82035c27900120b1c03580bf01a2050c17893a926f605ac0b9817d0106097408c8129114e2cb408695991e6e038a041c0d1028a4b341a1808304420abc1568127114e56642e1414586820ab4596414386e600ac13c82c7017e034495280090042000c048884f0e8a0ea40db81b11f0e46247d8408582e61be42b6808501ed050604d903a81d7008402a40bd89c2149a047c0d9011d00aeb1f8a6501d63ba4029955d0179008632d802a8037008400d407f80fe006a005c00b003500be017801a8063196c01840018cb6000209fc241003504f632d872c80ab015400d41398baa006a09bcfef003504d61f3801a8267428400d4131adf2006a097d629003504ae75a801a8253196cb1841278cb658ea092c8150035048e207801a8237102c00d41198cb64ee208bcaa9003504568e7801a82275d2c00d410f879a006a085c8610035040ea2b801a81fb4a1400d40f9862a006a07bc311003503ce18e801a81df52ac00d40eda3d6006a074d24b00350396339801a81c3192c00d40df8c92006a06dc63b0035036631c801a81a3196c2f840cd859a006a054c4a10035026e24e801a813319fc00d409192a20332015c0390caa00ac394408d826e04e403c85c880df1aec037407d8ab2044a014c7b30b65006e00d8cad021e2df200dc08d000e006c015800c803700ac04c8575011a18cc2b2807d02fa065c00d8ef1005101f63198091013215e403e809b03ba02342b2901b0316594a04dd201197101f604c8575011a001c04880d900fa335c9b6800c8133023431985650d82001c382884d0e8607742cf86330a2e2a92048c633011a014e2bd8052811b0264087808c8103001c9c6407f81a2037c792403b8d6200ea03ec0f719f5019e07e8632808b0e04033804519fd019e0b99129015632c4191857b015e014e003821c806f001c0064021abf62a4c34e86490dee3e8c10a82ff09ea) (ReplayFast.packedGroup 5 0x14b718ce70099002600980e100061adc319800b001200b4030801501d204c4097801b0bb2122493d88490fa6075c00c8da500be475c02740198d6e006c93d88490fa6075c42687430ace077400c85a1009615e48eb805e802b004c0058009019a007a005c0050016008c0cb818b0056005403d8079004e38847af4027802602a403c807b01ea03b409b86090dba39040198fbb09ea128a00ac02b00161554001863300460dcc9c688490fa606740028089005e016c01482e9065e1adc36e80151f9a04b4a9f85d903ae211c0134029968a000c011800500160674174855506e64e3442487d3005100be0058023033a00141748197023a025a015c01300161554001802306e64e3442487d3033a001409a8b4505d200a62d5802e8047008c001400b8006002c011c00700c1002e005802302fa3ef40148ef1038e3c72014cfbd03863e5a011c00b00ba004c3198003000a0e2c01180fd00360dcc9c68843100a00a40b38e8700fa00d402f910108020152014ce8705d203d40d18121023e0aec0d940238326061c80d8fbd035a3e5c01193e31501008e00980e9022a026c21380b501e6055c804400b8026038400186330ab6159c02f801b005210c406c80fd022e030c0304005800618cc003806103ba00141c08058800b004c1af802b1fda064c0cb80fd00ca00ac04340038006010c0298005006e00f40118633196e006a002c013001600f4b84802300c6038400d86dd0a0200ec3688053000a4b8a011c00b00464c3c009856d2d4a03f40c3817b00ad008e009800b0ada0364070809b025622dc011401180260212005c03d0c660084018801100a6190c00d800b0071019e0098021021501962b3801a8053001c01c4023804600a201fc023007d018e0118070808b008c0224061804602ca02fc02302090016011800480b3008c5a6401180460042016c0230059015e01185b680ab008c22640538046035a028c0231109013e0118bec809b008c53f404b80462c12024c0231845011e0118a388087008c05b40038046000a01ec023015d00ee01180a48073008c05040378046027a018c02300e900be0118c10804f008c6674015a1aa0ba48898fcd068d002e174801307025b54000800b005e250cac68bff03c604e4099801501dd008601180dc802f4d8c8bb9218802b065c9a3401380460054009800700620e2c00b838117ba0ccc16380bf004e18cc81a87032851005619980030142004cb6a80010279004e01180130142004c5a68013002a301c009802d0666002400d80b9008600c40ee802126363c242b684131b421ea4a4f847102fa3bdc0518ea08043077400983330012))) (q (ReplayFast.packedGroup 2 0x16840208017008e01448ae848d0d2603ec1a89751043654dc12583a88017000c00380090c660044005801b0a2615ec0ee801c8027004c00480010df6036407484270236019c0128bff007d005600986d10012000437d80030c66001c030800b00be369400d809b084e03dc091811b00fe065c01f400b8012) (q (ReplayFast.packedGroup 1 0x340228001800618cc005805f0ab602044278745109a1d0c421880510921f4c3ca8009000e01841c0801500020014007801303ba15e44b394750036) (ReplayFast.packedGroup 0 0x10800300020122001c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36349 : (runProg 6 (evenMask 217) (s36349,get4 s36349 0) p36349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h64 h78 h96 h103 h106 h112 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36349 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z7467 u64 64),(R u1 Z4 1)⟩,⟨Z885,(R Z5165 u112 112),Z885,Z885⟩,⟨(R u4 Z1833 4),(R (R Z5568 u29 29) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z6390,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4248 u23 23),Z7679,(R u68 Z172 68)⟩,⟨Z1093,(R (R Z5285 u23 23) u112 112),Z1093,Z1093⟩,⟨(R u103 Z2026 103),(R (R Z5761 u106 106) u112 112),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2907,Z6690,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4564 u106 106) u112 112),(R Z7845 u64 64),(R u65 Z421 65)⟩,⟨Z1296,Z5386,Z1296,Z1296⟩,⟨Z2236,(R Z5837 u63 63),Z2236,Z2236⟩,⟨(R Z3179 u64 64),Z6979,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z5057 u23 23),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),(R Z5479 u27 27),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2439,Z6118,Z2439,Z2439⟩,⟨Z3493,Z7238,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,(R Z7488 u64 64),(R u65 Z26 65)⟩,⟨Z948,(R Z5186 u63 63),Z948,Z948⟩,⟨Z1871,(R (R Z5584 u29 29) u124 124),Z1871,Z1871⟩,⟨Z2753,Z6466,Z2753,Z2753⟩⟩,⟨⟨Z244,(R Z4304 u124 124),Z7710,Z244⟩,⟨Z1125,(R (R Z5304 u23 23) u124 124),Z1125,Z1125⟩,⟨(R u103 Z2066 103),(R (R (R Z5778 u63 63) u106 106) u114 114),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2936 121),(R Z6792 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4599 u114 114),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1331,(R Z5404 u114 114),Z1331,Z1331⟩,⟨Z2266,(R (R Z5860 u114 114) u124 124),Z2266,Z2266⟩,⟨Z3242,(R Z7035 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z699 78),Z5083,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1617 32),(R (R Z5497 u27 27) u114 114),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2478 u64 64),Z6186,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3603,Z7301,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,Z7557,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5214 u23 23) u27 27),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,(R Z5679 u63 63),Z1942,Z1942⟩,⟨(R u117 Z2789 117),Z6538,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4394 u29 29) u112 112),(R Z7753 u64 64),(R u103 Z323 103)⟩,⟨Z1182,(R (R Z5324 u27 27) u124 124),Z1182,Z1182⟩,⟨Z2147,(R (R Z5796 u112 112) u114 114),Z2147,Z2147⟩,⟨(R u57 Z2952 57),(R Z6868 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4656 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1388 u95 95),(R (R (R Z5424 u27 27) u29 29) u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2325,Z5982,Z2325,Z2325⟩,⟨Z3331,(R Z7117 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z716 15),(R Z5106 u29 29),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1718,(R (R Z5526 u29 29) u114 114),Z1718,Z1718⟩,⟨Z2619,Z6254,Z2619,Z2619⟩,⟨Z3651,Z7399,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4166 u114 114),Z7641,(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R Z5249 u23 23),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,Z5698,Z1974,Z1974⟩,⟨(R Z2881 u64 64),Z6630,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4490 u114 114),(R Z7811 u64 64),(R u68 Z367 68)⟩,⟨Z1235,Z5355,Z1235,Z1235⟩,⟨Z2216,(R Z5818 u112 112),Z2216,Z2216⟩,⟨Z3060,Z6921,Z3060,Z3060⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4692 u63 63) u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5453 u27 27) u63 63),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2356,Z6050,Z2356,Z2356⟩,⟨Z3382,Z7184,Z3382,Z3382⟩⟩,⟨⟨(R u32 Z778 32),Z5136,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1789,(R (R Z5552 u29 29) u112 112),Z1789,Z1789⟩,⟨Z2673,Z6326,Z2673,Z2673⟩,⟨Z3716,Z7436,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,Z7475,(R u1 Z11 1)⟩,⟨Z892,(R Z5169 u124 124),Z892,Z892⟩,⟨(R u4 Z1838 4),(R (R Z5572 u29 29) u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),Z6406,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4258 u29 29),Z7683,(R u1 Z180 1)⟩,⟨Z1103,(R (R Z5291 u23 23) u63 63),Z1103,Z1103⟩,⟨Z2030,(R Z5766 u106 106),Z2030,Z2030⟩,⟨Z2911,Z6702,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z428 65),(R Z4572 u106 106),(R Z7851 u64 64),(R u65 Z428 65)⟩,⟨Z1305,(R Z5391 u114 114),Z1305,Z1305⟩,⟨Z2240,(R (R (R Z5842 u63 63) u112 112) u114 114),Z2240,Z2240⟩,⟨Z3183,Z6989,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z687 78),(R Z5065 u23 23),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1536 78),(R Z5484 u27 27),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2455,Z6138,Z2455,Z2455⟩,⟨Z3505,Z7254,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z7507,(R u65 Z30 65)⟩,⟨Z956,(R (R Z5193 u23 23) u27 27),Z956,Z956⟩,⟨(R u117 Z1903 117),(R Z5664 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),Z6482,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4324 u27 27),Z7720,(R Z253 u14 14)⟩,⟨Z1156,(R (R Z5310 u23 23) u124 124),Z1156,Z1156⟩,⟨Z2083,(R (R Z5782 u63 63) u106 106),Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z6818,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4612 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1335,(R Z5409 u124 124),Z1335,Z1335⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z5867 u63 63) u124 124),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3259 u95 95),Z7068,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u78 Z703 78),(R Z5090 u27 27),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5501 u27 27),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6206,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3619,(R Z7342 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,(R Z7566 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z5221 u23 23) u27 27) u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1948,Z5683,Z1948,Z1948⟩,⟨(R u117 Z2834 117),Z6554,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4406 u29 29),Z7757,(R u4 Z339 4)⟩,⟨(R Z1205 u23 23),(R (R Z5330 u29 29) u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2157,(R (R Z5801 u63 63) u112 112),Z2157,Z2157⟩,⟨(R u57 Z2956 57),(R Z6900 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4664 u112 112) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1392 u95 95),(R (R (R Z5428 u27 27) u29 29) u124 124),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2339,Z6002,Z2339,Z2339⟩,⟨Z3351,Z7126,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z720 15),(R Z5110 u29 29),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1729,(R Z5530 u29 29),Z1729,Z1729⟩,⟨Z2646,Z6274,Z2646,Z2646⟩,⟨Z3677,Z7407,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4185 u63 63),Z7649,(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R Z5268 u23 23) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2005 103),(R Z5702 u124 124),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2892,Z6646,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z377 68),Z4500,Z7825,(R u68 Z377 68)⟩,⟨(R u121 Z1265 121),(R Z5360 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,(R (R Z5822 u63 63) u112 112),Z2221,Z2221⟩,⟨(R Z3075 u64 64),Z6934,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4706 u63 63),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1495 u95 95),(R (R (R Z5467 u27 27) u106 106) u114 114),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2365,Z6070,Z2365,Z2365⟩,⟨Z3415,Z7191,Z3415,Z3415⟩⟩,⟨⟨Z833,(R (R Z5150 u106 106) u112 112),Z833,Z833⟩,⟨Z1799,(R (R Z5556 u29 29) u124 124),Z1799,Z1799⟩,⟨Z2692,Z6342,Z2692,Z2692⟩,⟨Z3726,Z7441,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z7479,(R u1 Z15 1)⟩,⟨(R Z913 u114 114),(R Z5174 u112 112),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1854 68),(R (R (R Z5576 u29 29) u63 63) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6426,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4276 u106 106),(R Z7687 u64 64),(R u65 Z208 65)⟩,⟨Z1114,(R (R Z5296 u23 23) u112 112),Z1114,Z1114⟩,⟨Z2050,(R (R Z5770 u106 106) u112 112),Z2050,Z2050⟩,⟨(R u57 Z2922 57),Z6728,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R Z4583 u106 106),Z440,Z440⟩,⟨Z1317,Z5395,Z1317,Z1317⟩,⟨Z2245,(R (R Z5849 u63 63) u112 112),Z2245,Z2245⟩,⟨Z3199,(R Z7000 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z691 78),(R Z5073 u27 27),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1546 78),(R (R (R Z5488 u27 27) u112 112) u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2461,Z6154,Z2461,Z2461⟩,⟨Z3550,Z7284,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7511 u64 64),(R u65 Z34 65)⟩,⟨Z966,(R (R Z5201 u23 23) u112 112),Z966,Z966⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5668 u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2761 53),Z6494,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z264,(R (R Z4344 u27 27) u112 112),Z7725,Z264⟩,⟨Z1165,(R Z5315 u27 27),Z1165,Z1165⟩,⟨(R u57 Z2102 57),(R (R (R Z5787 u63 63) u106 106) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),Z6827,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4620 u63 63),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1339,(R Z5414 u63 63),Z1339,Z1339⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R Z5872 u63 63) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3292,Z7077,Z3292,Z3292⟩⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R (R Z5095 u27 27) u112 112),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨(R u65 Z1689 65),(R (R Z5505 u27 27) u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6222,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,(R Z7352 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,Z7586,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5227 u23 23) u29 29),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,(R Z5688 u112 112),Z1954,Z1954⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6568 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4417 u29 29) u63 63),Z7761,(R u4 Z346 4)⟩,⟨Z1218,(R (R Z5334 u29 29) u114 114),Z1218,Z1218⟩,⟨Z2162,(R Z5808 u124 124),Z2162,Z2162⟩,⟨(R u57 Z3002 57),Z6906,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4674 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1407 32),(R Z5445 u27 27),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2346,Z6018,Z2346,Z2346⟩,⟨Z3357,Z7160,Z3357,Z3357⟩⟩,⟨⟨(R u31 (R u15 Z724 15) 31),(R (R Z5114 u29 29) u63 63),(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,⟨Z1738,(R (R (R Z5544 u29 29) u106 106) u112 112),Z1738,Z1738⟩,⟨Z2660,(R Z6290 u64 64),Z2660,Z2660⟩,⟨Z3692,Z7424,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4190 u23 23),(R Z7666 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R (R Z5273 u23 23) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2012 103),(R Z5707 u63 63),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2899,Z6662,Z2899,Z2899⟩⟩,⟨⟨(R u1 Z389 1),(R Z4510 u63 63),Z7833,(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5374 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,(R Z5826 u114 114),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6941,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4724 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1499 u95 95),(R (R Z5471 u27 27) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u78 Z2394 78),Z6086,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3422,Z7198,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R Z5155 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1808 103),(R (R Z5560 u29 29) u114 114),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6354,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3733,Z7448,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,Z7483,(R u65 Z22 65)⟩,⟨Z917,(R Z5179 u114 114),Z917,Z917⟩,⟨(R u68 Z1862 68),(R (R Z5580 u29 29) u63 63),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),(R Z6446 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4298,Z7694,(R u65 Z218 65)⟩,⟨Z1119,(R (R (R Z5300 u23 23) u114 114) u124 124),Z1119,Z1119⟩,⟨Z2056,(R (R Z5774 u106 106) u114 114),Z2056,Z2056⟩,⟨(R u121 Z2931 121),Z6779,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4587 u63 63) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1327,(R (R Z5400 u112 112) u124 124),Z1327,Z1327⟩,⟨Z2255,(R (R Z5854 u114 114) u124 124),Z2255,Z2255⟩,⟨Z3206,Z7028,Z3206,Z3206⟩⟩,⟨⟨(R u78 Z695 78),Z5079,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 (R u31 Z1609 31) 32),(R (R (R Z5493 u27 27) u63 63) u112 112),(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,⟨Z2469,Z6170,Z2469,Z2469⟩,⟨Z3570,Z7290,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,Z7526,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R (R Z5207 u23 23) u63 63),Z970,Z970⟩,⟨Z1924,Z5672,Z1924,Z1924⟩,⟨(R u117 Z2782 117),Z6514,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4366 u27 27) u63 63),(R Z7729 u64 64),(R u78 Z274 78)⟩,⟨Z1178,(R (R Z5320 u27 27) u112 112),Z1178,Z1178⟩,⟨(R u121 Z2126 121),Z5792,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2948 57),Z6837,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4646 u63 63),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1376,(R (R Z5419 u27 27) u29 29),Z1376,Z1376⟩,⟨Z2318,Z5966,Z2318,Z2318⟩,⟨(R (R Z3314 u96 96) u112 112),Z7084,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u15 Z712 15),(R Z5100 u27 27),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1700 65),(R (R Z5522 u29 29) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6238,Z2576,Z2576⟩,⟨Z3644,Z7390,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4124 u23 23),Z7633,(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5232 u23 23) u29 29) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,(R Z5693 u114 114),Z1968,Z1968⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6614,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4479,(R Z7767 u64 64),(R u4 Z353 4)⟩,⟨(R Z1230 u96 96),(R Z5338 u29 29),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2198,(R Z5814 u124 124),Z2198,Z2198⟩,⟨(R u121 Z3038 121),Z6913,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4683 u114 114) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1422,(R Z5449 u27 27),Z1422,Z1422⟩,⟨Z2350,Z6034,Z2350,Z2350⟩,⟨Z3375,(R Z7169 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5131 u112 112),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R (R Z5548 u29 29) u106 106) u124 124),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2666,Z6306,Z2666,Z2666⟩,⟨Z3710,Z7431,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4230 u23 23) u114 114),Z7675,(R u68 Z168 68)⟩,⟨Z1076,(R (R Z5278 u23 23) u112 112),Z1076,Z1076⟩,⟨(R u103 Z2021 103),(R Z5757 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2903,Z6678,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z404 1),(R Z4560 u106 106),(R Z7839 u64 64),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),(R Z5380 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,(R Z5831 u63 63),Z2232,Z2232⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6948,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4729 u63 63),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1515 32),(R (R Z5475 u27 27) u114 114),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u15 Z2405 15),(R Z6100 u64 64),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3477,(R Z7226 u64 64),Z3477,Z3477⟩⟩,⟨⟨Z875,(R Z5159 u114 114),Z875,Z875⟩,⟨(R u4 Z1825 4),(R Z5564 u29 29),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6374,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3739,Z7461,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,Z7472,(R u1 Z8 1)⟩,⟨Z887,(R Z5166 u114 114),Z887,Z887⟩,⟨(R u4 Z1834 4),(R (R (R Z5569 u29 29) u112 112) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),Z6394,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4250 u23 23) u63 63),Z7680,(R u68 Z173 68)⟩,⟨Z1098,(R (R Z5286 u23 23) u114 114),Z1098,Z1098⟩,⟨(R u103 Z2027 103),(R (R Z5762 u106 106) u114 114),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2908,Z6694,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4566 u106 106) u114 114),(R Z7847 u64 64),(R u65 Z422 65)⟩,⟨Z1299,(R Z5387 u124 124),Z1299,Z1299⟩,⟨Z2237,(R (R Z5838 u112 112) u114 114),Z2237,Z2237⟩,⟨(R Z3180 u64 64),(R Z6981 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5059 u23 23) u29 29),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1533,(R (R Z5480 u27 27) u63 63),Z1533,Z1533⟩,⟨(R u103 Z2441 103),Z6122,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3495,Z7244,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R Z7500 u64 64),(R u65 Z27 65)⟩,⟨Z950,(R Z5189 u63 63),Z950,Z950⟩,⟨(R u53 Z1879 53),(R (R (R Z5585 u29 29) u63 63) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),Z6470,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4310 u63 63),(R Z7711 u64 64),(R Z249 u14 14)⟩,⟨Z1126,(R (R Z5306 u23 23) u63 63),Z1126,Z1126⟩,⟨Z2068,(R Z5779 u106 106),Z2068,Z2068⟩,⟨(R u121 Z2937 121),Z6801,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4600 u114 114),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1332,(R (R Z5405 u114 114) u124 124),Z1332,Z1332⟩,⟨Z2267,(R (R (R Z5861 u63 63) u114 114) u124 124),Z2267,Z2267⟩,⟨Z3243,(R Z7036 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z700 78),(R Z5085 u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1618 32),(R (R (R Z5498 u27 27) u63 63) u114 114),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2479 u64 64),Z6190,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3613,Z7303,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,Z7559,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5215 u23 23) u27 27) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1943,(R Z5680 u112 112),Z1943,Z1943⟩,⟨Z2806,Z6542,Z2806,Z2806⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4395 u29 29) u112 112),Z7754,(R Z328 u79 79)⟩,⟨(R u32 Z1193 32),(R Z5325 u27 27),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2149,(R Z5798 u112 112),Z2149,Z2149⟩,⟨(R u57 Z2953 57),Z6876,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4658 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1389 u95 95),(R (R (R Z5425 u27 27) u29 29) u114 114),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2330,Z5986,Z2330,Z2330⟩,⟨Z3337,Z7120,Z3337,Z3337⟩⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z5107 u29 29),(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨Z1720,(R Z5527 u29 29),Z1720,Z1720⟩,⟨Z2623,Z6262,Z2623,Z2623⟩,⟨Z3671,Z7400,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4168 u114 114),(R Z7642 u64 64),(R u4 Z155 4)⟩,⟨Z1018,(R Z5250 u23 23),Z1018,Z1018⟩,⟨Z1975,(R Z5699 u124 124),Z1975,Z1975⟩,⟨(R Z2883 u64 64),Z6634,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4491 u114 114),(R Z7814 u64 64),(R u68 Z371 68)⟩,⟨(R u57 Z1244 57),(R Z5356 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R Z5819 u112 112),Z2217,Z2217⟩,⟨Z3072,Z6926,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z592 68),Z4696,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1444 u124 124),(R (R Z5464 u27 27) u106 106),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2359,Z6054,Z2359,Z2359⟩,⟨Z3384,Z7185,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5137 u63 63),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R Z1790 u39 39),(R (R Z5553 u29 29) u114 114),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2677,Z6330,Z2677,Z2677⟩,⟨Z3719,Z7438,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z7476,(R u1 Z12 1)⟩,⟨Z895,Z5170,Z895,Z895⟩,⟨(R u68 Z1848 68),(R (R Z5573 u29 29) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z6410,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4260 u29 29),(R Z7684 u64 64),(R u65 Z202 65)⟩,⟨Z1105,(R (R (R Z5292 u23 23) u112 112) u114 114),Z1105,Z1105⟩,⟨Z2044,(R (R Z5767 u63 63) u106 106),Z2044,Z2044⟩,⟨(R u57 Z2914 57),(R Z6706 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4576 u106 106),(R Z7852 u64 64),(R u65 Z430 65)⟩,⟨Z1310,Z5392,Z1310,Z1310⟩,⟨Z2241,(R Z5843 u112 112),Z2241,Z2241⟩,⟨Z3196,Z6990,Z3196,Z3196⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z5066 u23 23) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1543 78),(R (R Z5485 u27 27) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2456,Z6142,Z2456,Z2456⟩,⟨Z3506,(R Z7256 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,Z7508,(R u65 Z31 65)⟩,⟨Z958,(R (R Z5194 u23 23) u29 29),Z958,Z958⟩,⟨(R u117 Z1905 117),(R (R Z5665 u106 106) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),Z6486,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4330 u27 27) u106 106),(R Z7722 u64 64),(R Z254 u14 14)⟩,⟨Z1158,(R (R (R Z5311 u23 23) u63 63) u124 124),Z1158,Z1158⟩,⟨(R u57 Z2086 57),(R (R Z5783 u106 106) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2941 121),Z6824,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z522,Z4616,Z522,Z522⟩,⟨Z1336,(R Z5411 u63 63),Z1336,Z1336⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z5868 u63 63),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R Z3260 u95 95),Z7070,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z5092 u27 27) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1659,(R (R Z5502 u27 27) u63 63),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6210,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3620,Z7343,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,Z7567,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5223 u23 23) u29 29),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1949,(R Z5684 u124 124),Z1949,Z1949⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6558,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4410 u29 29) u124 124),(R Z7758 u64 64),(R u4 Z340 4)⟩,⟨Z1211,(R Z5331 u29 29),Z1211,Z1211⟩,⟨Z2159,(R Z5802 u114 114),Z2159,Z2159⟩,⟨(R u121 Z2979 121),Z6901,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4668 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1393 u95 95),(R (R Z5429 u27 27) u29 29),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2342,Z6006,Z2342,Z2342⟩,⟨Z3352,(R Z7127 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u31 (R u15 Z721 15) 31),(R Z5111 u29 29),(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨Z1734,(R (R Z5531 u29 29) u63 63),Z1734,Z1734⟩,⟨Z2648,Z6278,Z2648,Z2648⟩,⟨Z3679,Z7408,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4186 u63 63),Z7650,(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R (R Z5269 u23 23) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2007 103),(R Z5704 u63 63),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2893,(R Z6650 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z378 68),(R Z4504 u124 124),(R Z7826 u64 64),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),Z5361,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,(R Z5823 u114 114),Z2222,Z2222⟩,⟨Z3076,Z6935,Z3076,Z3076⟩⟩,⟨⟨(R u78 Z631 78),(R Z4707 u63 63),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1496 u95 95),(R (R Z5468 u27 27) u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2382,Z6074,Z2382,Z2382⟩,⟨Z3417,Z7192,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5151 u106 106) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1802 103),(R Z5557 u29 29),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2698,(R Z6346 u64 64),Z2698,Z2698⟩,⟨Z3727,Z7442,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,Z7480,(R u1 Z18 1)⟩,⟨(R Z914 u114 114),(R (R Z5175 u112 112) u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1857 68),(R Z5577 u29 29),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z6430,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4290 u114 114),Z7691,(R u65 Z212 65)⟩,⟨Z1115,(R (R (R Z5297 u23 23) u63 63) u112 112),Z1115,Z1115⟩,⟨(R Z2052 u39 39),(R (R (R Z5771 u106 106) u112 112) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2928 57),(R Z6730 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z450,(R Z4584 u106 106),Z450,Z450⟩,⟨Z1322,(R Z5396 u63 63),Z1322,Z1322⟩,⟨Z2248,(R (R Z5850 u112 112) u124 124),Z2248,Z2248⟩,⟨Z3200,(R Z7015 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z692 78),(R Z5074 u29 29),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1548 u96 96),(R (R Z5490 u27 27) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2463,Z6158,Z2463,Z2463⟩,⟨Z3553,(R Z7286 u64 64),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z7512,Z35⟩,⟨Z967,(R (R Z5202 u23 23) u114 114),Z967,Z967⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5669 u106 106) u124 124),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2762 53),Z6502,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4346 u27 27) u114 114),(R Z7726 u64 64),(R u78 Z268 78)⟩,⟨Z1167,(R (R Z5317 u27 27) u106 106),Z1167,Z1167⟩,⟨(R u121 Z2121 121),(R (R Z5788 u63 63) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2945 121),(R Z6828 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4624 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1340,(R Z5415 u124 124),Z1340,Z1340⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨(R (R Z3311 u112 112) u124 124),Z7078,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z5096 u27 27) u114 114),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u65 Z1692 65),(R (R Z5506 u27 27) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6226,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3637,(R Z7361 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3911,(R Z7596 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5228 u23 23) u29 29) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,(R (R Z5690 u112 112) u124 124),Z1961,Z1961⟩,⟨(R u117 Z2845 117),Z6602,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4418 u29 29) u63 63),(R Z7762 u64 64),(R u4 Z347 4)⟩,⟨Z1221,(R Z5335 u29 29),Z1221,Z1221⟩,⟨Z2189,(R Z5810 u63 63),Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z6907,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4676 u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1412 32),(R Z5446 u27 27),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2347,Z6022,Z2347,Z2347⟩,⟨Z3359,Z7164,Z3359,Z3359⟩⟩,⟨⟨(R u31 (R u15 Z725 15) 31),(R Z5128 u106 106),(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,⟨(R Z1760 u106 106),(R (R (R Z5545 u29 29) u106 106) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,Z6294,Z2661,Z2661⟩,⟨Z3696,Z7428,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4196 u23 23) u27 27),(R Z7672 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5274 u23 23) u106 106) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2013 103),(R Z5753 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2900,Z6666,Z2900,Z2900⟩⟩,⟨⟨(R u1 Z392 1),(R Z4511 u63 63),Z7834,(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5375 u106 106) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,(R (R Z5827 u63 63) u114 114),Z2226,Z2226⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6942,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4726 u63 63) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1500,(R (R (R Z5472 u27 27) u63 63) u106 106),Z1500,Z1500⟩,⟨(R (R Z2395 u106 106) u112 112),Z6090,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3424,Z7199,Z3424,Z3424⟩⟩,⟨⟨Z859,(R (R Z5156 u63 63) u106 106),Z859,Z859⟩,⟨Z1815,(R Z5561 u29 29),Z1815,Z1815⟩,⟨(R Z2715 u114 114),Z6358,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3735,Z7449,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7485 u64 64),(R u65 Z23 65)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z5180 u114 114) u124 124),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u68 Z1863 68),(R (R Z5581 u29 29) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z6450,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4300,(R Z7696 u64 64),(R u65 Z219 65)⟩,⟨Z1121,(R (R Z5301 u23 23) u114 114),Z1121,Z1121⟩,⟨(R u103 Z2057 103),(R (R Z5775 u106 106) u114 114),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2932 121),Z6788,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z464,(R (R Z4588 u63 63) u106 106),Z464,Z464⟩,⟨Z1328,(R Z5401 u112 112),Z1328,Z1328⟩,⟨Z2256,(R (R Z5856 u63 63) u114 114),Z2256,Z2256⟩,⟨Z3207,(R Z7030 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z696 78),Z5080,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R (R Z5494 u27 27) u114 114),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2472,Z6174,Z2472,Z2472⟩,⟨Z3581,(R Z7291 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3863,Z7528,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R Z5208 u23 23) u27 27) u29 29),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,(R Z5673 u112 112),Z1935,Z1935⟩,⟨(R u117 Z2783 117),Z6518,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z277,(R (R Z4367 u27 27) u63 63),(R Z7731 u64 64),Z277⟩,⟨(R Z1179 u95 95),(R (R Z5321 u27 27) u114 114),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2128 121),(R Z5793 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2949 57),Z6843,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z546,(R Z4648 u63 63),Z546,Z546⟩,⟨Z1377,(R (R (R Z5421 u27 27) u29 29) u106 106),Z1377,Z1377⟩,⟨Z2319,Z5970,Z2319,Z2319⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7094 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R (R Z5101 u27 27) u63 63),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨(R u65 Z1703 65),(R Z5523 u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6242,Z2581,Z2581⟩,⟨Z3645,Z7392,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4126,Z7638,(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),(R (R Z5233 u23 23) u29 29),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,(R Z5694 u114 114),Z1971,Z1971⟩,⟨Z2859,Z6618,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),Z4480,(R Z7768 u64 64),(R u68 Z361 68)⟩,⟨(R Z1232 u96 96),(R (R Z5339 u29 29) u63 63),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2207,(R (R Z5815 u63 63) u124 124),Z2207,Z2207⟩,⟨(R u121 Z3039 121),Z6915,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4686 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1423,(R Z5450 u27 27),Z1423,Z1423⟩,⟨Z2351,Z6038,Z2351,Z2351⟩,⟨Z3376,Z7173,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z767 15),(R Z5132 u114 114),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,(R (R Z5549 u29 29) u106 106),Z1765,Z1765⟩,⟨Z2667,Z6310,Z2667,Z2667⟩,⟨Z3712,Z7432,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4238 u23 23),Z7676,(R u68 Z169 68)⟩,⟨Z1087,(R (R Z5279 u23 23) u114 114),Z1087,Z1087⟩,⟨(R u103 Z2023 103),(R (R Z5758 u106 106) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2904,Z6682,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4561 u106 106) u112 112),(R Z7841 u64 64),(R u1 Z405 1)⟩,⟨Z1288,(R (R Z5381 u63 63) u106 106),Z1288,Z1288⟩,⟨Z2233,(R Z5834 u63 63),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4730 u63 63),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1518,(R Z5476 u27 27),Z1518,Z1518⟩,⟨(R u15 Z2408 15),Z6102,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3488,Z7233,Z3488,Z3488⟩⟩,⟨⟨Z877,Z5161,Z877,Z877⟩,⟨(R u4 Z1827 4),(R (R Z5565 u29 29) u63 63),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z6378,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3756,Z7463,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R Z7473 u64 64),(R u1 Z9 1)⟩,⟨Z888,Z5167,Z888,Z888⟩,⟨(R u4 Z1836 4),(R (R Z5570 u29 29) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R Z6398 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4251 u23 23) u63 63),(R Z7681 u64 64),(R u68 Z174 68)⟩,⟨Z1099,(R Z5288 u23 23),Z1099,Z1099⟩,⟨(R u103 Z2028 103),(R Z5763 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2909,(R Z6698 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4567 u106 106) u114 114),(R Z7848 u64 64),(R u65 Z424 65)⟩,⟨Z1300,(R Z5389 u63 63),Z1300,Z1300⟩,⟨Z2238,(R (R Z5839 u112 112) u114 114),Z2238,Z2238⟩,⟨(R Z3181 u64 64),Z6982,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z5061 u23 23),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1534 78),(R (R Z5481 u27 27) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u103 Z2444 103),Z6126,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3498,Z7245,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7501,(R u65 Z28 65)⟩,⟨Z952,(R (R Z5191 u63 63) u124 124),Z952,Z952⟩,⟨(R u53 Z1891 53),(R (R Z5586 u29 29) u63 63),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),Z6474,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4312 u63 63),Z7718,(R Z250 u14 14)⟩,⟨Z1127,(R (R Z5307 u23 23) u124 124),Z1127,Z1127⟩,⟨Z2072,(R (R Z5780 u106 106) u124 124),Z2072,Z2072⟩,⟨(R u121 Z2938 121),Z6803,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z493,Z4602,Z493,Z493⟩,⟨Z1333,(R (R Z5407 u63 63) u114 114),Z1333,Z1333⟩,⟨Z2268,(R (R Z5862 u63 63) u114 114),Z2268,Z2268⟩,⟨Z3245,Z7038,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z701 78),(R Z5087 u63 63),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1620 32),(R Z5499 u27 27),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2480 u64 64),Z6194,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3615,Z7304,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R Z7560 u64 64),Z88⟩,⟨(R u4 Z984 4),(R (R (R Z5216 u23 23) u27 27) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,(R Z5681 u114 114),Z1945,Z1945⟩,⟨(R u53 Z2807 53),Z6546,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,(R (R Z4396 u29 29) u112 112),Z7755,Z334⟩,⟨(R u32 Z1196 32),(R (R Z5326 u27 27) u63 63),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2151,(R (R Z5799 u112 112) u124 124),Z2151,Z2151⟩,⟨(R u57 Z2954 57),(R Z6877 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4660 u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1390 u95 95),(R (R Z5426 u27 27) u29 29),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2334,Z5990,Z2334,Z2334⟩,⟨Z3339,Z7123,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z5108 u29 29) u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1724,(R Z5528 u29 29),Z1724,Z1724⟩,⟨Z2635,Z6266,Z2635,Z2635⟩,⟨Z3674,Z7401,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4175,Z7647,(R u4 Z157 4)⟩,⟨Z1023,(R (R Z5251 u23 23) u112 112),Z1023,Z1023⟩,⟨Z1976,Z5700,Z1976,Z1976⟩,⟨(R Z2884 u64 64),Z6638,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4492 u114 114),(R Z7816 u64 64),(R u68 Z372 68)⟩,⟨(R u57 Z1245 57),(R Z5357 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,(R (R Z5820 u112 112) u124 124),Z2219,Z2219⟩,⟨(R Z3073 u64 64),(R Z6931 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z595,Z4704,Z595,Z595⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5465 u27 27) u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2360,Z6058,Z2360,Z2360⟩,⟨Z3412,(R Z7187 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R Z5148 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1796 103),(R Z5554 u29 29),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2680,Z6334,Z2680,Z2680⟩,⟨Z3722,Z7439,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,Z7477,(R u1 Z13 1)⟩,⟨Z901,(R Z5171 u63 63),Z901,Z901⟩,⟨(R u68 Z1851 68),(R (R (R Z5574 u29 29) u114 114) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z6418,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4274 u106 106),Z7685,(R u65 Z206 65)⟩,⟨Z1108,(R (R Z5294 u23 23) u112 112),Z1108,Z1108⟩,⟨Z2045,(R (R (R Z5768 u106 106) u112 112) u114 114),Z2045,Z2045⟩,⟨(R u57 Z2917 57),(R Z6710 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4579 u106 106) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1311,Z5393,Z1311,Z1311⟩,⟨Z2242,(R Z5845 u112 112),Z2242,Z2242⟩,⟨Z3197,(R Z6991 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5067 u23 23) u114 114),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1544,(R Z5486 u27 27),Z1544,Z1544⟩,⟨Z2458,Z6146,Z2458,Z2458⟩,⟨Z3531,(R Z7277 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,Z7509,(R u65 Z32 65)⟩,⟨Z961,(R (R Z5198 u23 23) u106 106),Z961,Z961⟩,⟨(R u117 Z1907 117),(R (R Z5666 u106 106) u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R Z6490 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4334 u27 27),Z7723,(R u78 Z262 78)⟩,⟨Z1161,(R (R Z5312 u23 23) u63 63),Z1161,Z1161⟩,⟨(R u57 Z2089 57),(R (R Z5785 u63 63) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),Z6825,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z529,(R Z4618 u63 63),Z529,Z529⟩,⟨Z1337,(R Z5412 u124 124),Z1337,Z1337⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5870 u63 63) u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3261 u95 95),Z7071,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u15 Z706 15),(R Z5093 u27 27),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u1 Z1663 1),(R (R Z5503 u27 27) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6214,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3621,Z7348,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3878,Z7576,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5225 u23 23) u29 29) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1950,Z5685,Z1950,Z1950⟩,⟨(R u117 Z2836 117),Z6562,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4414 u29 29),Z7759,(R u4 Z341 4)⟩,⟨Z1212,(R Z5332 u29 29),Z1212,Z1212⟩,⟨Z2160,(R (R Z5804 u114 114) u124 124),Z2160,Z2160⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),Z6902,(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4670 u63 63) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R (R (R Z5430 u27 27) u29 29) u63 63),Z1394,Z1394⟩,⟨Z2344,Z6010,Z2344,Z2344⟩,⟨Z3353,Z7132,Z3353,Z3353⟩⟩,⟨⟨(R u31 (R u15 Z722 15) 31),(R (R Z5112 u29 29) u124 124),(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨Z1735,(R (R Z5542 u29 29) u106 106),Z1735,Z1735⟩,⟨Z2649,Z6282,Z2649,Z2649⟩,⟨Z3690,Z7420,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4187 u63 63),(R Z7651 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5270 u23 23) u106 106) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2008 103),(R Z5705 u124 124),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2895,Z6654,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z379 68),Z4508,(R Z7829 u64 64),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),(R Z5362 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,(R Z5824 u114 114),Z2223,Z2223⟩,⟨(R Z3077 u64 64),Z6936,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4708 u63 63),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1497 u95 95),(R (R Z5469 u27 27) u106 106),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u78 Z2383 78),Z6078,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3418,Z7196,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z843 65),(R Z5153 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1803 103),(R (R Z5558 u29 29) u63 63),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2699,(R Z6348 u64 64),Z2699,Z2699⟩,⟨Z3729,(R Z7443 u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,Z7481,(R u65 Z20 65)⟩,⟨(R Z915 u114 114),(R Z5176 u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1859 68),(R (R Z5578 u29 29) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z6434,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4291 u114 114),Z7692,(R u65 Z213 65)⟩,⟨Z1116,(R (R Z5298 u23 23) u114 114),Z1116,Z1116⟩,⟨(R Z2053 u39 39),(R (R Z5772 u106 106) u112 112),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2929 57),Z6761,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z456,(R (R Z4585 u63 63) u106 106),Z456,Z456⟩,⟨Z1325,(R (R Z5397 u112 112) u114 114),Z1325,Z1325⟩,⟨Z2253,(R (R (R Z5851 u63 63) u112 112) u124 124),Z2253,Z2253⟩,⟨Z3203,(R Z7021 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u78 Z693 78),Z5076,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R (R (R Z5491 u27 27) u112 112) u124 124),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨Z2465,Z6162,Z2465,Z2465⟩,⟨Z3566,Z7287,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,Z7520,(R u4 (R u1 Z36 1) 4)⟩,⟨Z968,(R Z5204 u23 23),Z968,Z968⟩,⟨(R u117 Z1914 117),(R Z5670 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2763 53),Z6506,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4360 u27 27) u124 124),Z7727,(R u78 Z269 78)⟩,⟨(R Z1176 u95 95),(R Z5318 u27 27),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2123 121),(R Z5789 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,Z6831,Z2946,Z2946⟩⟩,⟨⟨Z543,Z4632,Z543,Z543⟩,⟨Z1370,(R (R Z5416 u63 63) u124 124),Z1370,Z1370⟩,⟨Z2299,Z5958,Z2299,Z2299⟩,⟨(R (R Z3312 u96 96) u124 124),Z7079,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z710 15),(R Z5098 u27 27),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1694 65),(R (R (R Z5507 u27 27) u63 63) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2572,(R Z6230 u64 64),Z2572,Z2572⟩,⟨Z3641,(R Z7376 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3947 u112 112),(R Z7611 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5229 u23 23) u29 29) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,(R Z5691 u112 112),Z1965,Z1965⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6606,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4419 u29 29) u63 63),Z7763,(R u4 Z351 4)⟩,⟨Z1224,(R Z5336 u29 29),Z1224,Z1224⟩,⟨Z2194,(R Z5811 u124 124),Z2194,Z2194⟩,⟨(R u121 Z3036 121),Z6911,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4680 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1413 32),(R (R Z5447 u27 27) u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2348,(R Z6026 u64 64),Z2348,Z2348⟩,⟨Z3372,Z7165,Z3372,Z3372⟩⟩,⟨⟨Z758,Z5129,Z758,Z758⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5546 u29 29) u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2662,Z6298,Z2662,Z2662⟩,⟨Z3707,Z7429,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4198 u23 23) u29 29),Z7673,(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z5275 u23 23) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2014 103),(R (R Z5755 u106 106) u114 114),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2901,(R Z6670 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z395 1),(R Z4512 u63 63),(R Z7836 u64 64),(R u1 Z395 1)⟩,⟨(R u121 Z1277 121),(R (R Z5376 u106 106) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z5828,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6944,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z644,(R (R Z4727 u63 63) u124 124),Z644,Z644⟩,⟨(R u32 Z1511 32),(R Z5473 u27 27),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2401,Z6094,Z2401,Z2401⟩,⟨Z3427,Z7200,Z3427,Z3427⟩⟩,⟨⟨Z864,Z5157,Z864,Z864⟩,⟨Z1818,(R Z5562 u29 29),Z1818,Z1818⟩,⟨(R (R Z2716 u114 114) u124 124),Z6362,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3737,Z7450,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,Z7486,(R u65 Z24 65)⟩,⟨(R Z941 u27 27),(R Z5181 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1864 68),(R Z5582 u29 29),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z6454,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,(R Z4302 u124 124),Z7707,Z225⟩,⟨Z1123,(R (R (R Z5302 u23 23) u63 63) u114 114),Z1123,Z1123⟩,⟨(R u103 Z2059 103),(R (R (R Z5776 u106 106) u114 114) u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2933 121),Z6789,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4592,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1329,(R (R Z5402 u63 63) u112 112),Z1329,Z1329⟩,⟨Z2258,(R (R Z5857 u114 114) u124 124),Z2258,Z2258⟩,⟨Z3208,(R Z7033 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z697 78),(R Z5081 u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R (R Z5495 u27 27) u114 114),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨(R Z2475 u64 64),Z6178,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3601,(R Z7292 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3864,(R Z7530 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R (R (R Z5212 u23 23) u27 27) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R Z5677 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2787 117),Z6526,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z281,(R (R Z4368 u27 27) u63 63),(R Z7732 u64 64),Z281⟩,⟨(R Z1180 u95 95),(R Z5322 u27 27),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2131 u106 106),Z5794,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2950 57),Z6845,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4651 u112 112) u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1381,(R (R Z5422 u27 27) u29 29),Z1381,Z1381⟩,⟨Z2320,Z5974,Z2320,Z2320⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7107,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z714 15),(R Z5103 u29 29),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1706,(R Z5524 u29 29),Z1706,Z1706⟩,⟨Z2582,Z6246,Z2582,Z2582⟩,⟨Z3647,(R Z7394 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4128,Z7639,(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5234 u23 23) u29 29) u63 63),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,(R (R Z5695 u114 114) u124 124),Z1972,Z1972⟩,⟨Z2878,Z6622,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),Z4484,(R Z7802 u64 64),(R u68 Z365 68)⟩,⟨(R Z1233 u96 96),(R Z5353 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2210,(R Z5816 u63 63),Z2210,Z2210⟩,⟨(R u121 Z3040 121),(R Z6916 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4690 u63 63) u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1441 u96 96),(R (R Z5451 u27 27) u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2353,Z6042,Z2353,Z2353⟩,⟨Z3378,Z7177,Z3378,Z3378⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5134,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1787 u39 39),(R (R (R Z5550 u29 29) u63 63) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2668,Z6318,Z2668,Z2668⟩,⟨Z3713,(R Z7433 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4242 u23 23) u124 124),(R Z7677 u64 64),(R u68 Z170 68)⟩,⟨Z1088,(R (R Z5282 u23 23) u124 124),Z1088,Z1088⟩,⟨(R u103 Z2024 103),(R Z5759 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2905,(R Z6686 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4562 u106 106) u112 112),Z7843,(R u65 Z415 65)⟩,⟨Z1293,Z5382,Z1293,Z1293⟩,⟨Z2234,(R Z5835 u124 124),Z2234,Z2234⟩,⟨Z3158,(R Z6970 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z681 78),(R Z4731 u63 63),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1525 u14 14) u29 29),(R Z5477 u27 27),(R (R Z1525 u14 14) u29 29),(R (R Z1525 u14 14) u29 29)⟩,⟨(R u15 Z2414 15),Z6110,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3489,Z7235,Z3489,Z3489⟩⟩,⟨⟨Z879,(R Z5162 u124 124),Z879,Z879⟩,⟨(R u4 Z1828 4),(R (R (R Z5566 u29 29) u112 112) u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z6382,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3758,Z7465,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3763,Z7474,(R u1 Z10 1)⟩,⟨Z891,Z5168,Z891,Z891⟩,⟨(R u4 Z1837 4),(R (R (R Z5571 u29 29) u63 63) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),Z6402,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4252 u23 23) u63 63),Z7682,(R u1 Z176 1)⟩,⟨Z1100,(R Z5290 u23 23),Z1100,Z1100⟩,⟨(R u103 Z2029 103),(R (R Z5765 u106 106) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2910,(R Z6700 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4568 u106 106) u114 114),(R Z7850 u64 64),(R u65 Z427 65)⟩,⟨Z1302,(R Z5390 u112 112),Z1302,Z1302⟩,⟨Z2239,(R (R (R Z5840 u112 112) u114 114) u124 124),Z2239,Z2239⟩,⟨(R Z3182 u64 64),Z6984,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5063 u23 23) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1535,(R (R Z5482 u27 27) u114 114),Z1535,Z1535⟩,⟨(R (R Z2450 u79 79) u112 112),Z6130,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3500,(R Z7247 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,Z7502,(R u65 Z29 65)⟩,⟨Z954,(R Z5192 u63 63),Z954,Z954⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5663 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2756 53),Z6478,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z251,(R (R Z4314 u27 27) u29 29),Z7719,Z251⟩,⟨Z1128,(R (R Z5309 u23 23) u63 63),Z1128,Z1128⟩,⟨(R Z2082 u112 112),(R Z5781 u106 106),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2939 121),(R Z6805 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4604,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1334,Z5408,Z1334,Z1334⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5865 u63 63),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3258,Z7048,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5088 u27 27) u29 29),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1623 32),(R (R Z5500 u27 27) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6202,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3616,(R Z7306 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,(R Z7563 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5220 u23 23) u27 27),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1946,Z5682,Z1946,Z1946⟩,⟨(R u117 Z2833 117),Z6550,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4398 u29 29) u114 114),Z7756,(R u4 Z335 4)⟩,⟨(R u32 Z1197 32),(R Z5328 u29 29),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2154,(R Z5800 u112 112),Z2154,Z2154⟩,⟨(R u57 Z2955 57),Z6898,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4662 u112 112) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1391,(R (R Z5427 u27 27) u29 29),Z1391,Z1391⟩,⟨Z2336,Z5998,Z2336,Z2336⟩,⟨Z3341,Z7124,Z3341,Z3341⟩⟩,⟨⟨(R u31 (R u15 Z719 15) 31),(R (R Z5109 u29 29) u114 114),(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨Z1726,(R (R Z5529 u29 29) u124 124),Z1726,Z1726⟩,⟨Z2639,Z6270,Z2639,Z2639⟩,⟨Z3675,Z7406,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4178 u124 124),Z7648,(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R Z5257 u23 23) u63 63),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2004 103),(R Z5701 u63 63),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2885 u64 64),Z6642,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4496,(R Z7817 u64 64),(R u68 Z373 68)⟩,⟨(R (R Z1256 u27 27) u29 29),Z5359,(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨Z2220,(R Z5821 u112 112),Z2220,Z2220⟩,⟨(R Z3074 u64 64),Z6932,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z599,(R Z4705 u63 63),Z599,Z599⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5466 u27 27) u106 106) u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2362,Z6062,Z2362,Z2362⟩,⟨Z3413,Z7190,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z819 1),(R Z5149 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u103 Z1797 103),(R Z5555 u29 29),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2681,Z6338,Z2681,Z2681⟩,⟨Z3725,Z7440,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R Z7478 u64 64),(R u1 Z14 1)⟩,⟨Z911,(R (R Z5172 u112 112) u114 114),Z911,Z911⟩,⟨(R u68 Z1853 68),(R (R Z5575 u29 29) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),Z6422,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4275 u106 106),(R Z7686 u64 64),(R u65 Z207 65)⟩,⟨Z1113,(R (R (R Z5295 u23 23) u112 112) u124 124),Z1113,Z1113⟩,⟨Z2046,(R (R Z5769 u106 106) u112 112),Z2046,Z2046⟩,⟨(R u57 Z2921 57),Z6717,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z436,(R (R Z4580 u106 106) u124 124),Z436,Z436⟩,⟨Z1316,(R Z5394 u124 124),Z1316,Z1316⟩,⟨Z2243,(R (R Z5846 u63 63) u112 112),Z2243,Z2243⟩,⟨Z3198,Z6998,Z3198,Z3198⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z5072 u23 23) u63 63),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1545 78),(R (R Z5487 u27 27) u63 63),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2459,Z6150,Z2459,Z2459⟩,⟨Z3534,(R Z7282 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,Z7510,(R u65 Z33 65)⟩,⟨Z964,(R Z5200 u23 23),Z964,Z964⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5667 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2760 53),(R Z6492 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4338 u27 27),Z7724,(R u78 Z263 78)⟩,⟨Z1162,(R (R Z5313 u27 27) u29 29),Z1162,Z1162⟩,⟨(R u57 Z2095 57),(R (R Z5786 u106 106) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z6826,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z535,(R Z4619 u63 63),Z535,Z535⟩,⟨Z1338,Z5413,Z1338,Z1338⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5871 u63 63),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3263 u95 95),Z7072,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u15 Z707 15),(R Z5094 u27 27),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1680,(R Z5504 u27 27),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6218,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3633,Z7349,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R Z7577 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5226 u23 23) u29 29),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1952,(R Z5686 u63 63),Z1952,Z1952⟩,⟨(R u117 Z2843 117),(R Z6566 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4416 u29 29),Z7760,(R u4 Z345 4)⟩,⟨Z1215,(R (R Z5333 u29 29) u112 112),Z1215,Z1215⟩,⟨Z2161,(R (R Z5806 u63 63) u114 114),Z2161,Z2161⟩,⟨(R u57 Z3001 57),Z6905,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4672 u63 63) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1406 32),(R (R Z5444 u27 27) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2345,Z6014,Z2345,Z2345⟩,⟨Z3355,(R Z7136 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z723 15),(R Z5113 u29 29),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1736,(R (R Z5543 u29 29) u106 106),Z1736,Z1736⟩,⟨Z2659,Z6286,Z2659,Z2659⟩,⟨Z3691,Z7423,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4188 u63 63),Z7663,(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5271 u23 23) u106 106) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2010 103),(R (R Z5706 u63 63) u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2897,Z6658,Z2897,Z2897⟩⟩,⟨⟨Z387,(R Z4509 u63 63),(R Z7832 u64 64),Z387⟩,⟨(R u121 Z1271 121),(R Z5373 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,(R (R Z5825 u114 114) u124 124),Z2224,Z2224⟩,⟨(R Z3078 u64 64),Z6940,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4720 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1498,(R (R (R Z5470 u27 27) u106 106) u124 124),Z1498,Z1498⟩,⟨(R u78 Z2384 78),Z6082,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3420,Z7197,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5154 u106 106) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R (R Z5559 u29 29) u112 112),Z1805,Z1805⟩,⟨(R (R Z2713 u114 114) u124 124),Z6350,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3732,Z7447,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7482 u64 64),(R u65 Z21 65)⟩,⟨(R Z916 u114 114),(R (R Z5177 u63 63) u112 112),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1860 68),(R Z5579 u29 29),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z6442,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4295,Z7693,(R u65 Z214 65)⟩,⟨Z1118,(R (R Z5299 u23 23) u114 114),Z1118,Z1118⟩,⟨(R Z2055 u39 39),(R (R (R Z5773 u63 63) u106 106) u112 112),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2930 121),(R Z6763 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4586 u63 63) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1326,(R Z5399 u112 112),Z1326,Z1326⟩,⟨Z2254,(R (R Z5852 u63 63) u112 112),Z2254,Z2254⟩,⟨Z3205,(R Z7026 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z694 78),(R Z5078 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 (R u31 Z1608 31) 32),(R (R Z5492 u27 27) u112 112),(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨Z2467,(R Z6166 u64 64),Z2467,Z2467⟩,⟨Z3568,(R Z7289 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R Z7521 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,(R (R Z5205 u23 23) u124 124),Z969,Z969⟩,⟨(R u117 Z1917 117),(R (R Z5671 u63 63) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2781 117),Z6510,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z270,(R Z4362 u27 27),Z7728,Z270⟩,⟨(R Z1177 u95 95),(R Z5319 u27 27),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2125 121),Z5791,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6833,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4644,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1375,(R Z5417 u63 63),Z1375,Z1375⟩,⟨Z2316,Z5962,Z2316,Z2316⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7083,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R (R Z5099 u27 27) u124 124),(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u65 Z1698 65),(R (R Z5508 u27 27) u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2574,Z6234,Z2574,Z2574⟩,⟨Z3642,Z7389,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4122 u23 23),(R Z7626 u64 64),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R (R Z5231 u23 23) u29 29),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,(R (R Z5692 u63 63) u112 112),Z1966,Z1966⟩,⟨(R u117 Z2847 117),Z6610,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4476 u106 106),(R Z7765 u64 64),(R u4 Z352 4)⟩,⟨(R Z1229 u96 96),(R (R Z5337 u29 29) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,(R Z5813 u63 63),Z2196,Z2196⟩,⟨(R u121 Z3037 121),Z6912,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4682 u114 114) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u27 27),(R (R Z5448 u27 27) u114 114),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2349,Z6030,Z2349,Z2349⟩,⟨Z3373,(R Z7166 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z765 15),Z5130,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5547 u29 29) u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2665,Z6302,Z2665,Z2665⟩,⟨Z3708,Z7430,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4220 u23 23),Z7674,(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5276 u23 23) u63 63) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2018 103),(R Z5756 u106 106),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2902,Z6674,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z398 1),(R Z4556 u106 106),Z7837,(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z5379 u106 106) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z5830,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6945 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4728 u63 63) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1513 32),(R (R Z5474 u27 27) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2402,(R Z6098 u64 64),Z2402,Z2402⟩,⟨Z3430,(R Z7201 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z873,(R Z5158 u112 112),Z873,Z873⟩,⟨(R u4 Z1822 4),(R (R Z5563 u29 29) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2717 u124 124),Z6370,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3738,(R Z7452 u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R Z7487 u64 64),(R u65 Z25 65)⟩,⟨(R (R Z942 u23 23) u27 27),(R (R Z5182 u63 63) u114 114),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z1865,(R (R Z5583 u29 29) u63 63),Z1865,Z1865⟩,⟨(R u117 Z2752 117),Z6462,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,(R Z4303 u124 124),Z7708,Z228⟩,⟨Z1124,(R Z5303 u23 23),Z1124,Z1124⟩,⟨(R u103 Z2062 103),(R (R Z5777 u106 106) u114 114),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2934 121),Z6790,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4596 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1330,(R Z5403 u114 114),Z1330,Z1330⟩,⟨Z2264,(R (R Z5859 u63 63) u114 114),Z2264,Z2264⟩,⟨Z3209,Z7034,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z698 78),(R Z5082 u114 114),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R (R (R Z5496 u27 27) u114 114) u124 124),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨(R Z2477 u64 64),Z6182,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3602,Z7296,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,(R Z7551 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5213 u23 23) u27 27),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,Z5678,Z1939,Z1939⟩,⟨(R u117 Z2788 117),(R Z6530 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z304 u23 23) u39 39),(R (R Z4382 u29 29) u106 106),(R Z7747 u64 64),(R (R Z304 u23 23) u39 39)⟩,⟨(R Z1181 u95 95),(R Z5323 u27 27),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2145,(R Z5795 u63 63),Z2145,Z2145⟩,⟨(R u57 Z2951 57),(R Z6847 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4652 u112 112) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1387,(R (R Z5423 u27 27) u29 29),Z1387,Z1387⟩,⟨Z2322,Z5978,Z2322,Z2322⟩,⟨Z3321,Z7108,Z3321,Z3321⟩⟩,⟨⟨(R u31 (R u15 Z715 15) 31),(R (R Z5105 u29 29) u106 106),(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨Z1712,(R (R Z5525 u29 29) u112 112),Z1712,Z1712⟩,⟨Z2585,Z6250,Z2585,Z2585⟩,⟨Z3649,(R Z7396 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4142,Z7640,(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R (R Z5248 u23 23) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,(R (R Z5697 u63 63) u114 114),Z1973,Z1973⟩,⟨(R Z2880 u64 64),(R Z6626 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4488 u112 112),Z7810,(R u68 Z366 68)⟩,⟨(R Z1234 u96 96),Z5354,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2212,(R (R Z5817 u112 112) u114 114),Z2212,Z2212⟩,⟨(R u121 Z3041 121),Z6917,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4691 u63 63) u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5452 u27 27),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2354,Z6046,Z2354,Z2354⟩,⟨Z3380,Z7182,Z3380,Z3380⟩⟩,⟨⟨(R u32 Z777 32),(R Z5135 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1788 u39 39),(R Z5551 u29 29),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2671,Z6322,Z2671,Z2671⟩,⟨Z3715,Z7434,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4246 u23 23),Z7678,(R u68 Z171 68)⟩,⟨Z1090,(R (R Z5284 u23 23) u63 63),Z1090,Z1090⟩,⟨(R u103 Z2025 103),(R (R Z5760 u63 63) u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2906,(R Z6687 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4563 u106 106) u112 112),Z7844,(R u65 Z418 65)⟩,⟨Z1294,(R Z5383 u112 112),Z1294,Z1294⟩,⟨Z2235,(R (R Z5836 u63 63) u124 124),Z2235,Z2235⟩,⟨Z3175,Z6977,Z3175,Z3175⟩⟩,⟨⟨(R u78 Z682 78),(R Z4732 u63 63),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1531,(R (R Z5478 u27 27) u124 124),Z1531,Z1531⟩,⟨(R u103 Z2438 103),Z6114,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3491,(R Z7237 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z882,(R Z5164 u63 63),Z882,Z882⟩,⟨(R u4 Z1831 4),(R (R Z5567 u29 29) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),Z6386,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3759,Z7466,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36349 ok36349)
