import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s22787 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116553870327836) (lf 155653) (lf 155653)) (node (lf 3959775243) (lf 127558583697422) (lf 3959775243) (lf 3959775243)) (node (lf 14698586323) (lf 1044925284241145888) (lf 14698586323) (lf 14698586323)) (lf 3195157)) (node (node (lf 1400971) (lf 963857188387471390) (lf 1400971) (lf 1400971)) (node (lf 483379) (lf 7969714092754625363980) (lf 483379) (lf 483379)) (node (lf 1558312547387064394) (lf 120958090723376) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3457381)) (node (node (lf 954862087250813060) (lf 8043744282121173909550) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 68723570810925) (lf 6125057700878335901710) (lf 68723570810925) (lf 68723570810925)) (lf 909421) (lf 981871589245796382)) (node (node (lf 14966579343) (lf 1035930177333149754) (lf 14966579343) (lf 14966579343)) (node (lf 13490512069) (lf 6936804515414115024916) (lf 13490512069) (lf 13490512069)) (lf 2007251) (lf 116556554731527))) (node (node (node (lf 1335443) (lf 126452293746716) (lf 1335443) (lf 1335443)) (node (lf 90671650296583557193433100) (lf 124809469231136) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510599237829) (lf 1044936279357587488) (lf 121510599237829) (lf 121510599237829)) (lf 3457327)) (node (node (lf 81605370723237347941498886) (lf 810742496161595436) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337364) (lf 990893082486964236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038111) (lf 127558248497208) (lf 14967038111) (lf 14967038111)) (lf 3391859)) (node (node (lf 5972893719) (lf 8043699249423435006004) (lf 5972893719) (lf 5972893719)) (node (lf 69823216607263) (lf 846754799432466446) (lf 69823216607263) (lf 69823216607263)) (lf 1958115) (lf 94566926286892)) (node (node (lf 12013854883) (lf 1035940072803582028) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 990910675210141716) (lf 14698504387) (lf 14698504387)) (lf 958517) (lf 9060712548))) (node (node (node (lf 1171591) (lf 7895990176750040891422) (lf 1171591) (lf 1171591)) (node (lf 8707709974640019669132) (lf 120960775381080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1540279456911474758) (lf 7674737335355692335136) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 3293509)) (node (node (lf 3288604689) (lf 963864886579478572) (lf 3288604689) (lf 3288604689)) (node (lf 3825623063) (lf 7969930265536739541004) (lf 3825623063) (lf 3825623063)) (node (lf 1712289) (lf 122059749982270) (lf 1712289) (lf 1712289)) (lf 3506557)) (node (node (lf 7969822190145161576596) (lf 981883683269722164) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8338874188302428700867) (lf 122060555796494) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7315693613) (lf 981883683873701940)) (node (node (lf 127005338443943) (lf 963886876946251860) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960629957) (lf 6125057705276382412822) (lf 130306960629957) (lf 130306960629957)) (lf 1040507) (lf 810742494416699420))) (node (node (node (lf 1253521) (lf 918821190637289502) (lf 1253521) (lf 1253521)) (node (lf 1071952929991475342) (lf 5534689831825006821388) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061472918) (lf 1044936279626022948) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424599)) (node (node (lf 12013707411) (lf 837765194913890350) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 6936651389728249266190) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 131407277777063) (lf 1044953874765119568) (lf 131407277777063) (lf 131407277777063)) (lf 98965106622492)) (node (node (lf 33537050976269) (lf 102262903521338) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687948871) (lf 7674566191972782178324) (lf 56630687948871) (lf 56630687948871)) (lf 7449731119) (lf 981896877879017548)) (node (node (lf 12416524455) (lf 119855223963738) (lf 12416524455) (lf 12416524455)) (node (lf 5436465169) (lf 846759197478977558) (lf 5436465169) (lf 5436465169)) (lf 3260675) (lf 98964368424988)))) (node (node (node (node (lf 155659) (lf 116554944118812) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 1022405086409916438) (lf 11611234443) (lf 11611234443)) (node (lf 14430134467) (lf 1044926383752790048) (lf 14430134467) (lf 14430134467)) (lf 3490077)) (node (node (lf 42334217805837) (lf 981871588507598878) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 6789140486433576091660) (lf 12148170915) (lf 12148170915)) (node (lf 14967087323) (lf 1044942877501194288) (lf 14967087323) (lf 14967087323)) (lf 3457383)) (node (node (lf 118207768879251) (lf 981880382990008366) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107373) (lf 6494001589552452780046) (lf 12685107373) (lf 12685107373)) (lf 909411) (lf 86869740339207)) (node (node (lf 1297054836638023696) (lf 112158642389068) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14027399365) (lf 999900282278576148) (lf 14027399365) (lf 14027399365)) (lf 2023635) (lf 117656670470230))) (node (node (node (lf 106501) (lf 6862963501421172195358) (lf 106501) (lf 106501)) (node (lf 90673421238059478307602444) (lf 138003474677808) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 134705007206597) (lf 1044938478380875808) (lf 134705007206597) (lf 134705007206597)) (lf 3424565)) (node (node (lf 6420178585566483398790) (lf 837764093925867564) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 7969840193544191967244) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 990906279847919676) (lf 1827037) (lf 1827037)) (lf 3375481)) (node (node (lf 3825475609) (lf 981883680853704756) (lf 3825475609) (lf 3825475609)) (node (lf 1515697) (lf 122055320649742) (lf 1515697) (lf 1515697)) (lf 1859787) (lf 837765197128482862)) (node (node (lf 88253503491431971867082756) (lf 116556688949326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 127558248202260) (lf 44535388872717) (lf 44535388872717)) (lf 7852564533) (lf 8456732677))) (node (node (node (lf 598023) (lf 6862999530218191224862) (lf 598023) (lf 598023)) (node (lf 26941189316623) (lf 15571116252) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804653084887) (lf 7969930276531855818784) (lf 135804653084887) (lf 135804653084887)) (lf 3440973)) (node (node (lf 10805715087) (lf 981879285223211052) (lf 10805715087) (lf 10805715087)) (node (lf 3422871575) (lf 990910674673270796) (lf 3422871575) (lf 3422871575)) (node (lf 811075) (lf 7674737355146901635140) (lf 811075) (lf 811075)) (lf 3408255)) (node (node (lf 14698143883) (lf 98964503232564) (lf 14698143883) (lf 14698143883)) (node (lf 55531042086981) (lf 6789077440436839301140) (lf 55531042086981) (lf 55531042086981)) (lf 15906480301) (lf 918836587491065914)) (node (node (lf 1035920284480454790) (lf 116556689080404) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8117504253868195217548) (lf 7674593214670058078230) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056379) (lf 954857684640038940))) (node (node (node (lf 1646745) (lf 918821192113684510) (lf 1646745) (lf 1646745)) (node (lf 3288719377) (lf 7969660049559096819724) (lf 3288719377) (lf 3288719377)) (node (lf 5973401673) (lf 1044931881713664038) (lf 5973401673) (lf 5973401673)) (lf 3342681)) (node (node (lf 1466515) (lf 8043699246124900122670) (lf 1466515) (lf 1466515)) (node (lf 11585104751532957909034) (lf 1044917586451677198) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 131407143297191) (lf 127558114541656) (lf 131407143297191) (lf 131407143297191)) (lf 119855827861532)) (node (node (lf 1302559) (lf 954865383906115642) (lf 1302559) (lf 1302559)) (node (lf 127008023060679) (lf 1044923084412551188) (lf 127008023060679) (lf 127008023060679)) (lf 202317522370608) (lf 112159112544332)) (node (node (lf 15637749925) (lf 126452159529060) (lf 15637749925) (lf 15637749925)) (node (lf 14027432137) (lf 122055857520662) (lf 14027432137) (lf 14027432137)) (lf 3383707) (lf 954865381221548060)))) (node (node (node (node (lf 1335429) (lf 117656200593436) (lf 1335429) (lf 1335429)) (node (lf 12550758563) (lf 1022407286104293408) (lf 12550758563) (lf 12550758563)) (node (lf 48933972369477) (lf 990888685782564896) (lf 48933972369477) (lf 48933972369477)) (lf 3211553)) (node (node (lf 112711552835723) (lf 86869875130398) (lf 112711552835723) (lf 112711552835723)) (node (lf 837768498751226002) (lf 6789194529629104635916) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9224371956933029675210) (lf 1044949474571059248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3539307)) (node (node (lf 7895918115861830975622) (lf 95665833934894) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341791) (lf 990883187016384526) (lf 4228341791) (lf 4228341791)) (lf 811051) (lf 86870479323166)) (node (node (lf 1319057) (lf 963882477154910284) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 1044938477575569428) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 117656200593413))) (node (node (node (lf 1155205) (lf 774706004037566494) (lf 1155205) (lf 1155205)) (node (lf 130304007577765) (lf 127558584074300) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117540287063797563540) (lf 972865486348337184) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3359035)) (node (node (lf 783713206178758790) (lf 918828890305691692) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 936825693676224524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826977) (lf 127558114312252) (lf 1826977) (lf 1826977)) (lf 3473785)) (node (node (lf 10805780631) (lf 954862085371232308) (lf 10805780631) (lf 10805780631)) (node (lf 1597507) (lf 1044942875219492878) (lf 1597507) (lf 1597507)) (lf 1663147) (lf 95666437914670)) (node (node (lf 6641602578041397330052) (lf 1035947767908483150) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082885) (lf 6936696430122569564182) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975) (lf 837756396002066460))) (node (node (node (lf 1187975) (lf 810734802667208734) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 6493893502061884063756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211661586583) (lf 990910676015448096) (lf 118211661586583) (lf 118211661586583)) (lf 3244369)) (node (node (lf 11879456909) (lf 6862999539014284247086) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 5903624714399380570126) (lf 1515577) (lf 1515577)) (node (lf 13134604257418382426180) (lf 1044949475913236548) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3539327)) (node (node (lf 102265185779850) (lf 8043699252721969889338) (lf 102265185779850) (lf 102265185779850)) (node (lf 117111747322053) (lf 999881590580625428) (lf 117111747322053) (lf 117111747322053)) (lf 1040495) (lf 963872583899070522)) (node (node (lf 2751782949) (lf 981902374833176662) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898083468) (lf 7674638250666331865110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1711436586065690684) (lf 94566456066076))) (node (node (node (lf 1006739467) (lf 954849988058923038) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 6124994649384040972300) (lf 11879702697) (lf 11879702697)) (node (lf 12691760790363645214744) (lf 1044936279760240678) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3473755)) (node (node (lf 83417800140907063963435012) (lf 963865983540903982) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 6936696425724523053070) (lf 1548349) (lf 1548349)) (lf 9076843046387410583718) (lf 8926511132)) (node (node (lf 34636696838159) (lf 963872583160873018) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466154191170060422) (lf 1044925283435839508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 958515) (lf 8926298190)) (node (node (lf 8560118009301034123428) (lf 1022405085738827788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839167571) (lf 999913476552523798) (lf 5839167571) (lf 5839167571)) (lf 3260681) (lf 102262903357468)))) (node (node (node (node (lf 1597575) (lf 126450683117596) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 1022425977802244128) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486623764) (lf 7674674284960909033504) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3309861)) (node (node (lf 918828891447050372) (lf 6862972516317008347180) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538930286613) (lf 999895883695128588) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832804045) (lf 120958627594296) (lf 14832804045) (lf 14832804045)) (lf 3441009)) (node (node (lf 1253401) (lf 837768495059386420) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 990888684574605326) (lf 69823216705567) (lf 69823216705567)) (lf 1941731) (lf 94566926106668)) (node (node (lf 3422855203) (lf 981896877275037772) (lf 3422855203) (lf 3422855203)) (node (lf 5302214667) (lf 127553281441812) (lf 5302214667) (lf 5302214667)) (lf 2007157) (lf 119855089664007))) (node (node (node (lf 122887) (lf 6862972508620426952734) (lf 122887) (lf 122887)) (node (lf 6936768500368374268044) (lf 124809469542470) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834291348) (lf 7305793446681575456800) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3522875)) (node (node (lf 5435957263) (lf 94566322126892) (lf 5435957263) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 1044942875085275148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832771233) (lf 936857579513495614) (lf 14832771233) (lf 14832771233)) (lf 3391869)) (node (node (lf 12416393365) (lf 963869284760207412) (lf 12416393365) (lf 12416393365)) (node (lf 13624713411) (lf 1044943974731137038) (lf 13624713411) (lf 13624713411)) (lf 893005) (lf 98964972617780)) (node (node (lf 1368103) (lf 8456536142) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 7969714098252183502870) (lf 121510062301381) (lf 121510062301381)) (lf 206715971371064) (lf 981871586225405980))) (node (node (node (lf 1187973) (lf 7896044219945569435678) (lf 1187973) (lf 1187973)) (node (lf 792729753094504590) (lf 7969633027961332547596) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9076798002144061571270) (lf 127558114082848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3473749)) (node (node (lf 1204243) (lf 810743598760230958) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 666610814337318926) (lf 12416622761) (lf 12416622761)) (node (lf 1612349146651181126) (lf 990910678565584966) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 94567060045852)) (node (node (lf 119859250872458) (lf 963872580610670650) (lf 119859250872458) (lf 119859250872458)) (node (lf 954875284410613892) (lf 6789122476433113088020) (lf 954875284410613892) (lf 954875284410613892)) (lf 7449927759) (lf 102263507894330)) (node (node (lf 3825541157) (lf 1035945570495938646) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758551566) (lf 828744798969462806) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 210015244730430) (lf 98961281417244))) (node (node (node (lf 13624254603) (lf 86869874950174) (lf 13624254603) (lf 13624254603)) (node (lf 797232803100295312) (lf 1044917586317459468) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564368585) (lf 7674674293757002055728) (lf 14564368585) (lf 14564368585)) (lf 3514795)) (node (node (lf 117110136316053) (lf 95665967972398) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064438813) (lf 7969714093854136991758) (lf 33539064438813) (lf 33539064438813)) (lf 128108541313192) (lf 783713199668314119)) (node (node (lf 10805829775) (lf 1035930175722520634) (lf 10805829775) (lf 10805829775)) (node (lf 5973286983) (lf 7674638249566820237332) (lf 5973286983) (lf 5973286983)) (lf 13651140117477859147826) (lf 9060728910)) (node (node (lf 3959791659) (lf 1022408384407977998) (lf 3959791659) (lf 3959791659)) (node (lf 5839151123) (lf 6493992592248802672672) (lf 5839151123) (lf 5839151123)) (lf 3162383) (lf 963882476215304220))))) (node (node (node (node (node (lf 90119) (lf 6711525404) (lf 90119) (lf 90119)) (node (lf 11745468587) (lf 1022405086275698708) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 747685503234785312) (lf 14295916739) (lf 14295916739)) (lf 3277077)) (node (node (lf 1663115) (lf 963857189998084126) (lf 1663115) (lf 1663115)) (node (lf 417827) (lf 990879888347234316) (lf 417827) (lf 417827)) (node (lf 190223699632210) (lf 122057602351152) (lf 190223699632210) (lf 190223699632210)) (lf 3359079)) (node (node (lf 1237015) (lf 963865984480493614) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 738668408375377934) (lf 68723570810909) (lf 68723570810909)) (lf 893027) (lf 1035914782559158279)) (node (node (lf 999887088878010510) (lf 102263038115898) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14027399367) (lf 7674674278363839266836) (lf 14027399367) (lf 14027399367)) (lf 2007219) (lf 116556688949253))) (node (node (node (lf 1597587) (lf 8456732700) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 127558583844896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134705007239381) (lf 846764695037116448) (lf 134705007239381) (lf 134705007239381)) (lf 3244337)) (node (node (lf 81605370723245044590043142) (lf 8043591158634331406380) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 101716973740197) (lf 999900281741705228) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245099679) (lf 120958896029756) (lf 122610245099679) (lf 122610245099679)) (lf 3424627)) (node (node (lf 2214797333) (lf 8486421107193269551156) (lf 2214797333) (lf 2214797333)) (node (lf 1548473) (lf 999902480899211278) (lf 1548473) (lf 1548473)) (lf 2056431) (lf 94566926483500)) (node (node (lf 8338730055520019054755) (lf 1035940072937799756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 999917874464882708) (lf 14698504331) (lf 14698504331)) (lf 8389566565) (lf 8926511204))) (node (node (node (lf 1237127) (lf 8486285987109820284958) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 124809469689944) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1540279456911474710) (lf 7969885240535582031904) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 3342661)) (node (node (lf 5436088337) (lf 963864886713696300) (lf 5436088337) (lf 5436088337)) (node (lf 4228325415) (lf 990906276626694156) (lf 4228325415) (lf 4228325415)) (node (lf 999920078052524192) (lf 122060286918718) (lf 999920078052524192) (lf 999920078052524192)) (lf 3539325)) (node (node (lf 12550660243) (lf 98964368818228) (lf 12550660243) (lf 12550660243)) (node (lf 1613893) (lf 127558248153102) (lf 1613893) (lf 1613893)) (lf 8389501005) (lf 98964972994612)) (node (node (lf 127005338427555) (lf 981901275321548884) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793800333) (lf 738672806421889046) (lf 121509793800333) (lf 121509793800333)) (lf 1007707) (lf 837764092583575580))) (node (node (node (lf 1384593) (lf 7822338308443889827870) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 6051198665889813790732) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 990895283120865316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227993)) (node (node (lf 14161191059) (lf 837765196524503086) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751533025091634) (lf 675618013592076302) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135805324288199) (lf 122060556337232) (lf 135805324288199) (lf 135805324288199)) (lf 102263641554972)) (node (node (lf 1279055281669775380) (lf 102263037739066) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 98531217821732469624815622) (lf 7969714097152671875092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911023) (lf 112159112331340)) (node (node (lf 15637749927) (lf 1035947769384976474) (lf 15637749927) (lf 15637749927)) (node (lf 5436448841) (lf 999902481436082198) (lf 5436448841) (lf 5436448841)) (lf 3326211) (lf 98964502642716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116556554731548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 972859989528608790) (lf 11745452195) (lf 11745452195)) (node (lf 14430134419) (lf 6789194540624220913696) (lf 14430134419) (lf 14430134419)) (lf 3490079)) (node (node (lf 80999653353768227677749252) (lf 981871588641816606) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 7231862344203410636812) (lf 12148170899) (lf 12148170899)) (node (lf 14832853203) (lf 990900781484392496) (lf 14832853203) (lf 14832853203)) (lf 3359083)) (node (node (lf 118208171548823) (lf 981880384600621102) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 6789149494732342476814) (lf 12685058221) (lf 12685058221)) (lf 909387) (lf 86870479306782)) (node (node (lf 1297054836503805968) (lf 954875277900152908) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14564270277) (lf 1044936278552281108) (lf 14564270277) (lf 14564270277)) (lf 2023603) (lf 117656066375685))) (node (node (node (lf 172037) (lf 7527046288075924013086) (lf 172037) (lf 172037)) (node (lf 103915460059301) (lf 127558583975984) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330671253) (lf 882793492458749984) (lf 121510330671253) (lf 121510330671253)) (lf 3506485)) (node (node (lf 711647915559436422) (lf 837764095402262572) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447589) (lf 990895281510252556) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967087265) (lf 999913479102660668) (lf 14967087265) (lf 14967087265)) (lf 3408249)) (node (node (lf 5972959257) (lf 1035926877187457076) (lf 5972959257) (lf 5972959257)) (node (lf 1515681) (lf 127552878788622) (lf 1515681) (lf 1515681)) (lf 1859755) (lf 918829990421299246)) (node (node (lf 95119098552483) (lf 117654455763022) (lf 95119098552483) (lf 95119098552483)) (node (lf 12249124497688531386436) (lf 6125039690877872898070) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7852433461) (lf 8926511228))) (node (node (node (lf 335889) (lf 7527082316872943042590) (lf 335889) (lf 335889)) (node (lf 34637904994319) (lf 15571116254) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441649815) (lf 990906277968871456) (lf 119311441649815) (lf 119311441649815)) (lf 3457357)) (node (node (lf 11879456911) (lf 94566322307116) (lf 11879456911) (lf 11879456911)) (node (lf 4228177943) (lf 122060555780108) (lf 4228177943) (lf 4228177943)) (node (lf 1892579) (lf 999907982081310788) (lf 1892579) (lf 1892579)) (lf 3441023)) (node (node (lf 14698373279) (lf 918836583800078394) (lf 14698373279) (lf 14698373279)) (node (lf 97926090784102505085681668) (lf 675621312126959636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906472108) (lf 102263507501114)) (node (node (lf 1035923583082487942) (lf 1035944470984310868) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707800064226900869260) (lf 990883187553255446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1711436586065756268) (lf 963864884028997660))) (node (node (node (lf 1646761) (lf 8486421095098641645598) (lf 1646761) (lf 1646761)) (node (lf 3288703017) (lf 990873291277369356) (lf 3288703017) (lf 3288703017)) (node (lf 5973401625) (lf 6936804525309719674918) (lf 5973401625) (lf 5973401625)) (lf 3359067)) (node (node (lf 1728659) (lf 918829988206706734) (lf 1728659) (lf 1728659)) (node (lf 12685107379) (lf 6125039686479826386958) (lf 12685107379) (lf 12685107379)) (node (lf 9076870068535266394310) (lf 127558248759384) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9060515868)) (node (node (lf 18144022421519) (lf 954865384040333370) (lf 18144022421519) (lf 18144022421519)) (node (lf 127008023044291) (lf 6789140490831622602772) (lf 127008023044291) (lf 127008023044291)) (lf 1657385143260282928) (lf 112158642372615)) (node (node (lf 12416589993) (lf 126452293746788) (lf 12416589993) (lf 12416589993)) (node (lf 14027432081) (lf 127553415659542) (lf 14027432081) (lf 14027432081)) (lf 3178761) (lf 963872580610506780)))) (node (node (node (node (lf 1597573) (lf 119853479051292) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 1022408385615937568) (lf 12550758539) (lf 12550758539)) (node (lf 48933972369429) (lf 999895885037305888) (lf 48933972369429) (lf 48933972369429)) (lf 3244321)) (node (node (lf 112711552868493) (lf 1035914784036143134) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 792710504392294412) (lf 1482805) (lf 1482805)) (node (lf 14832853205) (lf 846777889176649784) (lf 14832853205) (lf 14832853205)) (lf 3285391)) (node (node (lf 963853893275631750) (lf 95665968152622) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341883) (lf 999890386271125518) (lf 8523341883) (lf 8523341883)) (lf 614443) (lf 783720902088310828)) (node (node (lf 1335331) (lf 963882478765523020) (lf 1335331) (lf 1335331)) (node (lf 5302231115) (lf 936830091722735636) (lf 5302231115) (lf 5302231115)) (lf 1859763) (lf 117656200593415))) (node (node (node (lf 1220741) (lf 774706005648179230) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 14764761150) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406036) (lf 120957016981536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3391803)) (node (node (lf 1140973581) (lf 918828890439909420) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 120955674804236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832836817) (lf 127558248529980) (lf 14832836817) (lf 14832836817)) (lf 3187075)) (node (node (lf 12416393367) (lf 954862085505450036) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 7674737325460087685134) (lf 4765294659) (lf 4765294659)) (lf 9224444023323630321834) (lf 95666438111278)) (node (node (lf 774711505958748292) (lf 119855089664078) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912724082829) (lf 720658407912374294) (lf 114912724082829) (lf 114912724082829)) (lf 16577773782) (lf 918821190502694940))) (node (node (node (lf 1253511) (lf 810734802801426462) (lf 1253511) (lf 1253511)) (node (lf 97318524510351) (lf 6789041407241773760524) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609976533143) (lf 999917875270189088) (lf 122609976533143) (lf 122609976533143)) (lf 3342673)) (node (node (lf 14026940557) (lf 7527082325669036064814) (lf 14026940557) (lf 14026940557)) (node (lf 466997) (lf 6124985643284297842702) (lf 466997) (lf 466997)) (node (lf 13134604257418382426148) (lf 1044953873959813188) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 86870344319004)) (node (node (lf 119857371824266) (lf 918836586887086138) (lf 119857371824266) (lf 119857371824266)) (node (lf 7822338331541218279556) (lf 1044917586854330388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 909391) (lf 981886982274367546)) (node (node (lf 3288670247) (lf 981902374967394390) (lf 3288670247) (lf 3288670247)) (node (lf 44535523106831) (lf 7969786155846221561878) (lf 44535523106831) (lf 44535523106831)) (lf 14020088513050675347516) (lf 95665833492508))) (node (node (node (lf 9597722763) (lf 981871586225799198) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 6493929530858903093260) (lf 11879702673) (lf 11879702673)) (node (lf 14564384981) (lf 936839987327385638) (lf 14564384981) (lf 14564384981)) (lf 3490139)) (node (node (lf 83418980732527781374738436) (lf 981880382318821422) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064504365) (lf 720654009865863182) (lf 33539064504365) (lf 33539064504365)) (lf 9076870067985174806694) (lf 9060728860)) (node (node (lf 1288063580436160534) (lf 963872583295090746) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 1646665) (lf 747678906165018644) (lf 1646665) (lf 1646665)) (lf 811091) (lf 8926494798)) (node (node (lf 1400875) (lf 846753702403866636) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 999917874599100438) (lf 6107603027) (lf 6107603027)) (lf 3293449) (lf 102263037575196)))) (node (node (node (node (lf 1204363) (lf 8322318364) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 1022431475360464928) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308434414017740820) (lf 7969822190140798730272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3457325)) (node (node (lf 918828891648401540) (lf 783720901484331052) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 1044931879968833548) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510666338508) (lf 122058139222072) (lf 121510666338508) (lf 121510666338508)) (lf 3457393)) (node (node (lf 1677910037) (lf 837768495193604148) (lf 1677910037) (lf 1677910037)) (node (lf 4228243487) (lf 999895883829346318) (lf 4228243487) (lf 4228243487)) (lf 2056429) (lf 94567060324396)) (node (node (lf 11208532131) (lf 981896877409255500) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 990900779605344276) (lf 13758980291) (lf 13758980291)) (lf 1024117) (lf 119855223881733))) (node (node (node (lf 188423) (lf 7527055295275178770462) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 127558584156230) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 7674728328156437577760) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 2214731789) (lf 94566456344620) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424645268) (lf 7674737324360576057356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810593) (lf 120959567183934) (lf 1810593) (lf 1810593)) (lf 3416479)) (node (node (lf 14563877013) (lf 981883681524891700) (lf 14563877013) (lf 14563877013)) (node (lf 14161584323) (lf 999913476015652878) (lf 14161584323) (lf 14161584323)) (lf 892973) (lf 954862085975212084)) (node (node (lf 6912598055) (lf 126452293746766) (lf 6912598055) (lf 6912598055)) (node (lf 130306155323589) (lf 990879889018322966) (lf 130306155323589) (lf 130306155323589)) (lf 206715971371064) (lf 1035914782559158300))) (node (node (node (lf 1253509) (lf 8043618172535514284062) (lf 1253509) (lf 1253509)) (node (lf 1071953480082866342) (lf 990869992742436876) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8191327264458147414166) (lf 127558248300576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490133)) (node (node (lf 1543675923) (lf 810743598894448686) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 7969660050658608447502) (lf 12416622745) (lf 12416622745)) (node (lf 1612349146651181094) (lf 999917877820325958) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 95666437472284)) (node (node (lf 18143888187405) (lf 981886979388588090) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284611965060) (lf 720657308400746516) (lf 954875284611965060) (lf 954875284611965060)) (lf 7449927727) (lf 112159112151116)) (node (node (lf 3825606697) (lf 117656200904790) (lf 3825606697) (lf 3825606697)) (node (lf 1712209) (lf 7674674279463350894614) (lf 1712209) (lf 1712209)) (lf 1720444884832075838) (lf 954862082686615580))) (node (node (node (lf 1171595) (lf 7896161313535881281566) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 6493974566855176880140) (lf 1466419) (lf 1466419)) (node (lf 14564368537) (lf 1044936280431329328) (lf 14564368537) (lf 14564368537)) (lf 3375461)) (node (node (lf 810731505810817156) (lf 954858785225736238) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570860077) (lf 990879888481452046) (lf 68723570860077) (lf 68723570860077)) (lf 128108541313192) (lf 783713205641134110)) (node (node (lf 14966595743) (lf 102262903701562) (lf 14966595743) (lf 14966595743)) (node (lf 5436416069) (lf 990888684977258516) (lf 5436416069) (lf 5436416069)) (lf 2023669) (lf 981901276059746388)) (node (node (lf 3020251147) (lf 1022418280012775438) (lf 3020251147) (lf 3020251147)) (node (lf 6107586627) (lf 6789140497428692369440) (lf 6107586627) (lf 6107586627)) (lf 3244303) (lf 981896874993221660))))) (node (node (node (node (node (lf 155655) (lf 8322138140) (lf 155655) (lf 155655)) (node (lf 11611234467) (lf 120956211978260) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 7969741125347505913888) (lf 14295916691) (lf 14295916691)) (lf 3162391)) (node (node (lf 1155085) (lf 963857190132301854) (lf 1155085) (lf 1155085)) (node (lf 417811) (lf 999887087601975308) (lf 417811) (lf 417811)) (node (lf 190223699632202) (lf 7674728336952530599984) (lf 190223699632202) (lf 190223699632202)) (lf 3408231)) (node (node (lf 5838725143) (lf 963865986091106350) (lf 5838725143) (lf 5838725143)) (node (lf 68723570745373) (lf 7305649321597894688782) (lf 68723570745373) (lf 68723570745373)) (lf 893003) (lf 86869740339205)) (node (node (lf 1318945) (lf 1035940071326990412) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 7969822183543728963604) (lf 14564270279) (lf 14564270279)) (lf 2056439) (lf 116557159055444))) (node (node (node (lf 1597603) (lf 6420241643651337650206) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 127558583877668) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510599237781) (lf 990895282852429856) (lf 121510599237781) (lf 121510599237781)) (lf 3260721)) (node (node (lf 96216999387275) (lf 810742499248603180) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740181) (lf 846753699920838668) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610177982622) (lf 122058407657532) (lf 122610177982622) (lf 122610177982622)) (lf 3506547)) (node (node (lf 3825410069) (lf 918833288352202804) (lf 3825410069) (lf 3825410069)) (node (lf 1548465) (lf 936826793187852302) (lf 1548465) (lf 1548465)) (lf 1958091) (lf 94566926499884)) (node (node (lf 1351717) (lf 112158642765900) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 122060555845652) (lf 981896882577490058) (lf 981896882577490058)) (lf 8389566549) (lf 9060728932))) (node (node (node (lf 1368199) (lf 783713204902936606) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 127558584303704) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 990900780410650656) (lf 119311441748119) (lf 119311441748119)) (lf 3342663)) (node (node (lf 5436219409) (lf 981879283478380588) (lf 5436219409) (lf 5436219409)) (node (lf 4228325399) (lf 999913475881435148) (lf 4228325399) (lf 4228325399)) (node (lf 827491) (lf 14899970110) (lf 827491) (lf 827491)) (lf 3359103)) (node (node (lf 14698143891) (lf 98964503035956) (lf 14698143891) (lf 14698143891)) (node (lf 55531042021443) (lf 5903633724897170210836) (lf 55531042021443) (lf 55531042021443)) (lf 8389500973) (lf 98964973010996)) (node (node (lf 783718705347707014) (lf 981901275455766612) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306960629901) (lf 6494001593950499291158) (lf 130306960629901) (lf 130306960629901)) (lf 1007675) (lf 918828887084204060))) (node (node (node (lf 1646737) (lf 7896125284738862252062) (lf 1646737) (lf 1646737)) (node (lf 3288719405) (lf 6789068428839538032652) (lf 3288719405) (lf 3288719405)) (node (lf 1777753) (lf 990888686185218086) (lf 1777753) (lf 1777753)) (lf 3277145)) (node (node (lf 1237139) (lf 837765196658720814) (lf 1237139) (lf 1237139)) (node (lf 11585104751533025091626) (lf 990874390923231246) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 135805324288167) (lf 127558114476112) (lf 135805324288167) (lf 135805324288167)) (lf 116557158711324)) (node (node (lf 1279055281669775372) (lf 7896161328929044070458) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 118210990497987) (lf 990879888884105236) (lf 118210990497987) (lf 118210990497987)) (lf 16040902830) (lf 112159112527948)) (node (node (lf 11879653541) (lf 1035947769519194202) (lf 11879653541) (lf 11879653541)) (node (lf 5436448785) (lf 936831191234363414) (lf 5436448785) (lf 5436448785)) (lf 3416479) (lf 918836583665713180)))) (node (node (node (node (lf 1138821) (lf 116556688949276) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 124809469149206) (lf 12550791339) (lf 12550791339)) (node (lf 14698569923) (lf 792721499508572192) (lf 14698569923) (lf 14698569923)) (lf 3522847)) (node (node (lf 81000833945388945089052676) (lf 1035914782559731742) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 747674508118507532) (lf 12550824099) (lf 12550824099)) (node (lf 14832853195) (lf 7969930285327948841008) (lf 14832853195) (lf 14832853195)) (lf 3391851)) (node (node (lf 118208171532435) (lf 981880384734838830) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916332548268) (lf 7305658328797149446158) (lf 103916332548268) (lf 103916332548268)) (lf 909355) (lf 86870345105438)) (node (node (lf 10805829785) (lf 954875279510765644) (lf 10805829785) (lf 10805829785)) (node (lf 15638012101) (lf 990895282047123476) (lf 15638012101) (lf 15638012101)) (lf 2056403) (lf 117656670666838))) (node (node (node (lf 303109) (lf 774706002561171486) (lf 303109) (lf 303109)) (node (lf 103915460059277) (lf 1022435875017654328) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704470204565) (lf 891800691847708704) (lf 134704470204565) (lf 134704470204565)) (lf 3359031)) (node (node (lf 783705509597364358) (lf 837764097012875308) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973625493) (lf 999902480764993548) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827033) (lf 1044949475376365628) (lf 1827033) (lf 1827033)) (lf 3424633)) (node (node (lf 5973155865) (lf 98964368638004) (lf 5973155865) (lf 5973155865)) (node (lf 1450145) (lf 7305793436785970806798) (lf 1450145) (lf 1450145)) (lf 2056395) (lf 95666571952174)) (node (node (lf 99517413499043) (lf 117656066375758) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531386380) (lf 6493974572352735019030) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16443416757) (lf 8456732679))) (node (node (node (lf 335897) (lf 810734799580200990) (lf 335897) (lf 335897)) (node (lf 34637770711055) (lf 5903597691702104670220) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415255) (lf 999913477223612448) (lf 135804250415255) (lf 135804250415255)) (lf 3457359)) (node (node (lf 14026940559) (lf 94566456524844) (lf 14026940559) (lf 14026940559)) (node (lf 1396149973103820838) (lf 127558113918988) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 1859779) (lf 1044943978355015748) (lf 1859779) (lf 1859779)) (lf 3473791)) (node (node (lf 14698373267) (lf 7822338323837052616762) (lf 14698373267) (lf 14698373267)) (node (lf 97926681115941660810297348) (lf 7969669061156398088212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999) (lf 102263641718842)) (node (node (lf 1035923583015338118) (lf 116556689277012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 999890386807996438) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 14020088513050675347516) (lf 981879282806915100))) (node (node (node (lf 7379454317793767374980) (lf 918821193724297246) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 999880490532110348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973385289) (lf 7674674288259443916838) (lf 5973385289) (lf 5973385289)) (lf 3391835)) (node (node (lf 1220629) (lf 918829989817319470) (lf 1220629) (lf 1220629)) (node (lf 12685107371) (lf 6493974567954688507918) (lf 12685107371) (lf 12685107371)) (node (lf 9076870068535266394278) (lf 15571075292) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 8926494748)) (node (node (lf 34636831121431) (lf 8043744288718243676218) (lf 34636831121431) (lf 34636831121431)) (node (lf 963880284776317062) (lf 7231862348601457147924) (lf 963880284776317062) (lf 963880284776317062)) (lf 958563) (lf 117656670355534)) (node (node (lf 15637815465) (lf 8456732772) (lf 15637815465) (lf 15637815465)) (node (lf 114912656949392) (lf 7969876227838769135638) (lf 114912656949392) (lf 114912656949392)) (lf 3211529) (lf 981886979388424220)))) (node (node (node (node (lf 1138823) (lf 119855089664028) (lf 1138823) (lf 1138823)) (node (lf 6862972516324592599178) (lf 1022413883174158368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933972254741) (lf 1044931881311010848) (lf 48933972254741) (lf 48933972254741)) (lf 3277089)) (node (node (lf 774698310208405636) (lf 1035914784170360862) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638579237) (lf 7674638245168773726220) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832853197) (lf 990895284463042616) (lf 14832853197) (lf 14832853197)) (lf 3375473)) (node (node (lf 963857191877664902) (lf 95665968349230) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638576082975) (lf 7305703364793423233038) (lf 34638576082975) (lf 34638576082975)) (lf 109412288176133264657432618) (lf 810742499852582956)) (node (node (lf 2617548835) (lf 963882478899740748) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 120956211675156) (lf 6107537483) (lf 6107537483)) (lf 1728691) (lf 119855693725786))) (node (node (node (lf 1351813) (lf 774706005782396958) (lf 1351813) (lf 1351813)) (node (lf 130304812884133) (lf 14898978878) (lf 130304812884133) (lf 130304812884133)) (node (lf 9002984002601856041108) (lf 122056528609312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3473723)) (node (node (lf 2214731791) (lf 963864884029276204) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759956) (lf 122055186432012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810649) (lf 936856480001851454) (lf 1810649) (lf 1810649)) (lf 3219847)) (node (node (lf 14563877015) (lf 8043744285419708792884) (lf 14563877015) (lf 14563877015)) (node (lf 5570601027) (lf 7969885230639977381902) (lf 5570601027) (lf 5570601027)) (lf 893029) (lf 95666438127662)) (node (node (lf 810740302977712260) (lf 119855223881806) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121509793849541) (lf 7231844335302459260950) (lf 121509793849541) (lf 121509793849541)) (lf 25233883224) (lf 954849988058529820))) (node (node (node (lf 1384583) (lf 7527109338470707314718) (lf 1384583) (lf 1384583)) (node (lf 131403519221903) (lf 639588117061419020) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804653068439) (lf 1044953871543894048) (lf 135804653068439) (lf 135804653068439)) (lf 3375445)) (node (node (lf 14027202705) (lf 810743595673223214) (lf 14027202705) (lf 14027202705)) (node (lf 466985) (lf 6493920524759159963662) (lf 466985) (lf 466985)) (node (lf 107598678076771388835266596) (lf 127558114377796) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 86870478536732)) (node (node (lf 119859250970770) (lf 918836587021303866) (lf 119859250970770) (lf 119859250970770)) (node (lf 918844288368394372) (lf 6125039689778361270292) (lf 918844288368394372) (lf 918844288368394372)) (lf 909359) (lf 102263507681338)) (node (node (lf 3825541159) (lf 117656066490454) (lf 3825541159) (lf 3825541159)) (node (lf 12322920481182758551622) (lf 999895884366217238) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 210015244730478) (lf 95665967710236))) (node (node (node (lf 1155211) (lf 1035914782559551518) (lf 1155211) (lf 1155211)) (node (lf 11879686313) (lf 990874390789013516) (lf 11879686313) (lf 11879686313)) (node (lf 14564384969) (lf 120957419634726) (lf 14564384969) (lf 14564384969)) (lf 3539291)) (node (node (lf 83418980840614172431630340) (lf 95664223141934) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064504349) (lf 7305631307199385174030) (lf 33539064504349) (lf 33539064504349)) (lf 15638249672) (lf 783713199668314117)) (node (node (lf 1288063580368977934) (lf 981886981670387770) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4899528773) (lf 990883187419037716) (lf 4899528773) (lf 4899528773)) (lf 811059) (lf 8322138119)) (node (node (lf 3154485291) (lf 127558583681036) (lf 3154485291) (lf 3154485291)) (node (lf 6107619411) (lf 122060555862038) (lf 6107619411) (lf 6107619411)) (lf 3326217) (lf 112155421147164)))) (node (node (node (node (lf 1335435) (lf 8456536092) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1022435873407041568) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 990893083829141536) (lf 119311307530389) (lf 119311307530389)) (lf 3522861)) (node (node (lf 43433863667727) (lf 783720901618548780) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661720085) (lf 7674674273965792755724) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070935) (lf 7674728341350577111096) (lf 14967070935) (lf 14967070935)) (lf 3482023)) (node (node (lf 2214797335) (lf 918833285265195060) (lf 2214797335) (lf 2214797335)) (node (lf 8523341871) (lf 828740400922951694) (lf 8523341871) (lf 8523341871)) (lf 1941707) (lf 954857687928700972)) (node (node (lf 11476967587) (lf 112158508351564) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 990906277163565076) (lf 14698520779) (lf 14698520779)) (lf 958565) (lf 119855223881735))) (node (node (node (lf 319495) (lf 783713201815928862) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 124809469624400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106587207) (lf 7969876233336327274528) (lf 48934106587207) (lf 48934106587207)) (lf 3547567)) (node (node (lf 3288473613) (lf 954857687324721196) (lf 3288473613) (lf 3288473613)) (node (lf 4228325427) (lf 7969885229540465754124) (lf 4228325427) (lf 4228325427)) (node (lf 1777873) (lf 122059078811710) (lf 1777873) (lf 1777873)) (lf 3441021)) (node (node (lf 14563942553) (lf 8486484157588052852788) (lf 14563942553) (lf 14563942553)) (node (lf 13624729795) (lf 1044949472289357838) (lf 13624729795) (lf 13624729795)) (lf 8389501029) (lf 963869285229969460)) (node (node (lf 96218610196643) (lf 8456732750) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724033677) (lf 999887088273063958) (lf 114912724033677) (lf 114912724033677)) (lf 206715971371064) (lf 86869740339228))) (node (node (node (lf 1384581) (lf 837756400431480862) (lf 1384581) (lf 1384581)) (node (lf 1071953480082866318) (lf 999877191997177868) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9076798002144061571222) (lf 1044931881579446308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359063)) (node (node (lf 10134659219) (lf 837765193437495342) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 990873291411587086) (lf 101716906541208) (lf 101716906541208)) (node (lf 13208364209366475784230) (lf 122060556255302) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 95666571690012)) (node (node (lf 33537319477269) (lf 102261292908602) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630279) (lf 7231844334202947633172) (lf 1630279) (lf 1630279)) (lf 8523735119) (lf 112159246368844)) (node (node (lf 11342766245) (lf 1035947767908565082) (lf 11342766245) (lf 11342766245)) (node (lf 5436465229) (lf 990893083158052886) (lf 5436465229) (lf 5436465229)) (lf 1720444884832075838) (lf 981883680853491740))) (node (node (node (lf 11476787339) (lf 954849990743326750) (lf 11476787339) (lf 11476787339)) (node (lf 434227) (lf 6936696424625011425292) (lf 434227) (lf 434227)) (node (lf 977398781112287384) (lf 846773491130138672) (lf 977398781112287384) (lf 977398781112287384)) (lf 3391845)) (node (node (lf 954846693886673028) (lf 954858786836348974) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723570860061) (lf 999887087736193038) (lf 68723570860061) (lf 68723570860061)) (lf 128108541313192) (lf 86870478929950)) (node (node (lf 10671546511) (lf 102263037919290) (lf 10671546511) (lf 10671546511)) (node (lf 5973286981) (lf 999895884231999508) (lf 5973286981) (lf 5973286981)) (lf 2056437) (lf 116557158842452)) (node (node (lf 3959808043) (lf 124804099719182) (lf 3959808043) (lf 3959808043)) (node (lf 6107586579) (lf 738678303980027936) (lf 6107586579) (lf 6107586579)) (lf 3293455) (lf 112158508154908))))) (node (node (node (node (node (lf 286727) (lf 8456355868) (lf 286727) (lf 286727)) (node (lf 12550774955) (lf 127558583746580) (lf 12550774955) (lf 12550774955)) (node (lf 14698602707) (lf 990883188224344096) (lf 14698602707) (lf 14698602707)) (lf 3211543)) (node (node (lf 42333143965709) (lf 981871586896986142) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550840499) (lf 1044923083875680268) (lf 12550840499) (lf 12550840499)) (node (lf 1558312547387064394) (lf 7969876242132420296752) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3424615)) (node (node (lf 84023517438318590189256710) (lf 963865986225324078) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107381) (lf 1044925283033186318) (lf 12685107381) (lf 12685107381)) (lf 892971) (lf 86870345089054)) (node (node (lf 10625473221738958618640) (lf 112158508171340) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15638012103) (lf 990893083023835156) (lf 15638012103) (lf 15638012103)) (lf 2023651) (lf 116556688949255))) (node (node (node (lf 7158066364012550996100) (lf 6641602572536254922782) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 127558583894054) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134704738771093) (lf 999902482107170848) (lf 134704738771093) (lf 134704738771093)) (lf 3309873)) (node (node (lf 96217938911371) (lf 810742499382820908) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996995733) (lf 7674692288364302270476) (lf 103915996995733) (lf 103915996995733)) (node (lf 14967087321) (lf 1044942878306500668) (lf 14967087321) (lf 14967087321)) (lf 3252619)) (node (node (lf 5972893717) (lf 918833288486420532) (lf 5972893717) (lf 5972893717)) (node (lf 1548449) (lf 120955809021966) (lf 1548449) (lf 1548449)) (lf 1958059) (lf 810743599364210734)) (node (node (lf 55528894341157) (lf 116556554731598) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 127558113984532) (lf 1679437) (lf 1679437)) (lf 8389566517) (lf 126452293746695))) (node (node (node (lf 1630343) (lf 783713205037154334) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 15235530972) (lf 34637904994343) (lf 34637904994343)) (node (lf 122610110881991) (lf 1044943975939096608) (lf 122610110881991) (lf 122610110881991)) (lf 3375437)) (node (node (lf 9731956877) (lf 981879285088993324) (lf 9731956877) (lf 9731956877)) (node (lf 3825524759) (lf 1044949472155140108) (lf 3825524759) (lf 3825524759)) (node (lf 843875) (lf 15571058750) (lf 843875) (lf 843875)) (lf 3383707)) (node (node (lf 12550660235) (lf 1035926878798266420) (lf 12550660235) (lf 12550660235)) (node (lf 55531042054213) (lf 6493929535256949604372) (lf 55531042054213) (lf 55531042054213)) (lf 7315497005) (lf 98965107228724)) (node (node (lf 8486285992611741450374) (lf 116556554862676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132676) (lf 7231871356900223533078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056411) (lf 94563234840604))) (node (node (node (lf 1384601) (lf 8043699237328807100446) (lf 1384601) (lf 1384601)) (node (lf 3288719401) (lf 7231790286609372577804) (lf 3288719401) (lf 3288719401)) (node (lf 5973401685) (lf 999895885439959078) (lf 5973401685) (lf 5973401685)) (lf 3293529)) (node (node (lf 12013723795) (lf 7822338317239982850094) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446281258) (lf 999881590177972238) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 128108608413863) (lf 122060556402776) (lf 128108608413863) (lf 128108608413863)) (lf 117656804573212)) (node (node (lf 1279055281468375052) (lf 954865382295502906) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 127007083520195) (lf 999887088138846228) (lf 127007083520195) (lf 127007083520195)) (lf 202317522370640) (lf 112158642372613)) (node (node (lf 12416524453) (lf 119855224160346) (lf 12416524453) (lf 12416524453)) (node (lf 12396576851988690042896) (lf 120956345892886) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3514795) (lf 102259816349724)))) (node (node (node (node (lf 1204357) (lf 117656066375708) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 127558583762966) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 7674638256163890004000) (lf 1744981) (lf 1744981)) (lf 3178785)) (node (node (lf 81000834017446539126980612) (lf 86869740912670) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 990883186882166796) (lf 12550824083) (lf 12550824083)) (node (lf 14967070923) (lf 990906279042613296) (lf 14967070923) (lf 14967070923)) (lf 3457387)) (node (node (lf 711652314142883974) (lf 1035923578652753966) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228341807) (lf 7969741115451901263886) (lf 4228341807) (lf 4228341807)) (lf 811083) (lf 86869874556935)) (node (node (lf 1319071) (lf 954875279644983372) (lf 1319071) (lf 1319071)) (node (lf 15638077641) (lf 999902481301864468) (lf 15638077641) (lf 15638077641)) (lf 2056371) (lf 117656066375687))) (node (node (node (lf 565253) (lf 8043555122140730982430) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 127558584041528) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 936836688792502304) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3424567)) (node (node (lf 783713206245908614) (lf 837764097147093036) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025317) (lf 1044938477038698508) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827025) (lf 122060556173372) (lf 1827025) (lf 1827025)) (lf 3449251)) (node (node (lf 10268893333) (lf 98964502855732) (lf 10268893333) (lf 10268893333)) (node (lf 103366442483872) (lf 999906878945787918) (lf 103366442483872) (lf 103366442483872)) (lf 2056363) (lf 954858787440328750)) (node (node (lf 99517413531813) (lf 117656200593486) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124496039062568972) (lf 6789122477532624715798) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16443408564) (lf 9060728956))) (node (node (node (lf 79791760605869320014184452) (lf 8043591150937750011934) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 6124958620587021942796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609976631447) (lf 1044949473497317408) (lf 122609976631447) (lf 122609976631447)) (lf 3490127)) (node (node (lf 10805715085) (lf 94566456721452) (lf 10805715085) (lf 10805715085)) (node (lf 1396149973103820822) (lf 5534689832924518449166) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1859747) (lf 999913479639531588) (lf 1859747) (lf 1859747)) (lf 3506559)) (node (node (lf 14698373259) (lf 7896125300132025040954) (lf 14698373259) (lf 14698373259)) (node (lf 117111747289283) (lf 990874391325884436) (lf 117111747289283) (lf 117111747289283)) (lf 909415) (lf 954865384510095418)) (node (node (lf 1384489) (lf 981902373222563926) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 1044926383081701398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1711436586065756220) (lf 94566321848348))) (node (node (node (lf 1138699) (lf 918821193858514974) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 1044916486805815308) (lf 11879702701) (lf 11879702701)) (node (lf 5973385241) (lf 990893084231794726) (lf 5973385241) (lf 5973385241)) (lf 3440987)) (node (node (lf 46732801187861) (lf 918829989951537198) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126003273486450858) (lf 6789122473134578204686) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 8781695141208057757862) (lf 9060712476)) (node (node (lf 34636831121423) (lf 963872581550260282) (lf 34636831121423) (lf 34636831121423)) (node (lf 1035937878814244998) (lf 990882087907393556) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 958547) (lf 117656804573262)) (node (node (lf 15637881001) (lf 126452293927014) (lf 15637881001) (lf 15637881001)) (node (lf 1728595) (lf 999907978994302998) (lf 1728595) (lf 1728595)) (lf 3227913) (lf 102261292744732)))) (node (node (node (node (lf 1204359) (lf 119855223881756) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1022418281220735008) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623812) (lf 828750296527601696) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3195173)) (node (node (lf 918813498284261508) (lf 86869875327006) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286629) (lf 990888684440387596) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733455565) (lf 936849882932035640) (lf 121510733455565) (lf 121510733455565)) (lf 3408241)) (node (node (lf 963857191810515078) (lf 837768491972378676) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823216705583) (lf 7674638246268285353998) (lf 69823216705583) (lf 69823216705583)) (lf 1958125) (lf 837764097616855084)) (node (node (lf 2885984291) (lf 8486484170782192386124) (lf 2885984291) (lf 2885984291)) (node (lf 6107553867) (lf 122055723302932) (lf 6107553867) (lf 6107553867)) (lf 9224480056518695862450) (lf 119855089664005))) (node (node (node (lf 1613957) (lf 6641611579735509680158) (lf 1613957) (lf 1613957)) (node (lf 130304812884109) (lf 127558584139844) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002017000365523092) (lf 127554086748192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3506491)) (node (node (lf 3288473615) (lf 981879282807193644) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 127552744570892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810641) (lf 972885277557686334) (lf 1810641) (lf 1810641)) (lf 3375485)) (node (node (lf 10805780629) (lf 963869284625989684) (lf 10805780629) (lf 10805780629)) (node (lf 13356277955) (lf 999907978457432078) (lf 13356277955) (lf 13356277955)) (lf 1024109) (lf 837768495663366196)) (node (node (lf 810742502202318980) (lf 8322318414) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121509793849485) (lf 7674566193072293806102) (lf 121509793849485) (lf 121509793849485)) (lf 25233883192) (lf 963857187447488540))) (node (node (node (lf 1646727) (lf 837756397344473118) (lf 1646727) (lf 1646727)) (node (lf 131403384938639) (lf 7305550241306580729868) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116066455) (lf 122060555943968) (lf 135804116066455) (lf 135804116066455)) (lf 3424597)) (node (node (lf 7674638256168252850316) (lf 8043591159733843034158) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 466969) (lf 6789068429939049660430) (lf 466969) (lf 466969)) (node (lf 1892455) (lf 1044949476047454278) (lf 1892455) (lf 1892455)) (lf 94566925828124)) (node (node (lf 119859250970762) (lf 954865381221711930) (lf 119859250970762) (lf 119859250970762)) (node (lf 954873085387358340) (lf 6493974571253223391252) (lf 954873085387358340) (lf 954873085387358340)) (lf 8523735143) (lf 102263507877946)) (node (node (lf 3288670245) (lf 117656200708182) (lf 3288670245) (lf 3288670245)) (node (lf 100949364581849158054887438) (lf 6936804516513626652694) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1720444884832075838) (lf 837768490630152220))) (node (node (node (lf 11476770955) (lf 86869740732446) (lf 11476770955) (lf 11476770955)) (node (lf 11879686289) (lf 999881590043754508) (lf 11879686289) (lf 11879686289)) (node (lf 14564384921) (lf 122056931262502) (lf 14564384921) (lf 14564384921)) (lf 3318163)) (node (node (lf 117110136283283) (lf 95665833754670) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723570860085) (lf 7674566188674247294990) (lf 68723570860085) (lf 68723570860085)) (lf 15638249640) (lf 783713205506916382)) (node (node (lf 10805829783) (lf 981886981804605498) (lf 10805829783) (lf 10805829783)) (node (lf 5436416071) (lf 792714902438805524) (lf 5436416071) (lf 5436416071)) (lf 679987) (lf 8456355847)) (node (node (lf 3020251171) (lf 1022405085873045518) (lf 3020251171) (lf 3020251171)) (node (lf 5839151171) (lf 127558248218646) (lf 5839151171) (lf 5839151171)) (lf 3195149) (lf 954875276826345500)))) (node (node (node (node (lf 1597579) (lf 126452159528988) (lf 1597579) (lf 1597579)) (node (lf 33538393350157) (lf 124809335013408) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510330785989) (lf 999900283083882528) (lf 121510330785989) (lf 121510330785989)) (lf 3359023)) (node (node (lf 81604190059559036492267526) (lf 6862999537914772619308) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337380) (lf 7969822179145682452492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070879) (lf 7969876246530466807864) (lf 14967070879) (lf 14967070879)) (lf 3359091)) (node (node (lf 3825410071) (lf 7822338320538517733428) (lf 3825410071) (lf 3825410071)) (node (lf 8523341855) (lf 999900281875922958) (lf 8523341855) (lf 8523341855)) (lf 1941675) (lf 981879285692973100)) (node (node (lf 12013838499) (lf 112158642569292) (lf 12013838499) (lf 12013838499)) (node (lf 13758980235) (lf 999913476418306068) (lf 13758980235) (lf 13758980235)) (lf 958549) (lf 8926494820))) (node (node (node (lf 581639) (lf 7822203200455068467230) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 127558584238160) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106488855) (lf 1044942876427452448) (lf 48934106488855) (lf 48934106488855)) (lf 3195205)) (node (node (lf 5435957261) (lf 954857687458938924) (lf 5435957261) (lf 5435957261)) (node (lf 3825623079) (lf 990900779068473356) (lf 3825623079) (lf 3825623079)) (node (lf 1777825) (lf 120960238354494) (lf 1777825) (lf 1777825)) (lf 3473789)) (node (node (lf 14564139161) (lf 981883683135504436) (lf 14564139161) (lf 14564139161)) (node (lf 14161600707) (lf 999917874062229518) (lf 14161600707) (lf 14161600707)) (lf 7315693645) (lf 981883683739484212)) (node (node (lf 127004935774371) (lf 963886876812034132) (lf 127004935774371) (lf 127004935774371)) (node (lf 121510062301325) (lf 1044923084546768918) (lf 121510062301325) (lf 121510062301325)) (lf 1024123) (lf 86869874556956))) (node (node (node (lf 1646725) (lf 837756400565698590) (lf 1646725) (lf 1646725)) (node (lf 1071953480082833550) (lf 1044913188270882828) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9076770979996205891734) (lf 990893084097576996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408215)) (node (node (lf 1220755) (lf 7896044228741662457902) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 6789077437138304417806) (lf 1531963) (lf 1531963)) (node (lf 131407277777095) (lf 999917878491414608) (lf 131407277777095) (lf 131407277777095)) (lf 98964972404764)) (node (node (lf 33537319477261) (lf 1035930175722340410) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630151028807) (lf 7305631310497920057364) (lf 56630151028807) (lf 56630151028807)) (lf 8523735087) (lf 963882479503720524)) (node (node (lf 11879653543) (lf 119855089746010) (lf 11879653543) (lf 11879653543)) (node (lf 5436465225) (lf 999900282412793878) (lf 5436465225) (lf 5436465225)) (lf 3162371) (lf 98962757812252))) (node (node (node (lf 13624270987) (lf 954849990877544478) (lf 13624270987) (lf 13624270987)) (node (lf 3959857203) (lf 7674566187574735667212) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 936845484885524528) (lf 1794139) (lf 1794139)) (lf 3424613)) (node (node (lf 954862087049461892) (lf 954858786970566702) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661785629) (lf 1044923084009897998) (lf 33538661785629) (lf 33538661785629)) (lf 15638003880) (lf 954849991481524254)) (node (node (lf 14966579351) (lf 1035930177198932026) (lf 14966579351) (lf 14966579351)) (node (lf 5973352521) (lf 1044931880505704468) (lf 5973352521) (lf 5973352521)) (lf 2007267) (lf 116556554731525)) (node (node (lf 3959775267) (lf 122055320952846) (lf 3959775267) (lf 3959775267)) (node (lf 14430150867) (lf 7674584212968361459744) (lf 14430150867) (lf 14430150867)) (lf 3326223) (lf 112158642372636))))))
set_option maxRecDepth 524288 in
private def p22787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e631c863d0da2350a6e1c54f09b7131c26d466d8d921aec33684868bb717042ed42e18b8a0b82174c5c505d10b8e2e282e285cf171417345d18b7e174267ac5bf19e912162e184848907170c24144878b86121a269c4c509a537060238dc280ff010403f4db9899a36e26cec0431b3936260208d889a5b07746964d2f808a34ba15dc047057535b60218d6c9a5717246954c4783ba311a68ec0331a39347e0198d1e838b01140e241c9808a07220e6c04503990dc6023837086df011c1b7436d808e0db20e5c045039506ce01a81b28923171c24840998062026204bc031012d068e26781a2868313341a040ff806603fa07ec03301f903ee01980fa815b010405640b1808202c2279c4cb09e5044602181108227010c08941178086045a08ac043022902be02080ae8153010405440ab808202aa04dc0310135043e021810e820300cc08044f1899613c2277c4cb09dd13b626584ec89d7132c27541b1806a06c20dbc035036d06d601a81b486ab00dc1aa4353806e0d4a1acc03706b10d5e01b835686b700dc1ad42ef8b920bba680c5bf1a01193e2df8dc0838f01140e345df8bbe002a2eec48902a9102e29582130422165c204c4090816009a27bc5c10aba0f642ee84f70c9d370e19e836e80ff01fc05542238a82069c1114dc18b8617044f34dbf808e116a6dec4c5098e27a26ddc3ff08692e565598b9502b630ca6dcc38507160d02565cba502b62b2a5afcb6115a20f4c5af4db7965233041e98cbc9b6b30b457983d3185d36ce00a801702a536c6677867a9b5f1c4c18787168ab7131c2ad81bb09b51b162df86c49b5b168c29e85cd8b7e173230dc69d0c3533c61cb8cf08b9f16fc2e74cfb83fa33ea698c3f509051b162e68d310d89193634e864c956f2e6455b815b186d36ae2e281fd061e0b826d4c1d1144d1a0634e86808d4f155c26c45ef8d4e17bc02747a58f4a013a332c04f0cca06a26d3c67f0d5e1af26d2c13300d9181635986048d431aec35085788c031ad43004da38c26062a6d0c6270cee17f26cfc0db020d367609a810e9b370c74471462f8d5e18ba6ccc5a90d471abc35185788cc71a9c33145f98d6617e26cbc6890c6917de35a85f69b2b195420c46658c2e17b22f8c04f0be219923d2c5ef0d4e19420abc7a30f4a01b20aac157003605522e5ccf10b4a14142e5443983ae06a2218c4310b0210e219fc33f066e10ba2ecc5c5062617626c9c1f903fe06a2330c6af0cc134562e28d149b2318f431c46898d3a1a2269dc5c5062634ea362c6c51a85363e68686b69b1b098c12d4d8b8aae17526c4c0cb0155341e1b084d88bd317a46834d878b060a34217834f004d36165ca815d1865360e1c6806c9b0317c40274d7f87ea110a6bac4731ae935f627384fa9af715446bb468f8d1e145235cc40d004d17962f286b89af30f742b54d478b860e542a18d469aef17a42ea4d699ad219826bac3ff08b935ce2c18595086519ae363866a9a0f170c6834d718a1617522edc55d0bb535be04e8b288bd316fc36286c90bd2179435b866d090a120c282856f0b9535b607281169ad715442ea4d6185a2098c19744618a8a35842ea440588061014013445b88c2162422d45d78abe170418e85d69ad31abc3654d678b82172c69f8d658b82155c2eb4d6383da13ea26ec4c709b9358669f85d0838f132c26781c68d1717a434585148ce7145435b86c70d15179e2f386729abf150c6aec5c10902172c6adc6b70bd21b146814481872e15742e0856f0baa34242404d598d7619b21cfc39f0736009a684cd090cd9355e01181529aab1a1c3654d53899a133c0134d518d7e192e34e864a9a9f14ec1ee839301120eb26a6c5691a971ae435d86969a9333bc34a461f8a76093c2b4861f0d8e1a52690c5491a41351e36485e50cda1b142f486b70b9615bc2404d458aa2350e2e085d69a83083412e4d3f9a621b12343c6af0d0d093e0fa8265049d1a3634685149a7b1454338869d0d1d34ee14082e09a7307f414082e89a6f14dc69ac5bf0b9517562e085d49a6719ac698c6c70d6d188634e86209a5f07142b181c89a5b01140e285630c6d17c634985f085770cdc1b742b1806a07740cd81b481c70ac42c182ba81c3038c07085969a570a1c1774d2987060fb2692c58b0b2a1162621cd2518860ddc6244d2798aa0dfc6274d2586f20dfc6204d23899613a42994c47833606ca61ccc3906ee0dd461d4c3998820dec61c4a1994320ddc50d4c3f988e0dd461f4d218b92081c2994d1f81be03ea68ec0df027203ea68dc047070e01b268cc095012e345e2a4823a812b00c404a46178d6a185a31bc1dd008a066c0e4463187d201b22e9c5bf0c6218dc2f485e70d6e19cc24184850ade14142e94d1585ce15dc2434d138b820c7c2ee4d11871e01b2687c1450292009a686c6c70c61342e2e0828105d233fc2eb4d098bca1b22319c5c10c6618dc2f285e70d9219cc683c5d50a161212113c547044d135626285a90a821352682c2870571340e2e0855d0ba905ce08281729a03169c2a283010b9933fe3648cfd8d7618ca113c089044d33ee13f82e089ab069c26a4cf9871a13f267bc5c10cd619b42f485e50d6e1b242e585010ba91a3635d868c99eb166c2a185cc99e70a041734cf18b860fcc2404cef8d8e1b1227bc5e70d9d13d627a806b09ed) (ReplayFast.packedGroup 6 0x19dc2b34efb80c2043a778cef10fa93be620384589def16c422c4da38bde368a77acdf51a053bce14b84d29de315442ea86c90bca3b0c3e94eef8d6e33bc6c54eed820a2f82775c49d1a293ba66778d6a9dcf3b042da4ddd9bba1b2a772c5b71dc719a434c4ee18b6213aa76fce6b1a853b760f481b69db709f42f94ed986c23b5e68186cd0c9a0f5276acd0b0bce1b042e84ed383f20b82768c2630ad13b3e2f386cf1ad53ad62a88eb51a853b3611d824104ee025a0b9c31f02e5376e36686cb0d0219a426985b7034a376a765c58b05653af675e86cc9d93127422c4ec7850e3414159813901f919e633c86969d033a043654ec589a63b042db4ec38a6e38d2760c6790d5539463408e509d7f090c11f81ad0412009a75ec6770ad13aee67785d49d73169c17b85cc9d6f35242ea440b8b92102a75acd490acd3ace2d28d348213008400d81091cd93ac614d81a88c7f18fc2ff4eaf84163ab60e18eab8ac6096a754c1511c5202a206dc41501b603d21e8c5170a4a0f2a1e4c3d10a3a0f22751c3c5076e14ca721c37d05363a8c0d486190c81095e12b8e429d4f137c1b74ea582b603ca751c41506660d2a750c03f00762fba6cfc39d1b3d3a7e2bd85890865390e2a48e429d3b03946ce4d4d8a6e353274dc51d0a6208ea746c2d9065d30b6074807505d60562615c0e90b2d111e0cf81b481e307740e2408b98663a346158c2d186212cc223400981e200240454e998896044a746ce8d18653a5e06f80fc888f111c6174c2d86fa30ac1bf8c2f18660ee41be8c2b06f230b419b837306a93a5603a80969d27019c27f4e918102054a747c33706ad3a361bd8c2f06fa12cc618444786e60ddc1bf8c2d18620cdc1b6844718693a2e03980c701553a266a18e8799fe0b82742c1e5036935366a68d349d07079c0d94d83806e360a740c6690b6d39fe2d68405086939f62f986a89cf7369c2684e79816e02d46074e77818602e45764c8786fe0dec6434e75805600bc0168b6c9ce70dfc51f4e718c3217b2737c3f507e22712499c59f0b4224ca736c40908b937be2d38dee9cd719a4365422f845e06ca734c5450ba1399e09d81009ccb03240574e6380ea054a730c07b02a50a8631482a09cbf03bc1504e5d8b36173a72dc3051cb138ce1f88e329cb316946e44e57872a0eba72ac27d059d09460fa82509ca716b42cb4e51834a134a727c1a70b52134a726c31f1a89392e1908e488d3b0bdc34e4e498abe350a723c3091c093916101825c9c87080c2994e4187e6120a205c287081634aa71fc2eb0b2d35a66b48d7e9c7b34d469f8d449c7716c42cb4e398a1e121a71bc5451a6938d62cd8d349c670414221c4670885105e233841699ef149c28545e98b4e33dc2f44e31825e043a717cd550ab538b626386a29c57098c1284e29841a142a713c3031c4b169c2e74251813a15841284e238be61ada710c2fd0ba7174c2e7867d0d6e144c70fc66b090938762b9867e9c37166c6c94e198622385e14082e29c2b07840e54e1386aa10c2708c3ff0865383e1a7842e9c1b0a1c15a4bf397e605ac59f4e0b846a14ca704c131021d118618284609c0f100424b814f0d59381610382ee9c070a1c2cb4e018b3614126ffc53d0b4634d26fec2070a1537de1088213080935c60d6823a8b970fcc2e54d15873a3452285c3071a55141667b84870a0a142c6fb45cb8b4a172c67b84870d9235c26fdccef1ae2121a6fcc01d052137de2ea8df58d92179469a4df3880210ba6f8cd3f0b9937be07783030836173432dc65b0d8137b62a585329bd70cdc1b64de987fe10ba052c20f014a09726f3c1e3038937962d28d929bc70d2c31d804e9bc316742684ddf9a0e16d432e86a89bbb19a42da4ddb85a20aca6ecc5e50d55375e0728dd58266043a6e9c59d0b6d37460f784fc9b9f19843374dcd8c4e17b26e5c20d05dd02c603d80b08d6b038407d453f8a7e1ad26e4c5450b99172e6ac85e50b95362603d8d889b8f01ec0554dc584e609c40364d9f892e10042484d938a8634d2698c5431a62361e6998d349a7303340574d3187ea34661ca84869a2b12542484d0b872e121a67dc27704ea01b2679c0e5021d1b1e1ca84848d77127420384908d6b0d2426846b3819602ba357c4670b691ab61478d8688c316fc23046a7872a34522e5c5bf0b95187e132861e8d4b00c468c469f8626342a34ec5c519f51a6e01d8d9e8d27131c35346918b8234c2347c02d1b2510e60168438849f15541274683861e34e2172c5c505c9134626284d081e300ac07844d9898e13620d4c02d03510d2e017834a869b00bc1a6408f8052023a045c02901150236014808c820f00ec08340f5805603d204fc039013d028601c80a0814700e405140f3805603ca33ec5c519e50d8e01f83628cf31aec33e45f38d8e17ca32ec6c70d0518f6363865c8c5b1b1c31645e18d261782312c6930c49187631e861c8c1b18f4306465b8cf2196a305c6790c15182633c86088cff1a7434746778d3a1a6a334c6af0d5918a635786288caf1abc32b46438d5e19fa31dc63b0c85194e31d86688c8b18ec329463f8c761912313c6770c4d186633b86188beb1ad431f45df8d66177a2bcc6a50af117ce34f85788a2b1a4428a404f8bea013a2f6c5f3009d17ae2f6804e8bc717ac027400b8bc6002a2f0c5e10015)) (q (ReplayFast.packedGroup 6 0x121c28786a29fbf3cdc5c34fb984063eec7dc819b04753b8e29a8ee30b513f7623384189fb70e2c1a94fd98416070c0d14fd7806a00c411c4fd587d20d5a2bac5750cfd18ae315860902cd08960448547044930960f281b295572e34555815b18493f4e23389da9fa3058461243a586720e927e7cbe302d62c8a09cc1391d2d35e62a98d789d8b14d47624a6f82ba057c537462d80ee025a167c2cf0c5a1aa2766cecd00ea09027e6c0d10135355e00f8d569f970ce41a94fc9809e19141f34fc790223f1623385b89f87011c1b580269a7b34f42434fc181a63daa32ec65d0d293efe6e382589f7b01941b74fbb847e3d4412c4fb9847e3d447224fb7808601040c14d9d9a4a36742314ec78b860fcc3504ddf8b3e377a28ac3950a2a19fc6c886710d4d19b62ea83f50cd939462ce85351d7a351413186cd1ca208ea741c2871d8e037c6828e8305693b1e1438ec70366019c0f380fd05693b2e2bd8eca9ae308146b8421b8d0219dc269821b0ad13ed62b18ed104b53c061068d2a81bb037408841159e02045409782b49f6714f42d184d29f630e8c0134faf881a0e84248463187d618c27d6c2fd05f61f227d5c20704753ea67408d448c6b171431a4ebd8aa214d475e8d4486db0e1c1b645a98b523e9a775c4071dd53a162a48e071d0a08fa772c01d0042054a760cee50ad13ae62a085a91f4e3b0472746c380ea026230ec31d1f4e088e7358d4483eb0c040fa82651a02088c30e86c28d3b3ae46c7869c9edf09fc7b74ed384fe0bcc7694fa785a616da002c1230009390e0ec8e428d5b16543564df58a6e37d27d2c5370d891ae610986b89f47018474b410980b60422718c0dd1c613b662ae8ed88c3f155430f4f9f85023e7a6bec0bd1af93a960918ea481b7048406d4fa183b23ac27cac1351f29006e07b801a80f3079c03c4f4783d23d1a6f0c5351bc136a628c8da89d4f0e1c7534d078ab2341a117c1e5045d39e605c8e789cef031473b469b82361a6a341c5c50d05095603982549e7304dc74b407d819601f2747c3811d1d37060638f3888430e2c2104d2d870637020cdc19b1a590aee1c082ba988f00d46234639862618e469d4f9f83f20c4c1704df59bea350a7c0c28b1f013e762428f9b9a12350a280c5010a0e3a227ccc1e503613e5e0f684fe9f2b11340894f9386fe03142f14f9181a6026a7c7c5b109e13e360c08dc69f170e341ad4f8981a23daa1dfc0d3077e3a527c3c5170a4e08ea7c2c01906a9189631286149a2307b46884f83810602042994f818512009a078c19b01e13dfe0a680269efb150c1ca83aa9c0717247014f7b87260eaa7bcc4cd099616442c384591a270e0c1b7425f886210bc2d68d1e84b3097c2938258967f080c1378f1f047d1b4659f843f166d05ce0b9860d0da2344a7b2cf65078d3dde26683569eeb03246e34f739c9a05cc30586ce9ee3007c01181509edf0bd41714f6d819e3dae03a80949bbf119c6ef4f698a6e3ae27b3c59b1be1337e0fe869e99b72cfc66f83d319b53d962a4809507913d7e0118f5e985703ac6154f6380e202cc0464f61805e0dec6c04da3807e368a121c0cd015508e611c851f04853d7e225836c9cff018416e401b8036005c00780211cfd3d760bc8e8a83173a2c7224009831600243084f5b819e025a7acc0c901553d5e19b838106a53d560bb81149ea703940894f5180e6031c04b471183d2346a386c7110e1a01b27a7c0750d493d36007801700d90abe006801500d9038607080fc85470abc1518596801317dc00440f386720d5203cc2a3036901de03b80790a650016015818b0c22184c30085ef000a03ca789c38d06ad07760ee8f1284ab031c04a425384a609542994f4b82fe04526bec21d011d08a603380691af90886110850704513d1e1c684fe9e5b0304796407d80fa094c0564deb870237aa688c0d51a21283e21f8a0e9b5314ac1208f47047d28966d48a249e93031c03980a89e8f133c7424f4580d606d27a1c12f01ba03f27a0c4cb09e906560ca8664801318040044f3f865208ea79ec42b07860d6279dc2ad1e493ce603980ac9dc73b8c2b44a2b9456074c51346358cfe18d41734eb58a6a3ad279bc0df01fd3c760978f1c9e4b133c7924f3587ea120a210c4cd08420d5a36fc6df0dc201b236dc6db0dba01b21dcc3b91e670e241aa4f3180a6347a797c1c904b53cb62f78f189e5737341364f298562096a793c149028a354a792c1e70369290e50b8a110536280a506ca39148610fc5064f2380d2019c27c4425884a399a790c39709093c6e1c38f1a8be317c42384f1f8a2e147c12e429183420a4274cc1351d313c7606e80fa9e37078c6be445188a2115c2cb4f198c26062278bc1e103913c5606e812f02253c4e0cd81b09e23034404a4de7836a0ac40f484ec84230a3410882ee89d713cc6f384ea8027125c0094e078a920902009c013050e16542c18e07069e10dc787c13b1a3d1ae629882110d72124275dcebb0d513c362d8840a9ca7132c2d88e529e1710d41e184329ca70ffc729450587ea1412784c5e70d9e340a6f8cdf10ba918ee1fa8d32801718ec0054d07898e341a578c17115e134ce69a8d331a153c1e69a8dd90b693c1669984869c3f0e5c29b8d351c3e1ada781c5e51d85377e2a984c71bbd3c0609981149dff197435b4efd8d7e) (q (ReplayFast.packedGroup 6 0x8442cf87b31de21b543698d931b96009c7d886bd0b1612d4828845906d61eea112c14b1dd612740a6814f0b3e38a46fe8d2b10761bec77886f90dee1bd404c882503e61ae46c98305011212ec25a84b70d7e29f45538aa90c360f8c237822504d63cb2127c4390c16052c1278897128b25144ed4dcf85a609f4836424f849e0b3e29b859f1a6a1afc34086bd0cd20b3c35789d6859f3fd43578994849f14dc0a5859f049e0b3c69a86bd0c52198482e89391c66214a167c59f0f7e20443f1810505a609f41678fc6849f14dc0a5859f1c5234d435e8661049e345e4488e3313ad093e29b859f1a6a1af433486bf0c421a042df8dcf1c46134c35785b7034a241c15f8555049e35344618263040e345a4a2c6af0d5218f4719460b8872182c21c89ed1dd61e3e4d2878b9fca26f2305c14b1dd6167c29b84630c1634d2231c5370b3e3bac69a86bd0c52417435f8681093a103c23189271fea2512231c5371a6a1af433486bf0d02101c714878b0d1219342038913133e15542ad89eb0b6226e480e839307ba0f5c1ae84631d3a11623c5c4d30b6e16d40d282d108ca3b2c0718f4308b9182e35f86810ffe3fd440e44398c1632ac6a286cb0cd21abc6a286cb0cd210e42d489d488731e2c3c78d450d9a1a042cf89371c5224144ea90431d6a3af429a8de11f52134c1a38283018a0994133843905ae39c2305c14b19563bac6a286cd0d021b2c83f860b10da3fd4447507f8cd2167c7d3460ba0fe32ac775849d1a8a1b3432586810c163fd435089b68c173514367860b0b3e249471488ed130e02744ce817520860b047d4507f99563bac6a286cd0d021ff47fa881aa0af16c422e4cab8b3e402232fc59f0cbe32ac4c185371a6a1afc35e86810cd241fc82b8954a0ff3bac83dc6af12e532ae82c907b12a641fc29c855119561a642b3507f87ba2582655d07b20b2254c3218caaa0fb16c42038fed06d612d422c507b9dd641642218970a0b3167c8275029880e171c2d88e3b20b2116232fc59f0cbe40a44c189551b261afc34090579fea25f281bc54f206d40a632f859f1a8a1b34340900912a632ae7fa897a9417018482b46a18a720e4c1ee83ad1956057c7ff465f8b3e3bac32f8983205225ca32fceeb0b3e351436586690d5e40244b842bd820a119c1f8859f095a38cc505865f0c7a1a8435482bc9cab0b4c72a50418cd2167c2629040a0f314043624d3b8d6e14346868d3a8c3f06ec30f505d8b3e417283bc6bd1a6d41d623786649c77132c71d4ee18ac63b82839c6c920e317946ff40e781ce045a837c5b50ace15a416b82d51f2541b61678fc4859b06e416650319c661984818506b8a6e16fc2cf8d351c461afc35e86810cd2373a7d2c5511f4941a67e184f2a0cf409c2ea44418b3e1102832c275088d418e0c08e60a0c30b640d9505f84ca3532763c06104f1143e6ac83f3090e143c7634e23898a388c6ff505d85a609f41818e5e85430a8435e505b9d8e1a7e288869e8a130fcc14085c50a114166144836b1a1d38ee2038e3a9f3f0be47cf4fb984de3ee267fc313050233fc6a25043a086351282bc10b031a409282ac02102a141463439050a05740ac6b5444387e235ac22186ca89ef0e4c1ee84f6a0a7078c12c44438cc219a47e282c5088541463348fb4a09f14dc69a8ee99dd21ada826c5371a6a3bfc2ad4fb58b6e0b0c6e1420b84163ed2825c6831b2f365c2ad5029a07634da804c5511be915860fe85608a13176481486cb0a121a8a71ccd350d7a1adc351866b1c71373e2cf90089aff04146bf8dcf090533fe67f82e8857b0af47e24d098d2234242ea4f839f060562814c5c30baa1b2c81486c88aeb0be40fc853b0ae93d6e03a8f5a9d130c5c2af81fd1d1141267c181509b2b167c1f884670be63652823c2650ad1411629a859f0d9a1b2c82186810cd20a5626982950b6d410e26285c10b3e1b3436586810cd2410680486a28ac315841c9868aa01b0e5c80645e18bc2185281fc527047d106635e865708313ec67d78fb10921155e67e82e6831709bc0c5823e89bb155c26e503ba0761af281ec2fd0b9d40ee33486aea07306d411c50378b6e35842b450358d7a37fa819c5350cfd3a6e1318e9aa0631b2c6a2502f8cae1af46c9502d806a00cc15c40dd825e0372815cd0919e140a63518d591c71409e6848e40a04b060c03d80ac811f01c4059808e9b0f361c6785023964e2f9c0b58c3286c3119c1b04fef9f063fba810cfc309d53f761b7845a9dcf167c7738ff488830fc47ee436186c2110280fc3f10885407648989b9013a224280dc6af127101de03b80989fab0f347ea83ce8aeb15d41734feb892a3faa80ccf810b2d405e1ed84c29f6b070c7da501599e2258a809c0ef0e8940467e18d24a01f049420c500d8ac219fa805c66b19e140262da84111bc1401e298823ca00b153c2b450038372370a800c6811fe932ae65784b719553ffe7ff84bb096e31327ffcce30982315a20dc02b005e106a7fec3dd1ef53fee20385969a5b16c469646af8b3e1aba7fcc6990ad13f162cf8fc4882f0fc420b4ff78aa63f9a7fac3491bc13fce03a81589fe30e741e78fc1078d3fbe61581589d2701a47494fed9ee2127c7d74feb893e3fa67d78d0e9d8b069c7624fe787ba159a7f2c5530a6a0d241ee8fe39bc219e633c85669fc3) (ReplayFast.packedGroup 6 0x34524afc97912be41cc6814f73872e157433641d1803a00840ac419583a206527b7c071013d3cfe2cb8c2b09160562769c3950a8e02241d6837b1cad39fe24984c31cfb04dc68f422184c60882727c6710c96395a685c3f51a1538ee7d98e399b4e37fa70bcd0d0cf9376e1ca867e9b73169481e4d9782b63f42009c0190025042602981089af3171c71d4d3b8a82393a03cc19f00f1345e2ce8dda8f170b643c546f784de1bda67fc21d053d2b2e03184fe956740940658182933f2b2c62b48259b2e18ca3d9c311108d144633786750d46364428882e68f1707a4071450980d21eca281c503027e0a0428483f113b641ac4eb45098b3e142469b86bd0cd21abc2e282810b3e04fc2848e230a06275a284c78b08ce167c09f82810b8a14244f6478b8a0604fc4ed42cf8aaa0b3a32fc5df07c5140e28185390cbe167c09f878b13da40f435f86771fee26e23c5c13f050241ac3c545038a063bac09f8281134a41ac4cf465f827e197c41147b380c20fb232fc13f050241ac40e45038a0604fc4f3828120d62782281c5030cbd1e8618788da8df333c4403465f827e0a042e289bd19e219c43378681208227b2281c59f07e61714140865f0a0638e232fc3f30d4641da319c2811b5514262628e7d0e8d141e29c8d7888fb0cdc1aa44438aa2159a21cc53911610fe6251902886a30c4c804413f8c6604fa166c5ad085e10cc1a886f8827f0c4c6b0813f0626351436586690d9a1a0421c85ad059a2054200849314fa206a174c5391fcd0b8e1ee89b2859b110c09f8439081e0c4c6a286c919fa1b2c33486cd0d020a042e282e90a2208040ff82cd0f321e5c4ef859d1d7a3ea475a8de10e8e1a8c06282d705aa0cd41be85f11f260fe42ef42cd85020c4c6a286c919fa0ba4171826b0b5a1b2c334862f0d9a1a0432f82df0802124c53e8fed122209bc7eb87a10a0e063c23e82cc8a0f351436686810d9619a42d68493080229f43d08fd703e6223c2838eeb0a9227546b68d17020a3dcc07b815d169d141e6a286cd0d021b2c33485ad0926100453e89b70a0e19dc2a88fe71339110e09f84430f9e07e467f4443887216b41898d450d9233f436586690d9a1a047cf88c70802124c53e88ca887310e41898d450d9619a42d487b3103510e621c83131a8a1b2467e865f050224b417481f312863ad472883dd0a92249221cc3131a8a1b2467e84390886385a09fc313027e3584284859d0b3e2aca284c3131a8a1b2467e86cb0cd21b3433b85510502171428487810efe0ba42838511040207fc35183fd07f63ea42ef906e827f34ec189865f05be04fc4128d618b364022412c8250b3a2aca412c8250efe1e0410b83131a8a1b2467e86cb0cd21b343408281138e3af429a8fa91d6a37843a382e905ae0b5426980c506fa07fc3324825904a202a69dc3131a8a1b242a8865f05020b7c69d859f20b604fa69dc3131a8a1b2467e8d3b0b363eb47d24d3b917a3e7c4054d17847608fc0d68cdf80ea009a571c09d020a2b8a559c9c710121a7e17e869e955316847d34aa79d6a204a383c5c503f214ec33f463386260a04319870694fb37843a3834308ca10ba41dcc3302be2aca412c3131a8a1ece3648cfd1edd1d1e2ce85b48437167410d438b871610da383c2e90a1a144c7ce46f981f201b237bc20304751bd62d882ba8da70ffc239845b08ba15ec2d882bb08691a861ee89a68d3f166c28045738ae6121a32fc2f1062635143648cfd1c2d140614083130a02173469d90788c170bd446c446380c639fa206c8c104a220ca1f1c5690ace3e4c2da413f827e1034189828120860f8c4ef440d827e103418982810b82167c1f185512086351436589d507e2118a23ec49f1a2a3fac2a485810b2a06b41028f3f0565118e34f86a28887229417a87ce859b09bc7dc8203065e145c12d82d1059910e61898f9f1da61f82206c3e306260a0482189b706263514366864b0502410c775849d10361a844ce43e3862632aa135c55f19bd094618f9030827f04fc128826b07c625d4815896087c7172c2cf831f0aa2216c0c782cf8a6e34d435e86690b6e35846a642bd841e029c12e4251827e0944135c9771306167c29b8d350d6e19ac80a42518b3e35143648d59201225d46788960849f16d42b38465202d08961328250827f103c32f824f0422053c0a68225029635b413582bd0f5e1eac411889713b6009c18d810508ce10341d089151c52252407f82d301de2d245a6813f1b7211f215ec14b059e14dc2df8d6d029a053c108859f092a0f8c21c8d350d7a18a482e893910a61d143a382bc88731bc437987bf10220af601382bd1f5d0f8e24a85370b3e37f4695851f1a6a3fc435f86bd06861a043308de11a2d09ae0a5831f20b2110c4414225849e05340a78211081e101c24e814b044a0f8c3d787ab1046225c0138fb1063612d448a8e291b96252407f826a87c7052c24e8407029a053c108859f0a6e118c37886f30f7e34d47d8831b0d7a12d477890511b964044410422582961274203814d029e0844207831f063a0894383870b0f7a21140138fb11c52372c25a8f3710a209ae2c58d2505a603bc22e836b06ca043c033813309fa2e2a112c551063a0c7c0a58eeb0b3e14dc112826b1a6a1afc35e86770c5241744258fe7109909ae18e831f1dd61274203814d029e)))) (q (q (ReplayFast.packedGroup 6 0x16dc23784110ca2388c0cc88fb1a9a159c06282850f4a16d423786af0b7e0f8c1cc8eeb0f250f8e2da846f0cd616fc1cc8cf10f390e662b380c5005a0f8c2f685df0c320e640d482190d151e961f387770f4923ee281840d0aa60afc714896284cf03743ba8266833b067410a48eb8a7a38e4268441b99e2279a167c9c701ba106c06e89c7206a03744e38dff0b3203744e3853d0c86134c0d282cf09421dd420685ad0b0215ec35b866b0b6a16dc23282d108ba140c47589551f26258c678897691d70c1c47542cf881a23ec4e389110b3238a4183818f059e241a4e3c40d11de0374206853511f6276c4e78699138d273e06e85350b5a1664321866909a606942db82d1060e25e474b80e291f7103406e86af0d6219dc29a88fb0a06260c4e3c9c71c5224524e3c5550ad209946fe88ce91f723ec06e4979894216042bd847702161172488c50312e523be28189828ecf05e47ba4267881a16b44c782670507140c4aa426784ce10344d242679c52103447785ad131e03742cc826704d3155482f42678ece1dac14985551a9a41ac6ff826904ce0a0c35f86bd0d0219a46f08fb30e8e0d1c83a48fba07637fa421c13f12fd1e6618b88448f2f38a44214781827e256a3bfc5d71081088e11187468eeb3fd46d38de48d1b33bc2eb4665863a1b12328c1d91f6510366b580dd20e6103220dd0710d5510362e080dd098a16b4149859908361e043bf89a70aba10344e183971ad614d448184d70d9a1b24346812d0d0219dc6f084d30ace15a41be81d90432065c1f08664881b106c20685ad11f514fe09f89748837106c29f840d02d203742d685990b0215ec328855d1f26063c3cc87971ad614d448184d70d9a1194236846f08ce1a0433b89d11bc2134c2b484a108ba10540ec8f2d0216043407e8b668ca3106c29f840d0b023e4c4d9441b8b32037429f83a720560fcc488867b0caa1a54354841b0b6a11b423785350aa2159c2b484d303ae03141f386510eea17ba488c66b1bf523ee0a588fa917b04fc4ab453f81ba16b42cc853f1ad614d448184d70d9a1b2409686811ab2378426981d912f222f47fa84110906266245ec5510a6a19dc2b38569018a1a046f0837d005e26343c089c30be222c61ca866c8a7f25e406e85ad1ad614d42a886cd0cee159c35080dd12f210340a5847f0b3204fc29f46a18d422632206cd6b117a409c4e3813f117a03742cc853f1ad638a4206453f92ea35ac48186cd08ce1a044b8853f1dd6254a206c9c7117a037445883070d9a1a044e388bd01ba16b42cc8ff50abe19dc340853509ae15a413284d305a2098c20681a501c608e4103891091631b2c33486cd0d02242c7fa86af11da3bac482440d918e22c4775840c938f037429e85991c7a0374839813f0baa15742af831f11e926762c0857b1d9122f645e897981ba257e8398d6a878f15241e348bd8b5a22f447dc13f12d122f647d85ad10fa38a447e8e4b0d9a0c8433b86810abe0c1c45e820701ba16b42cc85350ad23ea4269826305a2069411c80e312233e8c7a748bd8b5a38a447e8e4b0d9a19dc2af80dd117a150482348fb81ba16b44888dff0d6e33bc2ea855f11f5244606e85990a7a0c7c71e4903920635aa487ccc502de2d02481c6cb0cd21d1a47dce29107d23d641e8e2910ad223642e8e2910891e8e0fc867c89ef0bec28043498a6a0d2427b8de48e0f131417d87070d7e36b206ac0d507d913de6a88ffc81bb16b406e89c909ee16642d680dd0f4623ec40cc31d20111e8e2d680dd139204fc714896681bb13dc82c80dc88270e1c0f484fe81bb206406e84f70af6104c4be850b0a4e37f4466888d0f462782209c2df0825206620984f70b3237f44668e370d6e19ac0a5881913c1223640e8e5b0d6e19ac40cccf113711e8e6fe88cd0a16084c1838211112238a448987a3029a2074810831b060a275c6b68eec81bb037427b888d11ea206226ec03f007a137247ac88d01ba06ec2098dc31aaa175a446c0dd11ea240c446890913b9223648180dd09ee16640a5888d121338bc2eb488d911a0c84804490381ba13dc2cc890291eb037427b859911ea240e82689ea91eb172c27b481993d625e42af83171a861b242f28db9103123ae7a180e286c337646f240dd86c20374489436186c2037627b891101ba13da1b0c4f7121e172c6c589090d961b2433085e51bca23ac775890311ea0fc41b049118a0638a44af46918a6e3c1a30fc5371b863bfc69a44f78b5a271c4e789ed0b5a271c2c08b990c3e1a444ef8d15133a38a4488831f136e027427b46919c82179c3678e4b1c52244230fc88f13da1e7c2c1857b060e372c2858dfd0296084448885270426232c4ef81430abe0c7434889d52042187c4f446919f361a425ccc9ed1732223c24f84a113be26dc7b989d4973327b42d689c70b060c1c6e589111c961b2c36486611ab238cc4ea849d13be33c44db49cf8a0625ea2f9ce6b0d5d135e7408d6a8827140c4be42bf8aa6155447c40dd8a6e166469a8eff0a9e13641ae8dc309ae13d429b84c70b7e16642c0857b1a6a1afc35e86b70d0219a42db86af0b6a119428182c3058e0afc6638beb208217cc25483f3082611644e78b9912de052c06e4fad8a061fb27d3d0451ad5260603d815092ff25fc4afc95f13013e7e200849309213e762008f93893e) (q (ReplayFast.packedGroup 6 0x28dc0028421032900261bb8d80800b3d04064808d009a012c0e7800500e6133c50380ab1e4a06cc14982ab042e28c40ae8111001227d2088c005011a02ac267822f1aa628aa064c08d000a3cec055cd53144902365228a3709960aec0398a37032a0ee451f80c3025636742668a3b007e04dc4fa8029038e17ac2f785f70c26061c0b480c91eee0d6403283a7011a3d8c03780ab14010326039812b146e06541dc813713ea071c51f80c31b3a28ec01f80290bde184c0c381690bd61804002840f085617c4503843b01923a9409980d9022104de51d803f00e628dc0ca83b9147e030c0958d9d099a3cf41e18a0706b200ac2078412800b28dc0ca83b91b3a01cc266813706e200145228a3f13ea030c79e83c3140e0d641aa802b081e0e0451d803f082717c466f80c886e3073c26584cf145e07540e48a26800b01cc05d8137146e06541dc8d9d038e0dc4207842b000a281a1b8c073017600a451b8e8f1b4628ea0e3c073146e056c503842b1eee01a474b41959e82292209ec62504d904de0958129145903265228a0f147501ce03980c9149103d609f87ea819312ec07a4073946e23ac039838d17c22e644fd85210a5627f412e81c7058627e2039ca37071a2f84266835501ea1484294852b0a3201040648195026e108409e83cd1b0605e403981e304b602a209bca3701ea065409b84cd1e2616442bf84bb086504de0648041071a2f8426683551e2614a42958519026e10ac6c183cd04aa07a4193823a832b130407aca3714460e345f08b991cb628dc47589f713e2288c1c684fb142e28540ed8a1b018a280c092802b099a3c4c207838d06aa010401b85290a32133c0f181e914262844521803d032a287421083cd00e6009c06c80f50c06360450c82c706e228220cac03d142a0314501802b08ca0dfc5908413032927c62668a231e2610ac50f4413899e085c20989f094430c246e54a0d8a6a3f8a4d5cdff12b923ae71e8a21148e28dc26583b9057623ac51e83d3147123ae51b842109960aec2c8858708b204c45068a37084216442c384cb057611644d589ad0b4623aa098c1311ea9288671e8a2099bf010c0728cde9cb70ee450f4e3d896238f2590c591099a15fc1c68b211e2538f62548a1e99bf133c266803119bd28de7a08a369c731af471bc669155138ce020804504c138be2b48d4b0b9d38061a587449bf737644a4891b05fa1f8a6eccdd906060bd44c14dd990460bdc3f94db998461f42477c8ef139936767398a44877313341dc4d538996133c78b4cc78286051c6a947a18f42246a141c283131d318e61188cf0fa20bf44574c239846260c18287f298470bec17c882297c307b427d4b99899607bc67c4b219e160d524f8c9f1142a0874508444b868610d21b8c4cb099a112c1b849e98a9e154c4dd49cf84fe0bdc14f41c783c6071a27cc06500c613e24e3c2990536318a4a2c3031ecd244680986f091f7252441180ef1399102e06e902d08152166250845a8f5b14dc6ae47a98942063c81246df86020c1436f42a1854217323d2c3f51c011e3e2a1859b1dfa364a3c3c15502a2100400e8fb08f0712d4388cce316820f4c66e46918b361a42347c3931db119fe18185ce8ce700d43884385870a3d7c74c465f8b163672079c4931f3e11cc32f80f30861197e2398eeb1e3a347c73f845b00c234a2079c4731dd6101c07980690702347c4ce8432854b0a94729465181921906231832e8bdb2ad40b08b968b7b157c23743a381ba171c29483a3203116b626290328ae3131429e86731b5913ee26584fa8ac31a3435b446f8d8a350c2b88e8688db186c35f85d08837037407881c503c20aca209c1e9036510365908c2302d62f821f1c5c71ff50b3e16785cc873301ec0c1434b81ba00d401982b6868f0374143902d1e190d162818858866b13cc16bc41309d90b3e6c782e6850b1aa43a342678d2e179470d4197832e121a0d4cd8f1b59066626281990d2a3fda0cbc6750c1a05d206ec1970b5a103440689cd01ba0bf4182896b1bfa22fa06ec1970b5a103414289c501ba27346d686bf0d023ecc0d2853d0b32134435b8d0d0d7a19a433b81a9131e16fc3c38783098a15fc2db8651059e25ac714830711fe08642aa8267117e3a6c2b442cf8cd216dc16b828105ce1a8c286820103fe0ff419a865e850b03742d6840d032e27346d686bf0d023ecc0d2853d0b32134435b8d0d0d7a19a433b81a9131e16fc26282930afe0e742db85b50ca20df413388ff1c5225ac14086a3066a0d2c32086190d1e19f2133c2190aaa18cc45f856912d60c2c69082631f0d08662aa9046835303742d6840d032e27346ff86bf0a7a19dc7fb89a8833317142b04197881a037426282930b3206643d687a90a6a06a432789e7043211b423782670aa60e5c20d86710d0219dc33f84d30ad2159c0cb81d70509099e0cc840d137908662068199035203742cc89bd13ce0fcc32785350f521eb426282930aa60e5c67882190ce219bc2de86810cee19fc32b84d109a615a42b3819704ce0d1c0ec828587c239c210cc6ab1ab2106a0d4c1a9081a066416788971dd625120d4c0dd081a1e3c0ccc0dd033237fa0cbc1d70432065c0d4426788de403c2de419984ce037429e85990d7e1a042688345068e3ecc01686bd0cd219dc35b87750b7e103426282930b6a) (ReplayFast.packedGroup 6 0xe4c2a983d480b7092c1248c7480b32c645888247164d00de1378e4504b2066c7c34033803e008c0ac40318a920824048823c802300340218da4801f00bc1d4837b1bc50036237800d04f600441a5400d801e16f400682fb00650036019800f001a16f417e80310dad00d628b8527048100ce02c85bd1b5a1af4334800d05a2168c2db400f801e16f46ff8058801f11bc155800d05a216f402c85a30a7a13142df80dd006600dc35f86bd0d0219a435183ef09a216ec2088465086a1d3a006c46f0b7a01642d182ab001a00cc01a80e3001e1ca41348292801f11bc01a803301c60c2c17885bd00b2135402d800d001e1cd423780350066038c18582ab001a36bc2de805900bb168c134405b83520b8202cc00f00b6016402e805f02ad18966c78cf485570aac237461d94a2056c56a45bd801e1eaa2b4c5a70a6e38e469a4031806200d419183290471145629883ca88df15a428a86b71a1a003c3d585a7001a1cd42aa8d4d08de1d6413f82f71b5515a600787ab0a2a169c33f86f088df003c006873504c609943928031006a11ba295c29b17f114560078744833314d40cc44d5801a07f40fc871280e701cc59743518b8614520cacb771526056c606400f801e0654019803506a20c9419480e30e86133e2d0861c86a3003c0ca84cf04ca1c8c7eb830906a1133e0ca84cf0d1a1a52267c4cf032a157c2b444cf801e14e429d87650e463f5c295835186a21d5a211c0dd1a090d461788195001e3a2413f830b0e8507d62468158832b0034399800f801e166c006819506a21ca20cac4cf001f1354295800d055606540078727060216f2007c4d50a560aac0ca81f509aa14ac155800f032b108c29b8551001a1c4c38e8715063a16940ca86c483eb108c0fa85611cb107d639d81f50ef916f6211800d0c4a1cbc39d85a70b791896006805b00b2017402f85a50b9e1af431485bd0e4e417436d45bd8ac2173a295c031006a081c1848e0689ab135427dc31d1ac11356006872b08461cbc3ba8730899f108c267874f0b4a2062267c537062e0d8417e842319561b9223ec0ef08810d8618b836088df0c2411c4423806600c401b84230862109c0198037084610c4232842112061d8a211c42309f610842a884991aee1d82211c42108de126421186250ec511be2108033006e10c4232890308f910867748e1a86c307f42de435985f611ba155c033006a03741838d0485270c2c1838716850b154418f8df4845f34046d384d480230374191902c801b0034774822e801b0a1400685451c69003e02d805900ba017c36f400d801a08bc008871d001e04fc3a74011850a0044714800f0e2a1b5c71386bd0c5241720cac3030dad0046117801105e206541494011850a166c018803500221c5c101826f047a173c2a486bf0e9240043aa4293827e1c5a142c22f05261b2c14242938cd214ac5548742850b340c3b94011827e08ba006c00d06c20044267879f034e037414286ed0112016c018803500ba0b741558a8880230034142854706c2166406e801106b21adc677829286b334042e682fb0e6d0a4e1178d03084208ba008c011045e0d8406e85990b060a140068547006600dc6e582f10b9a1afc35e86b70d0219a46778293092610c423285b91a060d62149c73f1a761e52008c20d06c2160c2c0857b0022017423f871908e6372c14984a108ba05f4192871f84ba34bc12c471986c2166411782851b261afc34087a501ba003439e8d3b0f110d861b0852b0e8616841b0852b045e0aac26b452b8a5608ba1b0c4fb001a0a142cd871906c2340472e873f05f638a43a9436189f600cc01b86bd0cd216d42db846505a210d42ca834b06c11c6611787191abe1e943b64719806600dc1ff8473086913ee01980370802124c21b400d845e1ce4006871f0e4213ec6818718801b00c401a8203001e09bc11e851d001a1d2c3adc4010926127c248474b845e04fc3a94739845e0a1439c879f1abe1dc239cc285072a08bc2a8866d0e721e346af876c8e7300cc01b822f050a240c232859d07fe10d406e8d6b09ae351c15544cd8aa222c2142c28508fb13343b14285806600c401b847d045e18942328285045e33bc681875a8c4b00cc01b843109261d843b2853d1aba1d6a14fc2d304fa0a7a301cd3f1c3514ae09f8e290ead14860d38e3a89f741cc20087230d9a1b2c34086690b3a00cc01b8d3b0b6a119421a84cf81ba1d0a210c13f0e9508be11784210ed213360198031006e11f624c8431084f12f41e44421884208bc3d5859b1b261af4334874501ba00cc01b85b50b6e119416884350b2a3802210c7ab0b3638e46c9441d898a3662209c57b08690ee61fa8ed4801f0c240ca400d801e00340a84293801e00340a9422f852608ba1b8c12917090d86169873e86b30b4c39c42ab85a61d0a149c7851c521d14169827d00ba016c16e859f00661bc44888b8905560a4c019803114ca2e04255835885270bc418482930f550d660af8b58855700cc4888b8685271c942a282a0845f1e142818758838f0d84357419584de3f5a0c3cea1007a2f3478d8bf6827b04f40c44137870211f2099c24904d904466978e450389038673380dd01c1032620e84270b2d02ae68186cb0cd20b4c2dc408d8aa214f46b586cd1ece135c3408ef280e7333c1e98cca8097132c2668d12800b))) (q (ReplayFast.packedGroup 6 0x2d45314adf8482335c1ba8cd0948b076c0eb8b6a823f29145a2811f16b128965128b429517073c0e581d494f729ec63d8a7b15152b5601e803b175502d606080b494c702d406280bd14fd00b6015802d0052298a567c16d172d2b061378ab2947b28f46094abd83ce0b7255dcaff177e05c461b424186ee090255ccab9192e2f941638c7295732ae45ed82c317912ae616282cb18d92ab616282cb18dd287e0608a1e945b28b450f411d8246047251eca3d17a92a4e0eb81db17f528b60628a2c848701ec1214a7b83ae076c53d8c6094a329446484a8b949a29ee15881d494a30dec6444a4d83b23172523cb8b03b22dc222fcb1d02da2b7a0bfc17f08bd0dc64fe8370948b0494091811b175d27d602089f481c706bc16c80e286af10dc1ab8f8500d9290e0f281eb01c502d605a80bb01862a5205aca7b017e303a059c0b515da02cc53d40b9817e02e45264a3f98f20b1463f4a3d82d62c6a08ec129023a2d2251dc041018e01b250fce791cee2c5a50cca1f14322b3a51cc6970bca397205ac0bb016a294251bc5370b3638ba518c28905161cec39e8340945f36b42d18e7a93f701ec4fd825903c634ba511c123144528b605b8af69457068431b82b8944f02dc05e8a4c944b05ac5fb4a23824e046c5dc412b823a04ac5a64a1f82d605bc5a54a1d82da2ba250dc16b02de2faa50cc16d15b1285e123824b15a5285622981168a33146429483ca855303741548596942700f401c8aea83ab075450981d318e1284e63d81d583aa076c6344a09827e1fc20bfc17f08b1077e0ef81c48cbf0a3c32f47078aca14ca312c0891cad155e1a7802685470a1c15182e78fe6283c3f8414182160502151c3131412063c38388230b360c3c3ea8537050e09ec17387ff05461f440fc8c23059d0a8e2ca85930b16163c101854904de08ec151832e85cf0c4c504830f0faa201c0c78707074e208c14385950b26162c13d858f0aae0cbc15182e70fa200dc7a8823885cf07e4611862505cd155e131826f0a0e1f4434b81f91846155a383c313100e0c4c18587d103f2282441182f1050e165438387ff1f2622642b8881c8e0f154c1c98707103928461858fb8941f166c8274a0994120c4418987be94130a1c3d8831f0fe5281e1cf8d2086b307e41ac4571872e154c2b84a0383f20bec31c4a018b06165421749fd824e04ac0968b5893f701ec040825c93f30f0c74a49f780ce3b1a3c6c5511a1106363c6818c834306840e447e58ffe0c4c3f247eb80d203ec1ab418d8fd622ba0a0c18d028127d6065806c93e30e640ac49cf808a078c03649119ab21b1a475cc2b0b2e37e40ac48cd82c2057c5b348cb851e054a462c31d1de122ae5568b8f02b6309a44cc81706261fb2424c8a7063e209a418c06500d609e21a8c2f906a1206628f85171c651fbe18e831f106d1fae18e88988f1b0c4c3c647b3805e00b40148a8a8f57239418f88388f430c4c3d94547982e2ff414d8b5a855f0abc7a6815886a307e42a383508f3f09f448d479591a20c84424478d861e22723c4c5a705ee14021d1c8cb119a04fc2cd88ab074623140a5828510610e8e6bd88cc8157168405543a187420e8a21ec6870cd238b426c843d0b69170e2ce86430cd2134c2db81a505a20aca1a6c5c31a79002e005834c871707a40f782b686af0e2c219433b86760d5a3c3c7a106260c74468478583d6079c11c477d8fde0bec40d440b860e102a3b9c1e5056511b61ca8f051b25089e2a1830508da089a3b8c5c31bb51db61cd83408ed300a40178ab88ecb00a4016802f00562dbc53183c316d91d562a187548ec701d40a847618a12130a3acc6cd0c9a017a3abcd071aaa340a3aac029005e395a0c0c0df030205423a9c1cb039a01ac012836e801b003466343a3801a0e8a3a7c00d0f0d1d2e0068fe8859b00341664749801a41a21fcc00d07f11d160068d0e8e8700347d8473f801a3faa39ec00d1f8518c600686308e7700347c04739801a3dfa35cc00d0d711cde0068d108e6b00347934733801a3afa398c00d1bed1cbe0068e6c88130034204472b801a3712394c00d19f51ab600686ac873f00341cf4405801a1012393c00d1a35009e006802680db003403647258b92171c0aa467f955219fc35446518196194210dc5410435002601f800888170a1c20545718b7e15c2079c49d01e5197e2ca865e8e4714d47fb47218b4a361a36dc5a30db5017e1ee805e8e3b169c4e744178b3e105a30fc59b0c3d1c662ce8fa8857f154415f471781663dba38ac0dd1c191c4e06e8e028567037415942b981ba0ae215ac0dd056916be06e85ae830f00ec0c3417982f23992378c0dd1a2d062e101818a8aeb17142ba46ed84063eea372c0dd1d051b7e24e907c8db716fc71146d787ea35fa362c5a11d89045606e81148d2b0c846b745ab8b56397a346c5c3201919fe2d08eda8b7b14e47fe4009818600222ddc30506021f8a2b0c5611b25135617e8e1889a335ac6d88de08267074c6e68132898b04ac09485b888df2fbc1e98bf08823010402183ef82de05b457343d596822fd40b88cc48697039477d80ae856f037415b40e181c22b041bc8aba81c30ddc1bf8abc819304ec06480e085c30ccc1ba834c85570ea46be42938b920a1c729426999762c9c1e98cbe84830dec66641a98aa6055e33b8fe680bf) (q (ReplayFast.packedGroup 6 0x14d414a841c98db070c6c685068cb7196c22049c98aa62724391824f092a263a635c5371de9106648b89570a6e0fc407784670831313629b86338aa23d9a280c5010c6623fa4b3c5a50b46259a562c30305fa245a398c929136a256c1818ac48cbb0fd42cd8d328aef156c32e82188a27099451b44c98a161cc438944838b9a1adc33584850906144c2bb82ce87ef13241fb86a2988b19742b34b9f8d7e3972347c4031c1d19962d38664835314e40d445c587ba1a3a288c27f0b4217142884ac58b4e140255fcabf18891ad62e486b4838307047554a85820635a250bcac5173e056c62648ab91562334542815d14d919e650b815b0cf1319e125824d18cd029669780a4955f2abc65641bd837a0962316c5c70a3a14941ce862c8b2304ac5118b628897222442d82f7109d00162bf859108960012114c3870452273a28cc00506861462634c1e7036131961018f2898c30e247e54c5d88620e247094c59871a273a57ac03f00722bd262bc4051c1e009a617cb2917d205ac61a4b4f84de372c197807904711d3e06f874e8b3b1b2c33486cd0d021bc42ca8a7c89af16742a88d6b09ae1b3416886771da20cba572cae5169e408a614c9f7065d1e16197878505b91fc62c4842e85e71fc43f082f30f9d2e9662b815d17492de62a88b7898273ccc6f94bfb9de20c745fd4c119076328a607c5370a761f3a606c8230b761f42603c2f512c12b2e6ec891b05fa2522457c0d31d2921ee0328aca862320d418888ae8f5729442f747a18f421eaa1a2c34510f52fee18d87be977b0e241c18340913f0c1444f4a4f85f62f423ebc2fb06021f5a489c13f12a5217652787f08f331e6442e832111c51e6618c879891c3244c09f88e096fb3aec2db460b8fa6182c4714b75840a009a5b9c5a31be12bf657e817117792d0642f850310fd1c3e06e84070e1d20e641f850310712bee09f885c95b3245418789828a5b14b41e88fee93eb27d45be4a7594ea2eea52dca5b15f52a3e4cd813f12a129565478b7502b6301a527c13f104519e633c82470496293a33cc67914a9285e50b8b7304922b6259cc80d0a061fca1bacb3106ea2ce2593c545164b07e41674ae595ca05b40b58b2695cb2f9c0b78ae4959f2b3c5a84a9783b6328205eca97182202f45414a97818202ec54b453f8a7e279a518cb55048e2d6a498c5a10b3e24c22d5c96104d623da240c4811ab6173a129c27d0b5501fe03f82528fcf315c5fa816b16811c3e5188d788a5b146c29683ca8e07201c09f87e686c731cc5928cb519720dd405f433386660dd41b1408f8c1e18442fc85f7011d137638784dd0e052d360728e6294ff29fc5a68c0e97f3092c38b4bf78b6213d23d8c7bf027e1ec25f7cfcf184d0a2670a828896db050c5b6437182460dc2517c53d145d1e7e140879e83eb020c0fa42198a7608620c0c07b030129360ed8a4c81c70c2c071412b824604aa05cc0c301710d2e0be834a826714e47fb40bf807a04ca007c0bf001d02362d0808c8543169c150478f8a9e1e3a3a4c5b10e910fe606e83f897d70c8418c87aa921f243c62b4a1d9576286c50e4be588c63daa5f0c1831f6e03940134bdb981604945ab4bd78182030c64744198ba2169420c4bd1827e1f0a051c24b016e028c5e5cda104d9139e27387528893112422681829737172471f4b598496027a549c5c905d600342cb408f811e099438b4a8d858a0b0c5e5467984922a3204ac5870b0a2d6404a44d38cf2134a21bc047004e101419b843683b32a4c5fc81d918152e665d68c0b058a30325c9c4ff09ea018c0f18eab01592afe55f8b9a972317bc0048b8f80722ce25c6c5170a3e096a5c0c5371ecd0a2607881cd05120aca5bdc0df1e1e0a1c0ac4b6f9f1229aa14bcb8d170e0a5c5b74b799d6e15aa58ec5350a760e8a3a7cb1d0e9d2abe65383a9155d20ae41582f910a92dde29b85390ff92a260ad8a889523056c5484a278a6e37ba059ca2701652dc61ee8ce496db051c5b5c28d004d2ac65588c2e96b315241168532944f03045134a2d8a92081411e4a1f943e28b25a4c7fd00b70f74402405980b601645a48c8095c305b40b78ae08d6b1c4c35a4ac398962e740ad8ac2969f2eec0b88afa95632ac40ad8b92969b08745ff4b4b9f5e355a28ac25d1e3e1452586c01d20a9068631b81a1056d2b7662c8ba702b62b32537cb0d1821047e537811e944b289455d4a5b94b62b72586ca9702b62dea2abc39f0aae2c325a4c24d18c92d0e39d82b4965f08440134b2182763a5a57bc289056d2a765c1815b15392a5654a815b16f12a660388af694df29bc557815b172127d60ad8a9883db07b44fa4a7594ea056c5a7405b80b60162575c5ef0c4609b4123824b15d52afe0ad8abe963b00540a84aab98b22b340af8cb0950f145c81f4a6b94d62a1c5b24a6b9556057c0ae8a6a950f365c541411f98522da40b08a86823b047408f422b8456382a35ac13b0d690f362a483cc94b7056c52d4b199ea6060a58bc1f90c6927a62a889e8962b07e417d8570947f28fc5e842cb97ae324c1658c6a962314748034b0d804e10141a04af7813e09241258c7295db00fc01c8b14826b04d47a9429b85362d82295cb570a56302a21cc5370a7610e2574c5371dfa389214dcc1905362ffa533c03f007a00e45864a63805600bc0148a66816b) (ReplayFast.packedGroup 6 0xd9c13083e113b509862cd85371a6a098435b89af2016270200cce4704f6051c0a1814b0c9e37f400c8b6d05f20afc1af8d090f5d0d7e2cd85370a0a18ec3bc42f98ef61d0407782f8803337f418480351c8e164c13d821100320e6c5038f650a9a0d0c327835f1a1224cc20c88fb05f227321afc35f13ce25047378a2713890d7e1f889c3127e3e9c4ef43499e62315a09ac5950b1609ec2c181470422050c04b8a6b1e6e347c50087eb00ce37ac0e284ff09e20d7c1a4403584ee1902008ce470b2a164c2c183090422050c0a58dfd040e063c7db83d7006a281c2a68e851b82024c58c818300d2019c78a813500223c2c197826304c224e477189d684c3098449b89bf1f4e27521b3c9d31202133c49a40359c8e3edc5b6858b061208440a58dfd072200d41b3834987ee276c4d78995069227621fbc26107c32414267893684c313ec13043d79c8e063c13d83090422052c6fe820707ae3cdc1f08e85057e37040498b19030601a4033810300220cbc13183f71a1224cc20c89491dc627b220cc3f50a6e1b6c31d89b887ef0afc1fb89411dc627821fbc2bf07e2242c4e1893f063a373a1f8c5371ece135c181893a87c3126c1c88a6a87af391c0c78fb716da16542c9858b0b06051c184821102860f5c24c8e0f0aae1ad421b43d79c8e3edc5b6858b04f60c24108814b1bfa0e4401a836706bf193c15f835f07ea0f5c1ca8d190cda19c433785e70d121b041f08e2d0ab6341c2d088d487c3251c71389ee87af0fd432783d7098e19fc493875712390f5e4c2892313462684181848086bf0afc1af853907ae0f8447985c512190f860dd89090c3e279a1ebc9e5127a25144f14367861213ac1b38de7047209d47cb81c509d900d6543906500690e467a88e9500c22c621afc9991336248447485370606199217cc4671b2a28147338a4085d30c4c56c42e185ea0be445242d5864a12dc535424f8a0626a2110cd510b7906b60d68221049e276c4b987910f2626bc4ec89e905fa14dc2cd85cf146e1afc35e86890cee19a46e184d90ace16dc2da81d306be0f8409685030be1093e110824f035a0b0609f897f0b363bbc69b4221835a088416089ef137a156416a89e71a0e1a1c34c82e11bbe2732170c49f1b3e0ba44d242c1844206b4160896312fe0b544bb849f0b36341c6ef868512d617946cf8d9312a90b5668582e10ce10b0617e82c105aa0e4429b83b913c90b5616a82fd05820e461708b9e86930f743c742e18d12341a16ac2fd0a6e27a42cd85cd0d7e1af433482e11396063c16a42e188ce1d1c4f542d58cee31ba160c53713d216fc4dd859b0b9a1af4140843c844308840d6813f12c21d5c4bf4221835a27a4160897f0eae0882160c53705fa3d9a110c5d50d9217944d541ad835a088416089db12e6274c29b82fd0b36120a167c55307ba1c8c2de82e107ad0b0612785370d3e25b46ae895884c314dc4788d5d1201088611089db12e6098428189c084c314dc17e859b0b9a1afc33b89af093e367c4ca872313ad0886110824f827e25c2110c5370aa204fc4ac87510b36093c4b28cab1a6e0c7435f88df0cee0984110894e84c325941a4896e849f1d4424f84930eb6367c3a585310a4a253c6c985610d7e237c33b8c6c8443082c39f41c3883a350a0d6c2610442093c4c188ef137a154c0c781ad13ce0e5c68586710cde19d43348d910d0615d448a88cf04de0c2c19789ed05a2374a0d6c7af137a127c249875b1b3e1d2c28e83910a6214940e182f105f2233c0d68ecc8387269429c8553050218d448a81c31422096c46786c3064a2c5c04489f2849f170409f89610aba175436686cb0d921a046ac824f1a1625d2127c6690cc2127c127896907e2167c80f8fc505820b1451a86a2849f0374249840114fa25ea110c221049e258c29b859b0c7625dc24f82cf12d6119c69b86bd0cd21d1c4be42cf8b36367c4aa8d930d7e19dc165c72312f9093e110859b0a060bf4140818f0a6e173c35f86bd0cee19a4165824f138a27244d4424f8502166c17e85cf059616fc35e83f70cd21afc33b85370a06093c3cd879d136a154c16785b50ace16dc235846907c20b546f18a2f13c10b3e39189e085971adc33586bd0b7e0fd47f0424f85fa166c2e786bd0cd21afc33b8537031e127c24982cf0a1a093a110c69f0b360884635859b12ae119c69b86bd0cd21d1c4ae42218b3614141108c6b0f0108862cd818f093e124c3ad8fb71b3e05247d7874b0a3a14c4292873b18d6252c2b08d3711ba1afc50881c31fb2186c454825b034a0c14044822084c310643a689bd13062524477879f1bb20b4c28889e70f5e26f424f84930eb6367c3a583910a6214944d28635122a070c130825b02fa0ca419282ca8c6b14e42a981fd061e28cc31a474d827e258448c855d0b420b4c5be441988321d3448d83030b4e173c35e86690b5225f23a6c4190e9914461fa85111a151d362cd850305fa063c29b85cf0d7e1af433b86690e9a0ee463889c51393127c4e44c7185fa14dc1dc85530b36173c35e866918e231ce4a085a913c131c617e859b0b9e1af433486bf0cee14dc637c49f0926093a3a6c92f0b5226e220cc4190e63340c20ecf030d91106634f87a50e622b1448b874d093e10642d38e270a6e15442498fa50d7e1d2c18e86770416237214ac6690b42))))) (q (q (q (ReplayFast.packedGroup 6 0x66e3b680db8b5e1142061c0c318920df461d40c386fe0dec61e40c186fe1702045cc49188230ec5ff8e4316c1001e1018dc0800b025478e80110216043402182f5042e12d425d8559087605a40608323064a02d40be815903ea035c1b88007046a012c07880050ce60754045849b081e04dc53180db09e6030c12b40db94c629440e240c389e6284c06d408b85ae0aec1e5404b9c8a066c12c400581e20fc42b2804b09360ffc00284590b0a3e0a025c5191f0615f42c2858d0095001e1b8808100de035c0e880b5042e004421d8169005a030c018823d09363c7c20781f10b6205fc1b48137055e073c296800709ce022c12b84f31529095e5098c4918760df4235408b8116321c0e2c46b007a00e4584408b816a13cc50981c508d60b0c04541c59426127c6024007805a02d40038ab1189e062430786130bf22cf404f803904961eaa003c0b5000e27d460a4007956e001c0c4813d0c26092c33182570ad9001e0168d2701b600e400381c50ad914b61b884d30a5a00e42f8849f06fa3272296ca5315ae056c57741f1805a0dc406b80b5002210ec0b481cd09ea29ec0f8806d06e611ac01e803914262c24279c67902790dc61b889fd0b8911ae05a85ef0be2184c0c48c5285af16c424c82d71d1e0f421f8c5b11f1e11642798f4707fe11aa14dc1ab00d9095e1bf8470838b11c43338c0116d2186475840db893e3152062c1cd0396007403180ac81870ffc24d8031145a1022060c0950022042c02182f5096a12ec6d4817d0066074459f878504ea1ca40e280c10b620da40bf84f31f1e16041ff85171e2614b424d40c1812a12ec78e85d2812b0bd410b84b509761564008843b02d2116c02383f10b9a180432083230466060c1cc80c71ea2146c0ac803313f20edc2c28587012a036406f8e751d4e04746e0836f14f6091412b83730cc2030c06280c1147d031614d80da818703140618b988cc3197401e803b15aa04f45e2465d8bc63cac2f786050c26041c0c48bac8c03034430045cd88b6011c2d885cc8c8312ec19783f10022156425d84b508b6011c17a832908c60e6474a851b006607441e285b10c82080c1b78f45047519060088559097612d432043f18022156425d84b508b6011c17a83f1064a0e6428d803303a216c432082030c0e0aec1b7849b07a201ac79746418732116c023851b0b6200cc7de87a88c6b35d408443f18ab212ec17a803507e21806137902487e300d4543823918ca409217ac0110c0204347f984bb061a180478e855911550b8617082f507e118ce418861b9ac6047a305c5b106dd0086012802106de01a407d46079aea16c4369836f00d2347a300c4b50ab2004422d8047061a12ec0c1839904aa146c0ac85b101be174e27a811e849f093c4b1451587a214522b9c5731965173603a851a8b8b306c092812916c515b652c856d15f117061bd8cd28b5b16b401f8039166916b666d8fc886f30de41be8cc88b2703c40cd8d408aeb1a6c539815b175915ce5d4815d18b5146e0e8872f021a0562025c8eb08b2146c025456d82b62b6a2acc4a1002113a627482ba8aaf16c42b245138a26391a06dcb61176e30ec34d8c490c0e180406d451380f23eaa025c03306de0e0c15d852d00961462288c4df0ac914365d28cae869329ac5ca8a5b064a0d22282c6c3006a3a52278cc1f02b62a8a212cf1d084a1172269cc1b170a056c54f449f86fe17c2241c03d00722c2a235c3d10935042608080ff1cce0422234c21103a110f6562892c886f245c46a8825125510762008432883304fc4a643f79796027a1facba118a2056c56443f185fa227a1f0c13f11c50f5e2cd85d28773182c18182fd11a10b8617a82e112310bd617f82f5060622b21b3c9110d910d7e1eb85bb0606229a1a4c24b14dd0be629a84d2852b0224077846714d104d65c38c1d02b62a8202ec56d069900460d6818f0022052c09a850b1c5207cc14a805d06920c1417c85371aba197446142f9860a0be43d288ba80bb142c0f98e2900ba0d2632782bf06920e5c1af88c113b6241429d8d6b0d9a1b243468d590ae50d7e1cb83f5090e19c42f385ad0d9e35ac4f6434986ce26b202ece290c9e0afc29b8e5d0d6e19ac02e83970ae61a2a02ece5d0d6e33bc7148d6b117623e402e89b8852b0c1c14a835f06920c1439888c8852b38a418382950693231c4f3853b09ae277a14ac2bf189a2324289890c826b06b40a58011026a0a541cd83b9072e154c1eb866d06910f5e4a482ff119d0ee649682ff11710e6e18283030a6e229c6ae88a0852b06b4008814b026a0a541cd89db126e23046b586cd0d0234ec4ea439b8736120472e86bf0d0224e44618d3b13ad0e6e72e86b719de35ac4d742958296193c1cd8295119e252416986c513d90a561fa8d6b0d9a1b2c36486811ab2342c4968295136d0e6e1fa85371cba0ee435f86bd0d6e1a046778d6b125e0a544dc4135826a0e4446382ff127d0e461828303114504d609a89e7128238e47124135989a04d21b3c78d13790d7e4d98305116d0d2649b82ff11810be64d68305116909ee2b1825c84c310e43194135918e24fc75c89de8023063c1038dfd0612391c01a8011169e09bc197801980f23d3a008c18f1bfa0c2401a8e470b06051c10881430296004425484ad095e04d400c83491ae500660a58dfd0032) (q (ReplayFast.packedGroup 6 0x322a08ccbbb183a0b1461940d1802212847db84c308e6003418482550306112422285af1735030609481231fbd000e25b8002801f288c2c88121168900160c1810d1fe5000e25d8559002212d40028fb70006041c086810b001e0c9406882111ed601d47238729004e0d94692400f8182003a083cfb703060e6412a83091c8e08442c5872e818303041848e4700f20cba060cf6b00c606da007c4b5005e0cbc184825503063c74007402f8646118c7b582071e9d003e7db800d0b9210ec0b4832f06e20c2412a8a1f00ea30b417686c31ed60e9c1e183b709320f143b28ea3001e00ec2d78a7b08a201240de85ef0c2606240178c4e809300fc5c7403b89c213e2007c10d1f6e068c5f0840903ae0d02001c005097615647db800d0b9212d40088003001e0c940f282110362391c103826f04622db4692833d06d61c1a007c003000a12d425d8559002210ec0b480b5020e0cbc18481dd001e3c7431a85b11e6e347c207842b00d2019c08c84fd03aa1da401d8ad51a4e17c460d8c05058630c201dc1d50312185401d80491571003e0028003020e12d425d800f0181041e19181e7042206d2060c011016a10ec0b4832f0612077476e81d5018200061b881890c1e1814000803b03362ae201dc1890c2600ec2f74001805600a4000810714c100ee01e803b179d07162ba8b56811f023c51882470d362eca047cbab0d362d52024c0491ec20dfc64f8bed058a32da007c003000a004425d810b001e0cbc108878518d1003e0028003097612d40be85930ab23edc00685c902d20c8c18482eb001e3b7404780e183aa299c1b880b50312183c30985f9038a17bc11a80e119222a6459e41c5805600a453641bd84820de4670400f81ae0044085867308a2003c047cab718120b0c610400f811e298c06b867303aa0dc4007408f885216ba007c0b502d206243098011087616bc20781c504522942001c0050ab2004400183250286003c78e863501f6162c03380611b96381413c400f8976000c19280110ab200147db8211028e102425a800f1a4a05fc6e58e050b6218ca007c4bb00060c940088005028608442ac8fb7028e009c39e83650c35000e25d8559002212d421d8169016a003c78e8f371a3a347c31a845b081e10ac0348067023216c43d984fd14f600840e4800315aa349c2f88c5480071ecc0c486130cc6000c52885ef08e200ec5e94003831218442fb87b30005003e0028147097615647db8011096a003c19184630422023c0c1872f0b16372c056408f800a12ec2ac84b5001e0c8c008810b05ba07bc08f404f87360e42007c14702863edc00680110b9205a419782ed06120bac007845b009e0cdc01381a3011e1b4c24d419b86fe2adc03882c509a5023e1e083b5011d013e22d843b009e3c6c04a80c198422adc1628bbe80e7198c2f7803b17722d140398bb4812b0dc401680b50312183c3098605018202540cd8575148d025605a809481b70ffc2098d74818303045588071058a1a6c5c140958bde00ec038ca7902b62d4a027c45b06e200b405a843b03461cbc204873d0af610d424d83d104b613d4545804f15aa030c2f1860516d21a6c5df404f86e200b405a81890c1e184430986050bee013c52885750bde00ec5a3404f86e200b4001c0031e5a030455c4003807a00ec0018bc114e22f241558bc6801f0044085817d01ae01c4007804f18b2316a047c3370702348c1b7404f83460abc5f083390a660f040de400f83b20dc401680b50022003c027849b07fe10d42bd817f1e36316a045caff04962ada027c17d08760e9c24c808f0326036c06181d906e202d457a802f14fe022c60c400f818605f421d81a314262f8402783310ca6023c24d840f08e230f4540800f1891023e24c809480e305f406b801102160dc401680b5087605a40c4860f0c2617e4038808f0936103c2148451074a06f462c8a7b06e202d40fa823501c22ac46488bf9167906f61578dec811f05f406b810b07820ed429982af18b2023c5268a4703362a42047c17d01ae042c62c8371016a05a40c48613005a023c30e80390bde08d454a408f82fa035c0858c59016a05a40168fb7011e07341b9806d037a06fc2b2423586fe33aa0e6c4e90469023e1d3837102d206240168fb717c2102419b817f0b620734122813d046a038410e808f160d08d61b881890c2a184c5c88234855f3edc12c81a317c2102419b855702fd01c61b880b502d20624309817d002200b421d80710936103c1ff84350af605fc2a581d71e3629ec0fa8a511e3610ec11441f58cc607d42f742298312184c331822904af0304668837d19c108a679681f588e200e42b641d784b2068c5f0873d067a1c1a038c16902fa042c7db84990a2a02540d1807113ea066e0eb8a4503b62a22038c371016a062430980d7005a01c40cd8a510bde00e430e419b8452273c1b98aed0bdd01c61b881890c2217dc30785f9005a066c0fa8ab1046a0dcc03681bf0ea60dd4070807116b108d61b88f2d00722cf20fac1890c2217dc0608f2d0072000c5988b070556297a0cdc229139e0dcc796803f0072000c5968b33160a0aac52b409582fa3edc5f08409033501ce20a8470800b004404a810d1fe60012017c073005600bc5ae40738b5a3f2424f8b5f082a01ca0f8c1371dee13d20e2c6630bde11c401e8039161d) (ReplayFast.packedGroup 6 0x20e418e8b408183051c01340bf9dbe16e2038c071177d02f654d8b7f02b63052051cb9702b630d204ac50312ed003678f800c811f01d424d80970b8e123427c84df024500e601c842481172cbc0ac40779b0a328a039caad151a2f72026c323065629aa025c3ff08b602f422e86f5085d01261f0891480730ffc084402d89e22e22007c45b0c161172003c12b001d000e5628c070879000600880031dd603cc25184070b8e063c0a580010d76147429285291e6e012c016803908ea11dc003804916223edc3a581ab09fe2b72024c18f0022000c2518eeb005a012201cc4c308ba34b422d402d8006171c0088eeb031e128c0a580010d761474292852901e63cdc02581451f5e010c085817d0e96064c0168475097a3a647ed8f950e5200e458880d7053500e600886bb0a4a171c775818f0296147429480f31e6e012c10b814502d218b4282806308c608cc2d784ff07c629ec148804d1cea287c039818915be00e2039ca1f18720342026c0c1009a2f6c0398b5f15a2028c5ad4073824a3072025c30d00ee29aa016c0030022128c00080430e9605f40798f370d7614a429285310296063c77585c702d2130c63088af14d60b545ca8a6306460c3453780b304ba04d41b88217162203c40ed819f035613cc2d7811908a20dcc27f8c3e8003000c00880f31e6e004400184a31dd6063c25a802d009200040398ac1031e12d4000802d0022000c77584a308b6101c22e85b10092012a039c0110006128c22d840708ba16c402583290282060c31980cb04e21c9c08f404b865e047c1c38dd080933d440c1402d831e00440018eeb0002141478e84a3115500060018011096a12dc251814b031e3bac0798407064a0c8c1868217005a060c22e845b1e6e3d442d88f57031e02d4008843b02d2012412280010c6e3c6c12b8a7b012a298c1b880730c4609b40ca8bad058a302a000c24514c602d41b884f503aa095c0008ad50bc63cac30281c48093298c0c780b506e210ec0b487a9018a13e4545825700022b542f18605038a023c795402d9e3a0044001814b061a0c8c19284b5096e063c77580f3005a080c1228371042e05a40be8a1f1e3e096413d8e450096003474a806500c600ec697802506a60dbc73a8257009229ec79585ef1e323052016cf1d000600440c784a31f6e1cd40a5830d042e0c8c19282f1096a12dc77580f30b8e05a4246817d020e15941158123017e00b404580c7018636d42a38436818f031c67c81cb01c1030e50f8371042e076462180c3018f01ac1ad40c399f2072c063408b9e3a00b40be8a1f06e2085c0b484f514f6095c02485ef0c26062460a808b1e5502fe0be80d7143e3c741b88011021605a47ab87531cea04740ca8121039e13cc0618af3017e300a090c727156d04760be8a1f1e3a0dc4008810b094605a409081cf023a13cc4fa411d9cea0472090ce7501ae287c1b884a31f6e05a4036872706e60d9454580c70e8a064c0904123845a08dc2994107864a063c25b817d143e000c2468323096a3c741b880110216128c7db873502960c3410b8eeb01e6101c2e381690b621b7c22c87451eae0da40c98205020e035c531806d039e06fc0d581210186284c08e85eb16b62ff460b86171f41048653184f3031200e46438c8506fa323208eca1f06e2030c08c852b0f0d04665098aea820f287c1b8821702d208cc11b8e751a4614cc2888a7b04ae00e40c480d1818e30da01cc6110c26185c2f7803d0072120c5808fa115a5031e5098aeb182902f62bd858108b9000e0c7800280632e9c674841519a9008622d80470b623ab4397400d8406012c11e400599322f9c1638c748007001468f80111e6e3c3c78e8003094225e422d833f0c0d001600680050006004453588af07663f0425084bd1ef2008406388ae80433edc03a82110286041c7238d21004e05f4692836b006e1592006c0050006004425084bd1f6e003478e86351e6e037c1cc845b0af616c419f8021004d003600884a11f6e001425e80d106460c940018a6f026a076c0188e11001a085c18481d10066046405e811d019a05f4694845a823b2e540b48be114b601bc12583f6823300cc25083e90232146c0ac85b1021a3f7208cc54901063f52006c0110006001425e803101a20c941918135028212847db830d0b920bb41758147001a046422d817d15ba04741a48003000a0e3c5ca82c314aa273c01d8d4105a6234c46b88d911b6357c46a411d871e051c17582ed07d618c44e781e9034610245fb8a9282330044250838308a2060c5c98adc8063004400280d100060c9419184bd028212847db857b0b0211740868119061200cc0ac85af18ba00c431881e915b9046618682ed002200140688581097a15ec0bf857f0afa000c2d78431026e0cdc1d883bb0a663a9c56e40d1915e3f0418480c79fe600cc08684a1097a0fa422d85cd06dd00be1628a7480130dfc1bb8cd8800b001400884a10006130c2398e67133d00160088003000a1284261847508ee3e24003cfb70e51001600480110942000c261847708ea0cbc5f2802f000a031c51d81e7000e3d3a017cabd005d002600884a10006130c23b847508e6399c19180d11fe600cc1868005021a085c1168233018e3d4451d81cf0942130c23a81690f5209140e0836f023a04643b28bd7031204f430a8c8f0012))) (q (ReplayFast.packedGroup 6 0x861b88a63004202f454b8f2a804300f430f87a6800f126c01d84a90136001c0a5800107f2008406286c3156e03644898313115a258404483dd158d036608f82f118990316137830b01c628ac0e24021893612340a480210d86047c1fc85c70646056c06240c78bb241444bf40c5837a15946f64021861615ca006c1b71cb9001e003800d018a0084586826f0222078a062cbeb156e030e7a881a314490036003800d00431b0c0f1400d861215ca003c09b0aa2126c06180c515f6001c246800d08c2031a006c30b01c609bc01b81c500f61c3c515400795f63b0c35f8689000e0c34361811e800f2c34122843b04ae085c101826f0222298c00680b500f6054406c80e5000e008426e865d023e0c8c53d41119ea23a5412c8063022103160618e29039e283c428887d10da20cc16980ef05fe022431582528187030c0d98a0f10a2133c422409b8022026c06281c3039e00740f1c31f156d031606281c3863e070c09140c5836615cc17883090d8608f455b409b818a09140f38afb03c607a406383051cd21adc6778d03027e23d200ec09b1f9a018c00e41e9861600dc745811e83c715440f141e78aa238a40f1c1e30ba9073e71483090a0a073a062c0c501872bec0618d60818b03140d9c307050e108c15a81e71c8e08440d940c583c635140e681e90d86031469b86bd0cae0c7411b41e98612141408f41e38d961b2432b85e51d8608c20e1c1a3156d0316419888310a221f414a886c807700ec7498e968077126c01d814b018a070c59c808f94122ddc76186bf0d6e19dc677808f03af1f946a241c380020fe427a41a183c60682062c49b029606b40eb85511412070c0eb8a090fca14dc76186bf0cee023e7fb87028077023c10a803b0936031401d808f05e207a40fa421596721ec45048205863e35820facb39189a28220f4c49b05d607a20afc45908b616c47918cf2811f126c01d849d080e023c0af878b1d2633cc22e845b09c613e4393415f85e20c1c185832504563dc40f48d250e763c6c03d82590872057c4778283049e39746a58ff682bf313457d831f122616ac1ee8ab0811f126c01d849d011e057c0628acb1682081445541e98b5e35e427a41c785a6214a0afc08f12660c8c0af88ef0a6e34dc35f867705063fdc127415f861210e4361811511f6252446789a501120b4c5324115926634dc35f86bd0c9619dc3148279022a3fdc82e892e822b4174493408f893600ec24e808f03dd0316203814f029a1234108802706820e1c39e80999ba2358c197408f893600ec24e80c5013206f4186831f0146068c047845a81332bec17885370ba21afc35e86770c5219a404c8442818b127419182f106121b0c13081c7014b21440ea82d302bd02660f483dd1552212a01dc03b03ae15442ea86c91e06045201dc4a9045a00ec1788323064a0c1c18580a5037a1b0c7b8849b01ba171c062809900f61cec79f82b70b6613940d28eab03e6071c4778e5d0d6e34340fa8311044e0a0a0facab105ca08520e3c31f014502668298098818b03140e388ee818b08a405140a5961a126c2e381f50aa22bec0638e5d0d7e19dc10c883913f606f40638f7101ba1cec79f82b70b6613940d28eab03e6089c0624099837a3c7c04c825901d20684270904881330adc6238258803b3d4404c809b04b20074052403b807608b6455822b90f63a52102cf5103462fba0f7c505115507a612081d480770c8c19283710075048e6178e8b014500ee11a82f104560c3401d88ef024624cc47785cf0d7a19a40518205001a21ec6e3412385e224cc2e786c10c121adc68686bd0cd202147a88e95045a059c27c829104f614044b5403b837a154418682171ada0bc424d848d0b8e07a47a88e95011e08cc1168123143e28f427c803b1cea09ec11481ef06c508ae11a8d6d05e20c2436181e90456397435f86bd0c9619a413c825b052303bc80d4279931e26a46a788be84b72b3c5b341e98aa2285c2ea86cb0d9219a42f28e5d0d421abc0f4423585e207d411a8d6a8483213482e8870840b081418a907b12d5071e72e86bf0d7a19dc3348205043222cc45f81c7118508f621c855106423d9c47e88d911da226c077808914d908de41b884108fa20fa11ac6cb0d92195c2f28e5d04632144441847d10f908ae47d81d91745081610288fe845315445c08798842b258c1ee8954840b1abc48341f590de225c44281c710fd07be0e690090d4207a42f98d4283d3264c1ee89ac83bb21bc1ee887883b33f4c4e641d7904620443ff81c71019028e0518ab483ab21dc1ee886c822b1ff440585390d9a1b2433b85e50ace379402d40db88e6036a073c0e70229073e1848b4e839b166c49841cb9a8e35aa0e4cf97172507165c686ec838315141ac41bf86123ee20dec4cb09ea29242548f41149506de17e89671a6d06c61748d9a834703943b1419f855a0cba0cec1551d2234aa0cdc455089e1c4a0cacafb112d064e42b813f10f1057e54e8c18805f04d40178b9482b7067457b8214828b1014219413d85fe2142095c083091e054a094cc4f02be2b1a090ce47088e08e208ec303060a209a08ccab700e205b455d410990f62b72083cb2b143630da035c06900d60b72079cacb07720c5c3cc83030f29038648989a481a3037c3b140c7905204fc41a40c590de215441586388187) (q (ReplayFast.packedGroup 6 0x1af433b8669007a2a3c05d859b01b734dc0d486be81771e044da408b8b3634dc35f86770266256a01ec293060e40dc4cb89b10e462772014c0070016000406e853702d200446dd80ed0b3634dc3608609007a021c04582fd02ce058c01480bb027e166c69b86b71a1a19ac35e86690ed626241cb867d090e13140ff820107fa0fec2f08188811725546ae894a810f166c69b86bd0cd21afc33b853705260c1c81b89a31aba261201ec59b1a6e1b0430486b71a1a19ac35e86690d7e19dc326864b000203746dd80ed094210ec0b4840f072a00743aa803d01160bf468c86a702ce058c1fe83fb03fa07fc1008087098a062430786110bf2177c2fa809f059e04fc3bb408b8b3634dc35b8cef0d7e19dc00080dd1b7603e41ff801b0a6e25fc2d8845906d60da404585511aba351418e88dd0ac61cac10582bd004d022e1658962807b166c69b86bd0cd21afc33b85370d22187c3c790050b6e00f40e983e5025901761838147011500761ca85371c52142c0f982bf003a15bc02e401d872a14dc2df8d3708da387435f400b800e124c005801d102a208c6b583670ff90076249801d102e166c14287b8803b166c69b86b70cd635ec79088068017001c24984a901b6002c4f3853f1112266400e83ff02230c7c6a286cd0d96193434486690186278c2d88459022226ca061c55b1552242c714893e803b22246b586cb0c5e2744082831f1caa052449f400b8c9e030c1ff801d112e21b40b2800b15f5059643683950aa216c422c887703aa0d7476b400b85be14e42a887050e12103c4498909098e223442881b3155219fc72386b107fa0fec41986810c96002c3b8401d82b600740aa415b9ad61b246ac8f21090a0e544c3401d934a045c48a8e29129206cc1698dcb1c8e0c8c467801d01122a8a08bc9a5063626f41ee8cc08187045c0618154822f1e346b583671325030e06189db1e6a19d4306866f0cd2045c48a8e291552252208bc9db020a0c6c0ba809d1379036e003849302ca045c0ad888b038a124c445859b1a6e1afc32588670952036c0a48d4f0366070e723882e82b7001c0b281170926166c69b86b71a1a070c142815a8387166c69b86bd0cd21afc3448493050a31cc7148293121a156c4f241178926045c445859b1a6e1af433481c3038b04fc42d41c3829206ee42785a9110d045e2cd82850b3634dc35b8d0d0952124c08b815b89aa25da08bc59b1a6e1af4334862f022e24347148c72822f274c082831b1caa250400d811702b62fc20dbc59b1a6e1adc6778d030325036e2548493029206cc0db820d1b960c9406d815300f6096413d81b90c3e21d206dc0df01ca036a0dbc59b0ac220f20d9c5830b1600e46dd41659af6166c69b86b70cd63c843638988825b04b424f400b872a02247698d3b03f607dc00583ae8187225c2a880c282b7266c1ee89b482af26242cd8e1e8293006c183819c822b35740e587f4819735247fb40c7902a1ff4458880e80ff1acc0de80cb00fd030e4448883116221b2003c0070186208c3ff880d00431dd440e40078186001c24d80210296031c79b83f905822822063c14b01da282476186bd0cae03d4220803b827e1fa2010c03b000e3d0c061855116ee126c25480c7080e117422d85b106ba008418f8d430d9a1b2434485e51d861a4c40f40218f7a1eec761859b1ace008435e40c781da055c3de87b70f6a196c76140c3800e3d0c24d84a9018e030c0a58001035a116c1fc88ef06ba003435f8689022a25fc28189ca822b153c26c40c3818e00ec00384a91e86126c06184071e6e11742d8811501372d0444a809b1c5206ec42340c3818e001c2548f430292225c0ec80df1d2e3cdc0ad806101850526063803b000e12a47a180ed02920366437888510fe196c6f240c7800e12a47a1849b01b2052c000801107f2116c1ae80c7122614e409f897f0d261a1c34c8ff712c1031e00686bd0d6e33bc6a2859b018d036601d800709523d0c24d80d9080e3cdc22e845b0b620d740b2811581be045474b416582ca224c09f8909111905962cd8d370d7e1af435b868919de1a4c6a2886b018e15843cb40d98076001c2548f43029203620adcbf318a5055e7a1814981be3a5c79b811580c2030c51240d981da036443e88830882038e32a8cef1a0621da06cc0ed00e23cda061c07b1d5101c60618e290b3634dc35b807119de1dfa061c00d068a01c635b8cef0d7a195c2208d0310e1001e0388007018606cc59c40c3800e01c40d980b480e3001c03888230ad21f8a038c49b000e01c40a580b5941e2822038c1cd141e1ef43f082d3063e3ea2010d0510f75001e24d84a9000e00840a58001035a23bc03888ab0a6e0a0c1fc82f11cba1afc12789e902ad01c629b8283010a093c1c983dd075a192c35f800c8043001c01d84a9004206cc4778b410506030c55b807101ca054403d88ab05e20c2c72e83110d820224304816502de2972038c8ab05e20c2c72e83110d820224304816502da29da010c49b017a01c406c8ab701c623bc141831b1d861afc32681151156095c1918325061a02d410b8020822b16c477c824f02230d7402f40e391560c245d48439022a23ea06cc0d90a0901c605e81ef1ada01c406cc6c30612030a05ec85310fe225c0e3830301de09f429b82a080e32adc038816d18b5026e44b861f1129) (ReplayFast.packedGroup 6 0x8e82e8940801b001c24a8499001a283c01189c313a2119c48189de804715443c69067137d003600880230b3600344e289d308ce34dc35e86690e8e2782014c0dd10a500362cd8d370d6e19ac006402383b2279c4ed86d7112d00367208f351381001e00680070686008c0148b3914123b0c35f86b70c9633bc05d85bd0e0500a600380231eae126c0068029005a127477c845b0b62052c7a18103141e202c3de881f0b3e0c7c6b286cb0c5e19a472a87e1022a0b442db402d8046126c0a58029001a008c0038343095200b4407880b0f7a119c20b8c530caa33bc31e8d4502da407a016ca0f0053001c0118f57093600341a1880d10461ffc0148811093a116c7a18de502961af40a686691552375408a87e28053167c411902f082d008e0038493001a0d0c0118029102a2ddc3fe83951ad61b343258b49075500a61a18a0f0047208c3ff859b1a6e0884403400d800e12a4045849b001a008c00880011eae116c0a580291e8634941fc802d025201c4484804880e3000406286c302fa047c1918325056e18dc12c4029829623ba011c00d0052225c57d808b0952001c7ab8029001a0d0c24d889710fa008c441845b1e86267432f8d7911260b7c0a68cf312123754030888d1d2a0292011c0e3082d003604580070046283c1a18283001a1afc32585bd049d008e045849b0296022c24d848b0952001c045849b0052008c50780bd013603741438d7901e1008e7ab80ed1e86008c22d80d901da01c2045c4a90052001c24980a9018e022c24980110a7e038420f842b018204fc1a180cb0c8e16f44b040cb99de340c4b040c181c200041a189830a72030446780cb1a1a1a0c02480c5026e07c477040cb8686191c07c40c1984618940fc8e170c8d022e1a180c1019604fc04540cb8686166c710859b0a6e34dc6ae86bf0d0237844ae408b81162542060c0cb1336166c69b86bf0c960302065c59b01fe0bf40658d511a6d03fe72e86bf0c960f5c065c9550b7a258a063c195018e0bf40db885e818f0d0c72e86bf0c9606dc06340a9800e124c01480a9019637f400040cb9bfa032c0e780ff0606214c3f78d60819737f40e780cb01ff211444b84cf10a1032e1a18e5d0d7e1adc3258cef1ad6031e437888b03ba3df2054c007092600a41a180c7000202a4065813d1065032e000811c8153000405480cb111221b441988510872189471b86488197000429b8e5d0d7a19a40dd8e5d0d7e192c0008481105a189443040c7800e10ac25480c6815321bc44b888b1cba20d42a180a8818f0c1c36188aa815302246a88e56805b0e2c67c402381fe040401180c6805302a40038029005a05a406581188153001c01484a9005a3d5c24d816909160534054811108b6057c6ea810f022a018474a81e3129223ec1698b8a8223126c2458343022203c42a883430baa1b34365864b0cae045c2de899304a2263208bc92d134e11f44d640a98936053c0b48f431e6e3a5c714806101523e2c5124111934a27344ed84170cb2192c07cc5bd137900b6249812d0952124c20f8343005a03e40ad8111133103e64d28539022e24540e789a513ce233c1ca84850112393a016c169085635b407c8323060e0c24361802d063e048a016c94905a600b207cc1691dca07bc08a8dfd20c2108a014c007005203e4099811982d23dc41a9806500d20e3474a8dc719e60462099c493025b05a40aa40f982d210ac065cf711d2e031e03483528053001c01484930952032c102848b09263d5c0b480f908b6031c6794115860e1c5207cc34301e23b0c35e865701f2249c4ca847d131d03e676186bd0c52195c35f864b0b7a03e44e0905d127103e620b89a881e306f47ab8307050e38a438985b305723e2c0788cf709dd032e74b80c780d20d6a014c49b085612a401480c7040a266a063ce1b0d6e33bc7268e1b0d7e192c1a180c18b7a26d2014c0291af6055a014c343072a150c24286710bce192c3608e57119a33d200ec16f17b1006e3eb87c305ee1f02005c2110181001e00e800b000e124c00d88230aa2031c2508a0900521f840d98e47014f1f3c75c881a805337f41498e290f9e207c2bb87d28037007400580070926000400880dd003612841ff8dbb01f200a4070853f002212840008115019604a42d8845906d21cac757873d041e029c13d40cb898e153c0658351027e14e44de88cf1fee0c2c7dc826f0d322e343439002819714e44c189610196340a08ac049022a04a42d8845906ba04b409f89bd033227b2096c98312c21d642eb4129908627ba08ad04b1212260a014c1bd07fe00043898dfd052638a4285830700ba10e436181f30a620d0427a8457057e2acc6de832f05a20454557802905c604a208ac9a51342242447640298ee20e54358834d0ade16da00ec029000e124c00e803d941e205a00ec0290a6e002c003803d0942166c69b86bf0d6e19dc677801d0366045405d87031aba021a08ac59b1a6e1af433485371c8e04b41cb8d5d022a1ffa096c7d90b52200a08ac59b1a6e1af431486bf0cee192c29b88070fc61f441ee850705a609f42dd8cff075900762cd8d370d7e19dc29b801d0e0635743ff80878e46207200ec01d010d02ee0eb87fe807b00a42cd80bb0a6e045401e40bb8ffe1e943fc403d9a622042014c029000e002c0008537092600442cd8d370d7e)))) (q (q (ReplayFast.packedGroup 6 0x30320b2c4b302c9067e184851280e70c64190815a800b01cc002419b8bda32920ccc85d149e36e20cbc26f033e1bda0c4c4730095061600a8dca80733d0c78e842d054e00e478a417794322d6a0bacc2f1d162ad206dc0851821021e2a885531379016e334864301ba29f42ca85c2801b016c00680db02ea0e9c0438d5f027e1fb40bb87cd0612061471481cf04de3d6c0884185918a2a9a0bbc0db001a016c0ba80871abe0e4c2a9813f0fda166c29c8d3720121afc35e88c50c9619dc3148e29075a15ac3ee821f043a0a7a043c00d010e05d64118d030d9a19dc391881a81b7036c411805b141205d40a5814882eb0c7c75a881a810f166c69b86bf0cee021a06dc59b01b600320b9cd4b0e4500364028267100e003402dc3dd100e108402d40f581ea20420b6c1a705f1002e0a1800a82cf14d437841658972001a0b1cf1d089a3a7a05ec2d10179057e0008dfd0dc9056e4718a0f11c9055e78e863480a70244029403d807a1d8a01dc98f02ae239c01d8e29083100ee01d8863123e0b4c18f87191315055e20c8157060e0a1c2eb86cb131614d42e14157899e247a01dc0010fed008601d81571046008429b8eeb102e1c84403402182ae00ec41180210ffd055e0ad81571dd600ec232815f0d561aa42f28cef1bca340c3fa415f8b3e16d20abc1570076167c23285b5102a3c0c355415782ae056e01d859f08ca20146ee8d0282af172c01d40ab8b963eb201dc473101a11cc01d84650446202201dc47308ca00ec4628e29100202ac3ed414982921ef201bce2904de00dc745811082a312a425b84bb096a03620a4ca0f0f7d004e0a78013002903a606e859c802b00540744145802a102a06cc01501b1030e00a80c2818f00540634007802a001a005c0150015017600a805c827b00540a240a3802a028a099c01518ad04b600a8b42825300541d04123802a0d1a08fc0150599040600a874281db00543184097802a1cea036c0150e71015e00a86b880ab005439b4053802a1cca028c0150e55011e00a8728808b00543564043802a0e7a020c0150809009e00a8026802f01b400ac041008e011400b8015012e03b4029805100aa015c00886fd0e161c3468187110f5a1b2438085e5092634dc2d286fe802f03b42ac809700a6014402a80570e1a283c3854015808e005c00a80430202047c22d849d02a5047e04b81010dfa011402380411b6612743c14101831e12847db40458202025c0918045023e1bea091c1011b650116028805707da0114020849500b2098c04b805300aa014402b81010e1a1c2c29b83db16f1047e04b805300aa014402b81010e1a1c2c29b83db008a010412c826316f104060768559031e3eda04bc1690202010402180971b66122457241018962025e08f805700a20fb409681010eba00540768097025205a402280170082010c091813315ce2f3453b8151049a0224396871b103206fa099c129008e01040b886d0820304a402380410086336c080843f166e05c4091412d80ae014408f83ed008e010c094845b00821d7c3b7810107ba2cec0b88db6823f05a400a801702a6011c021812908b6010424a812d030a047c3b7871107b63ffa08fc4950252047a096c04300821f9a094c4b50086010425f87e68247011c0218cbd17d210fc661411f808e010c5fa8cdd087e339a076c6ef023e1b540208043024603b4617841115f903b608f86d502461bcc2a8818502e61b9c25f80ec824712c437985510a6e3d9c17884d70dd5047e3798551023e1b8c0a58d770dd1047e379855100821e24501826b0dc21b6436e830b006d03a60748b6b02a104762a9839307ba0f6208cc57b0fe1008e1538022822f0004778411184722a1c632410f81ca05dc704410397a21f42080c46f15cd03fe2aa8c450ab503e62b182ba81e320c406a401b85c2006a061c4ab018503b60218dbe81c7264c4ca80e310ca393436485e51bfe2642071c0110ff1036600384c281971d3c20e40c99a3e267a063c20916e9006e00d82f2818b166c78340c3894e001a060c1e11f7d02f60768114817723143ea830f0fe502a63d0830f0636217a003c4b7000d02960de819a814706f4264409b837a0aa204ac1bd1f05022e0de80c880e306f4389403d837a30aa01cc1bd08a1008e0de8596801b14dc2214007800e12540068023102a125401e402d80762032011c00d000e12640118823101640ac4024023801a001c24c80230b96008c2d28d370d6e19ac37c4023901a14dc6ae8800801b001c24a8499005a022c006888900e214fa006c007092a00b4045853f0046001c24a808b005a003425481bd0b9226cc68186cb0cd21b343448621063e030c4f185b1012a242c714820d0ac600e475180a2812b26cc11288c70a920c241038e5113bd022e011802d000e12647678f211c82269a038c001060e37f423486e4805b283c011c023000e12644778499005a01c4000402d895212644e6859f092a279c016894905a609f428786ab0b6d00b644b859f13ce0fcc3278e29060e0a1c48a82110636106c4de80b1072e33c404e89ff1626179c0cb82c90af1008e00384990b36003424a8d370d7e1af43448629005a271401189c5012a38a4183890d0ab60d1c4f2402d805a001a038c287060e084472386e4805b12642cd8d370d6e19ac720859b1a6e1adc3358f211351) (q (ReplayFast.packedGroup 6 0x3d60188010816b02d407a405b9046037405a80f505ce166c02d87d11b7207e46e486bf0d7a1adc34486691a1a0b947da82a3104235e44038817162a207205ac0b503ba016c029c0b510460b9c0dd8e391ed1009e2a48d7100a6009a0eec1e303ba079c00687fd010e3dcc40241e783ba078c05f81e705cd02fe207800d017d078e42e81dd05ce078c3e481e78aa2280a0f1c10305ce07742d284f683bb0b9c3e88db91046166c6e486b71a1a1e8a0ecc7fd099a20520ebc2630081016e02d881c835721746ec85a1209d034e06988af07d2005a0b5cbfd178605ac58140db98fa036c7c48aa4833b090c3f341938b52223a0aecfc11729016e6fe81510616208c29e85a31672016c83b4127863a056a062c5390189045624984990022063c04140ef82e20b1458f40b994ee05c452e40a582aa067406f8114814305a40eb4099851e009a01ec03d14d5022e411881d045e1f42044c38f0131020e24d8473000d00565a5807b002a037c01381890486362405884c31d5e16cc045404783560a5a017c47b08f2011a004c49d094200240178083005e1284004839702ba121478488968107064c445402f89421274004887302ba21da004c02f094212740528245095e12c425680c30876078c0ec8453169a03947188ac307ea054c8318b950172002403781dd02de02845b28a830bf617fc09386630c8a11c41f380ef011224bc494808310910766250849d0962030c0ec8ae483c7127425081551c5202920ecce8b20c6037c0eacb9514d629d419182c5026900be24e84a1018612c425781d502aa02947148ae51d163e34831846301be00ba0eac453169a03947188abf1586418c1e981d4814b127425080c3096202c40ee81d9095e05540f184531c622d340528abf15860f4c47988f711f217a446a41e38942030c25881e181622b920eecae503ab38c40ea41d98942030c05884b103ae030c25080b1096212745728b4d0691075e7188ae483ab2d3452d41939112340c36485e51bfe221a0aec4a11af621e41cb84850bce1b04094cdff1121038600687f4817f07543e2401d803a2ebc5778171182d00ee006803a8053283c4458029017b21bc2cd85371a6a1afc33b88790e462242014c59b0a6e34d435e86690d7e1a04014887f168202f40a440298802125c44885a9005229f205ec59b0a6e34d435e86690c52195c35f868920ba214c06e82871c52211c2ad88951af2221422080bd1f89025e196806c810735ec18f8d450d92356436389250a9204fc48c8309040e39444a1404b82a20402018ceeb01063d6c094849d080e054425f84c120ae116c0258f5709ea3ce40188acd19ca0ea466a4031806200ea041c129093a3bac0a88faf0312075c2328b21097a0084041815119c6025c34889a4812f0f74127814b02ba21e2041c151025212747d781d700421aec7758189097a2c842328083017e038404b815d03b2064a0aec7e71d16267a04bc00101ba025c6bc84f502ba3b9c09f8b7112b9057627a8b71117903860a5815101c205741ee869110ed05765618c4b173a1b0c0ae8309195107661ee8ce281c30c7c3f38e8b172902fe775849d025205440c4803b0b3e3ebc0eb8b2108ca02fc16981d90d2203820ecc2d1029604544928285109502fe2a8803b0b3e04fc2dc80bf0d560c7c2f28d3710da052c4a941d7893a101c82b845b1a260362094c12902a2075a094ceeb0296023c0a886bb021e12747d7810d1dd6101c00081291f2a036445781d91e86267a0ecc0dd1825075e24e8eeb021e3a743b08cf2839f1acc57241b3839e06ca00ec45f02d6007208dc02b02363caa011c0dd0045075604987c8838b00343fd408f811e07120e9c2991e3a2e5a00bc2db05b2005a0e7cc671626091c58d41cd83d61dca0e5c4731641071e07681c5801a1ffa0dec0b703b606f20dfc001037506f61258f2a8183018c06041ab938e317c14e8c9480db048406782071e9e06f40d581211eb601d4103818f00da355c00a82ee80db01b468a41bd8242033c1038f4f1bfa111c70241af8ff61ffc7b987f48243081c090858b05dd04866fe81af1a3e019c090406d829e01b42458fae835f08e454381af0e2a0ac419a84f502a233b20d7c207047201e417740e980a20cba063c07b0029024e3e880870f9e303c048cd5d0f8d021e04380910fa21f1c2ae849907460e7420080930f86053c29a8d6b09a2240c366834308ca19dc12f856700c20f6c7b24093810e02443e88f9d02920e8c16f83190f9e168c0cc8fa4810f02447ce8499010e0bc40d78093002605246e58bfb1de214ec15f8265018e20742e18ff8818f14ec2ea86cd0c420894074880281270bc4631877d0a7603a2043c0910126031c0de82ed010e34ec28581ba810f19ec3218cef0d7a36b441180870ba906f67ce8013018e05246e58ef1057e09940de83211d7906f651b8822818f20742a8853b018d03a60748d6a835f06ec0d383010aa204f66b5881b04361b32049c53b10ba04f42a88093018d04f6411881d0fe6168c1408b24818f3d9c40d40938a822dca048c8170f9a20542cd85510a7617546f886cd0436204a020c0dd0d1e152406e8d710082082406380f7027901062a48d71047608fc0d780910126010408f41bb8fc21f8c4af87de836f00343fe41b398ee320c1248b28836306c456c41a786be) (ReplayFast.packedGroup 6 0x12c061812b002601ec03a84b1095e0f3457280c3142a09a40704013851e054c05680311ada2fec7788029037601ac0098f37096200ac0bb8299053a007403c816a80d700340708ae301c5012e723828f0b2a00fc108803500d6012c0a9406b806a00dc5fd803f194a391c14780291bfa06ec03d809700d630bc0e98c9a806b00fc6fe820700fa00147238035028e0cbc039812100f21a92039c03f000a01f4197814b094201cc2a4819e80e700340d780e280d700a46ea805f809230ba029c1690fde0c6c46d403f861600fa024c3ef15f900fe1848002807b012402f402b881a006e5708098800700f4193803d096200f4196803f003600ac00181791eba0442015c03d00d62c340aa813101ca101c0254003807e014c001803f0036085c01e832d1cfa014c195806b0052061c015819b19362e5c5948be91906076c05b809d198a046c1df83df198100ae0c3803f0036085c029803d06560cb473e806b005201345ea8bdf15ce2d440b0812503b6092c05b802b01723cac5fa83bf07be2fc2026c0ef005100fe01e806b00521d9c01f8047994a2f8c0b88b22807f043c01ec06b00a600fc026808500360554039832f1a3a00f40a8849100ee1474292818b008d01ce0358053007e01340428dfb003600a413786b301750136029804d00d60554244803f005202845b7807704de01cc05440a180d60554244802901be2604050404d80d60554244803f00a600a41978d1d009a068c74581728177000c34a83b881332bc45d840858052010c4c08e8b01be22aa01ec1550e4a16042c4848b007900fe04c808500a600fc2578165133d00fe035805302aa3dc41868085013200fc25680a382a2267a01fc2170052001c06c804d026a2e541fa8ac3064a123c004837106fe29bc1e68add06da2afc01f80a31e962b9443d8f8c814701a403083551b8e298c0de8a5a813301ac0148f1d1a3e037c4c08e93010d02160358e8b034602140148323003a05cc014817515fa05bc1628ae681270024252406b800202d42508001016a01ac0c781bf05e221743818553004203641ed8ae880d702640498001037e00bc0c7832f00d602d4018802110ba389435e8629016a063c42e85a7005e0b9c13f832f05a21c740d2800f021a21741738ff3023a08e4081400f93e200cc075800e8133000425080b4812700040d581be811b00c405a40498092099409f88ac80bf233c13289148053024c04c805f013200a4018808d03c5026604c8093017a00a424c81490132024c004889102521afc34080a306863782051c4731bd2046421880dd02ad026650780928053024c04c80290126078c81581dc8133024c0f3809310fe222c76186b70cd633c40f14093832a225c0498d6b10a21b2c334819281270b7c44b8287111a0c1c18e8e4902ce223a044c1171de20c1c108815f1de2024c0c783070422142c04085590016037414385270286106c3a48dfd08e6045406c868f1f220224555409380223bc2045c28d0131021e50e8106810707ac060405d8296017203ec30902d9004e0a5801280e30c2c0cb4047800203ca022ce8b15c900de18480368087309c591816f194900ee41d8c63031a049a017c03b000a00bc02182e7012607e4043885d03321c0c2b8813f1039010e047802f829600bc196803b000a002c0a180430106100c10883290042128406c8045066e349422c845b184a0acc0b14045880614240384043803e3c44108849900860d3c1e7851f00420114177402f800a002c00f8f11007600bc0238499069e109a023c02f0076002c201801f0296011c778827304e2372c2c18b7b02a211ec1ab4047829600bc023846500fa03143ff407d848a052c2af81c5005e12b40a5804708ca0cb406280e30baa2a145594047901e0764411402f8076050c10880050652054401789f7184a011a038c119086201c407d4047808e3b2c0514047837603ec023402f800a052c0a8803b0016100c00f81430422372c7808583037604cc21781c5036e0d0c2f4808a800b00ec017815104de3bc413b8275000a02d417380bb10ba0ffc29b869d0376047c0474005807600bc0a8826f065208447238dfd03be35cc78e800480770ca40a8803b016a050c03e80ed016a084408981df000901f601d80b500fa1c540dd821104de3e6402340ed807602d403e8067016a1c540dd8211036a011a03ec1431e6e03f47808dfd13ed00ee19684a1006200ec7a1818307323cdc06f807d1a56056201dc021094200c419680d90282079407681c7038a0384815803a83cb07945218047037506360d882fb0319070e16f819883533cdc5b7417b863e0c6c44e40ad8ca202b20b9c1690bba2b920b6c32d02f601b20b0cb5102c22f8a08ec2fb164d023608e816d01ba02320b6c151035102362c1859902e607a40b6808d10d105b62a983dd1abe221c574816d0386112a0b9c86f112205cc6c9411d823a21b20d4c4731c2205240048e310311047644b8d0303521b3205ec88503c622442d185370c7600a202fc0bd00be078c68186c91ab2342c08e81e710cd07a64258d5f109d04763018d0280bf14dc0f1888501c6017c6ff888080bf0f741c986bf0d6e192c326867719de3dec1d6811d00be141c2ed8d8b04961c5c31f833283cf11fc01441e383c621dc69b86b719de35ac43c41e38b3621da0eec73110e1))) (q (ReplayFast.packedGroup 6 0x2c74e4021804e054a005c00b003f0c1c026400b80320224010801d0422002c0a18003000200446fe8145000e1b9400080dd002211cc08a833f10b1001e00f800300020a2406e818f06963e5408580d9000e3f0453580fd026603c402c402180560084001800102460042010c0290042007400c832b0162375c02f402b86460086010801b803a0c1c00c8003000200a4006832702a2006c02f8b4d1e3a267a00dc00300023d2400d4021803a003400c8013004206440c780af000600a4002c0a5000a0bbc74880e5008e05ec17f8052800b00a4009800d051e043c002804300ad0086009801d00320cbc01a8021050e0134017802a8043004c00c883113ee0544108801d05de01042d88f5300560044010402b805600a2020c52709d613b402a81ed09860e14559805f005100d600c832f0422077a017cdd7185233ca00ec151096200640018559001200a46b681e0803700bc001401980b600a471485c9003a0cb413783251b96160c01a80410032000c0a78489009606a40458b6f02761a3c2a5807f00360c7c0d34019808238a400e832504de00d4139832d0032016c0148f8d0036010e0278002808300d400e832d00b600a46c4805e804f01d403d8026806b0074192805b1c6209bc196815116de000a017c99f005b01f468f401d82a2010401f801d001a010c02d8035010a010401f801d001a010c02d8035000600bc718899e803b010c020800305e2006402d80291c52083400480c30646166c2e786bf0d6e1a246778049029e35b4016825904f600740dc89e90baa136c1698946805b371c03280611a3e072401640498006016c0494043864e010602d80291b960a3c01b800d02a2054c03a807b004e043c1ea40378422016c714820d09620cbc03984631b8d00660418019008238a402d8003006e002401a81510086019c06440438082020c001800900b600646ab8e29005201e401b804905fe010c19280351dca083438f808580f6054c06f808c81070064020805b010601ec0428a2104aa054c06f84a5011b028c00140858106006403d805b1195020e02d8029003201046b684a500bd01ce039832e8087016c0148dcb018e010a00cc05b003200a203ec0611b8d010602d80290032010203cc31f1291016e714804d8002000a024c31f119d0106014810f1c52000c01b832b064e372c1478e7d1eda054c03d8093017201340b040359c52000c0008255169a00be71480010052024c024402d80063a2c56e402782d2000c02f8e311155006600c8005863e001200cc00d1c5205a400180c3029e00647458f591b8e018468f8108803312c4061849d02d200d2002c31b1229000e00c80210006001405a8e2917f60c1c0738029102204140a88be68043001400c80b5000638a47788dfd0fa209942aa8307005e01e429b818f065e166c1688ec08033001405a80031c523bc427d8078800b01e429b80030032054401884a1004e154402d82e7031e008406c83db000a226404785cb1ece2de401682f103ae070a002c0210032009c001805b05ce15440a880790a6e07046a181030d9200fc00285e5011e0104759802c80b7006400182870942063c01080d91c520c1c0a28ef1005e0844695800b0b120cbc20d8531177a005c06681b2804f006425080790a6e000c02d818f00420364714830707b63bc409180ff10410066001801905ce004c71483071de2009c3e8857702462082013cef1006200a403c8e4b0d9a19dc0138d7b0f99009e10c8ef080330084001803102a200a403c82df00b6154418c81c100fa3bc406e80190206023c1ff84330d1e03dc01f826f004d01f600182df00b60c646a286cd0c4201e42a881c1004200c40a8853706c207f4178801902061c0c0478e2b008101e642e800310460c1c1438d6b02ce206a001c003002606ec03e80790fa2148440e40798aa201e403e8c0f1ecd01f605381ba80f3020c04281a700fa01e2042c0130005020e00181bb00f200c400983010a6e1f3404881a680fb06ec180800300261f2c05f87c90f4a1f340a58251005101e60018013034e154409e87ce80e7020c38f40578052011c0068e608097347c5b7401581ae1b0c6fe80d0801b00340a7814d02a200547d7808a801b00c40068003016a06b458684bf00963ce4006815106560c9c15a859505160402025c00301ba124c0654015801a0544193805705dd0036018807300d6003400a80b100f605447d78184802b3a2c05a898101be0544535400d80e601ac74582431b8e019402580150019012e6cf8d15092a0cec1e4401580d60544039824301b23a2c02585c7133e0054590400d85e200340db8b7701c21ffc2a98f6680e701ac01481510fce012e0258d6c80d703d40a5808c809703d40a580b480571acc02f401990ba02ac0164013802637f40158009018600640008029006e09dc19680af006b35b4572402b803237f40098001005200dc19680b102a2243a00cc03f1bfa004c000801900da048403a802b000e2d2c0458e4680573c3c0a8850c803337f400980c3007e081c258802b14d600d423180191c8d00d601f832e805712bc25880c3007e37f40008f371a3e037c030812b005610b474983c71d2a2aaa015cdfd1a3e018403380df007e3cdc25680c3005640e403a81331d2900ae01f8210802700d401b8bfb005200fc6fe8e47051e) (q (ReplayFast.packedGroup 5 0x24006810f01b2054478e80dd1e8637a4718803101be001c34783bb00ba0252003c00103960024006810f01b2054478e80dd1e8637a41c483ff1c6200c406f8013026e3ccc0bf80250066007c02d8dfd000e0222009c3ff0b620a9406a8023065d003e00081cb0012003408780d902a23c7406e8f431bd200c4293800f0a1600cc799400f800200347a181cb0012043c06c83eb0a9a149c291851707b6054478e80dd1bd20e241a18e3102fa04bc2858017001e3494729856500a203a4038825905e206e458e8a0d0746159c34c86970d0e33f46e187a312fd003e000800d1e3a149c2858151039603747a18de90012043c06c83bd07d60ffc08f854d0a460f6c22b803901f2026c7468e0704c62c7401d80db0ad628e40d8400d801e00140048001039603640a8800c801f001400480010396036422d83830062037c0a8818901fa282c02d800e801b0674014400180020016258818f0052002c00a40018002004c006800502a9004e00e80011f1a00246b6801a800b00740a88013000a3dac5ca4001804205442ac8011004e05f4000806b003a00cc0ea807b04aa00fc09680d3002e11d406c402780d61564015802100ea009a015c15114d6007c035815103a200cc52d8a6b0ab200040b48325172a00fc1918a6f0166092c5f0813500de02040ed809f0bfa189c136802b04b209ec0d08adc805700f40ad859b0502047200ec19102a20424032806300c228ec0678075003a15640358021004f00cc0e88be08043054400f800500ed00760308cf300ca018c51d80cf003700a40a88ae4803305cc02f4015801a0552005c00b003205440b48003001235b400a832d039d00560b48019000600246b6800b02a2006c00a80af09622b9200ac211000612bc0028191065e01dc2568d1d01be04e406e850b042602c40998014803705a400c8003001235b40a88005060e00740308191003500760b48019000600246b6800b02a202bc57284b10031002e00c84b102d205447148019000600246b680050016018400dcd1f008a2e52005c0190036000c0b481511c520c940048d6d007e08340028f6b172a347c0338f8d010e09ec005401b80320544002803704c60cb4137827300063dac41d80da803305440b480190036017c7188e9d01b2004c002815d0005006e0b480b1003205440b48e291d1600140168b9500050066001800d02d20014193832b00263db40cd80a51cf9002e00184f909fa3dac0348d1f1729001600c801b001600740bc8003065a00a40068327065601b4002401b801600a400e800d0032009c06c8d3900be039400d8020804f009c0058029003a017c00c80b0804f) (ReplayFast.packedGroup 2 0x600140038011005235b4000800b002a060400c4007801e00040e58009001a043c06c8f4302a23c7406e8de91c6205f401880070b9200cc799858f0a5e172400480d907b6054406e8de906860ffc1f5811f00260c9401f825d057e28a450683a304ca2382009c1cd1d19001e00780010396))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22787 : (runProg 6 (evenMask 217) (s22787,get4 s22787 0) p22787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h27 h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have good : Claims4 f s22787 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4849 u78 78) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1043 53),(R Z6094 u52 52),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2115 121),(R Z7409 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3413⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z5023 u114 114),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6788,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7656 u46 46) u95 95),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3780⟩,⟨⟨(R Z492 u78 78),Z5277,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1518,Z6946,Z1518,Z1518⟩,(R u53 Z2721 53),Z4092⟩,⟨⟨(R u77 Z746 77),(R Z5580 u127 127),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u68 Z1848 68),Z7118,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2933 121),(R Z4583 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4897 u78 78) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1097,(R Z6338 u47 47),Z1097,Z1097⟩,⟨Z2173,(R Z7442 u52 52),Z2173,Z2173⟩,Z3540⟩,⟨⟨Z304,(R Z5077 u103 103),Z304,Z304⟩,⟨Z1311,(R Z6835 u46 46),Z1311,Z1311⟩,⟨(R u112 Z2434 112),(R (R Z7730 u47 47) u52 52),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3835⟩,⟨⟨(R u4 Z555 4),Z5355,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1573,(R Z6992 u95 95),Z1573,Z1573⟩,(R u117 Z2742 117),(R Z4166 u114 114)⟩,⟨⟨(R u65 Z851 65),(R Z5700 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),(R Z7163 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u60 (R u57 Z2950 57) 60),(R (R Z4688 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4928,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1127,(R Z6673 u46 46),Z1127,Z1127⟩,⟨(R (R Z2210 u47 47) u59 59),Z7468,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,Z3639⟩,⟨⟨(R u4 Z351 4),(R Z5163 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1344 27),Z6869,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R (R Z7784 u47 47) u95 95),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3878⟩,⟨⟨Z595,(R Z5396 u127 127),Z595,Z595⟩,⟨Z1706,(R (R Z7031 u46 46) u47 47),Z1706,Z1706⟩,(R u53 Z2760 53),Z4284⟩,⟨⟨Z950,(R Z5760 u127 127),Z950,Z950⟩,⟨Z1967,Z7202,Z1967,Z1967⟩,(R u57 (R u53 Z3116 53) 57),(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4991 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1181 u95 95),Z6731,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2240,(R Z7520 u52 52),Z2240,Z2240⟩,Z3719⟩,⟨⟨(R u65 Z421 65),(R Z5229 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,Z6907,Z1469,Z1469⟩,⟨Z2646,(R Z7835 u52 52),Z2646,Z2646⟩,(R Z3988 u78 78)⟩,⟨⟨Z669,(R (R Z5540 u103 103) u126 126),Z669,Z669⟩,⟨Z1782,Z7076,Z1782,Z1782⟩,(R u53 Z2822 53),Z4482⟩,⟨⟨(R u68 Z1004 68),(R (R Z5827 u114 114) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u56 Z2040 56),(R Z7248 u95 95),(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z3323,(R (R Z4797 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4862 u78 78) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),Z6174,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2123 121),(R Z7421 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3456⟩,⟨⟨Z248,(R Z5034 u126 126),Z248,Z248⟩,⟨(R u121 Z1270 121),Z6795,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u77 Z2325 77),(R Z7665 u52 52),(R u77 Z2325 77),(R u77 Z2325 77)⟩,Z3789⟩,⟨⟨Z523,(R Z5286 u114 114),Z523,Z523⟩,⟨(R u96 Z1528 96),Z6959,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u53 Z2726 53),(R Z4115 u126 126)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5662 u103 103) u127 127),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u68 Z1857 68),(R Z7125 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2937 121),(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4907,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1102,(R Z6480 u46 46),Z1102,Z1102⟩,⟨Z2179,(R Z7451 u52 52),Z2179,Z2179⟩,Z3566⟩,⟨⟨Z328,(R Z5104 u103 103),Z328,Z328⟩,⟨Z1322,Z6843,Z1322,Z1322⟩,⟨(R u128 (R u112 Z2483 112) 128),(R Z7755 u46 46),(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,Z3858⟩,⟨⟨(R u4 Z563 4),(R Z5365 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z7006 u47 47) u95 95),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u117 Z2747 117),Z4198⟩,⟨⟨Z885,(R (R Z5716 u103 103) u127 127),Z885,Z885⟩,⟨Z1937,(R (R Z7170 u47 47) u52 52),Z1937,Z1937⟩,(R u57 Z2955 57),(R (R Z4729 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4938,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1135,(R (R Z6694 u46 46) u52 52),Z1135,Z1135⟩,⟨Z2221,Z7474,Z2221,Z2221⟩,Z3674⟩,⟨⟨(R u68 Z365 68),(R Z5171 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u27 Z1355 27),(R Z6874 u46 46),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7797,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3882⟩,⟨⟨(R u77 Z640 77),(R (R Z5417 u126 126) u127 127),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1729,Z7042,Z1729,Z1729⟩,(R u117 Z2789 117),Z4374⟩,⟨⟨(R Z967 u91 91),(R (R Z5778 u114 114) u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1972,Z7221,Z1972,Z1972⟩,(R u121 (R u117 Z3149 117) 121),(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4996 u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u56 Z1192 56),Z6743,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u60 Z2250 60),(R Z7576 u52 52),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3732⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5250,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1473 u13 13),(R Z6915 u52 52),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2658,(R (R Z7844 u46 46) u52 52),Z2658,Z2658⟩,(R Z4020 u78 78)⟩,⟨⟨Z705,(R Z5549 u126 126),Z705,Z705⟩,⟨Z1799,(R Z7080 u52 52),Z1799,Z1799⟩,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z4510 u127 127)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5855 u114 114) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u112 Z2067 112),(R (R Z7262 u47 47) u95 95),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3341,(R Z4816 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4875 u78 78) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),Z6294,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2138,(R Z7430 u46 46),Z2138,Z2138⟩,Z3470⟩,⟨⟨Z264,(R (R Z5046 u114 114) u127 127),Z264,Z264⟩,⟨(R Z1282 u91 91),Z6818,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2342,(R Z7676 u52 52),Z2342,Z2342⟩,Z3809⟩,⟨⟨Z541,(R (R Z5301 u114 114) u126 126),Z541,Z541⟩,⟨(R u27 Z1565 27),(R Z6967 u46 46),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u53 Z2732 53),(R Z4120 u127 127)⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z5674 u114 114),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1871,(R Z7135 u52 52),Z1871,Z1871⟩,(R u121 Z2942 121),(R Z4617 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4915 u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1115,(R Z6562 u52 52),Z1115,Z1115⟩,⟨Z2184,(R Z7456 u95 95),Z2184,Z2184⟩,Z3589⟩,⟨⟨(R Z333 u103 103),(R Z5136 u126 126),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1335,(R Z6850 u95 95),Z1335,Z1335⟩,⟨(R u128 (R u112 Z2490 112) 128),(R (R Z7764 u46 46) u52 52),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3862⟩,⟨⟨(R u68 Z577 68),(R Z5380 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1659,(R Z7014 u52 52),Z1659,Z1659⟩,(R u117 Z2751 117),(R Z4230 u114 114)⟩,⟨⟨Z911,(R Z5727 u103 103),Z911,Z911⟩,⟨Z1951,Z7192,Z1951,Z1951⟩,(R u121 Z3039 121),(R Z4737 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4950 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,Z6719,Z1153,Z1153⟩,⟨Z2230,(R Z7479 u46 46),Z2230,Z2230⟩,Z3691⟩,⟨⟨(R u68 Z372 68),Z5194,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,Z6886,Z1394,Z1394⟩,⟨(R Z2581 u52 52),(R Z7806 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3886⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z5524,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1749,(R Z7050 u47 47),Z1749,Z1749⟩,(R u56 (R u53 Z2808 53) 56),Z4388⟩,⟨⟨(R u4 Z973 4),(R Z5794 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1976,Z7232,Z1976,Z1976⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4767 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5002 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),Z6751,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2264 u48 48),(R Z7586 u52 52),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3738⟩,⟨⟨Z461,(R Z5259 u103 103),Z461,Z461⟩,⟨Z1500,Z6936,Z1500,Z1500⟩,Z2663,(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z722,(R Z5557 u126 126),Z722,Z722⟩,⟨Z1815,(R Z7093 u52 52),Z1815,Z1815⟩,(R u57 Z2918 57),(R (R Z4530 u103 103) u114 114)⟩,⟨⟨Z1018,Z5970,Z1018,Z1018⟩,⟨(R u57 Z2086 57),(R Z7280 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355,(R (R Z4824 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4889 u78 78) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z6322,Z1077,Z1077⟩,⟨(R Z2159 u46 46),Z7438,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3495⟩,⟨⟨(R Z279 u78 78),Z5059,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1300,(R Z6826 u47 47),Z1300,Z1300⟩,⟨(R u112 Z2385 112),(R (R Z7701 u46 46) u95 95),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3828⟩,⟨⟨Z546,(R Z5338 u126 126),Z546,Z546⟩,⟨Z1569,(R Z6978 u46 46),Z1569,Z1569⟩,(R u117 Z2738 117),(R Z4146 u103 103)⟩,⟨⟨(R u1 Z819 1),(R Z5685 u126 126),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u53 Z1887 53),(R (R Z7143 u52 52) u95 95),(R u53 Z1887 53),(R u53 Z1887 53)⟩,Z2946,(R Z4643 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4923,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1123,(R Z6642 u47 47),Z1123,Z1123⟩,⟨Z2188,Z7461,Z2188,Z2188⟩,Z3596⟩,⟨⟨(R u4 Z341 4),(R (R Z5146 u103 103) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1339,(R Z6861 u52 52),Z1339,Z1339⟩,⟨(R u112 Z2495 112),(R Z7776 u95 95),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3874⟩,⟨⟨(R u68 Z586 68),(R Z5389 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1692 65),(R Z7020 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 (R u53 Z2756 53) 56),(R Z4270 u103 103)⟩,⟨⟨Z917,(R (R (R Z5742 u103 103) u114 114) u127 127),Z917,Z917⟩,⟨Z1961,Z7197,Z1961,Z1961⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z4743 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4970,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1176 u95 95),Z6726,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2236,(R (R Z7484 u46 46) u52 52),Z2236,Z2236⟩,Z3712⟩,⟨⟨Z387,(R Z5206 u126 126),Z387,Z387⟩,⟨(R u96 Z1431 96),(R Z6892 u95 95),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2634 u52 52) u59 59),(R Z7823 u46 46),(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,(R Z3980 u78 78)⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z5533 u103 103),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R Z1763 u114 114),Z7071,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u53 Z2818 53),(R Z4418 u127 127)⟩,⟨⟨(R u4 Z984 4),(R Z5810 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2001 u47 47),(R Z7239 u95 95),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R Z4788 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5011 u103 103) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1231 u120 120),(R Z6762 u52 52),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u112 Z2279 112),Z7637,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3763⟩,⟨⟨Z482,(R (R Z5267 u103 103) u127 127),Z482,Z482⟩,⟨Z1508,Z6941,Z1508,Z1508⟩,(R (R Z2715 u114 114) u120 120),Z4055⟩,⟨⟨(R u77 Z733 77),(R Z5572 u114 114),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u4 Z1827 4),Z7112,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R u57 Z2929 57) u59 59),(R (R Z4552 u103 103) u127 127)⟩,⟨⟨(R u53 Z1032 53),Z6050,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2099 57),Z7399,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3382,(R Z4840 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1053 117),Z6110,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2117 121),(R Z7414 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3417⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z5027 u126 126),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z6789 u46 46),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R Z7657 u47 47) u95 95),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,Z3784⟩,⟨⟨Z493,(R Z5279 u114 114),Z493,Z493⟩,⟨Z1519,(R Z6950 u95 95),Z1519,Z1519⟩,(R u53 Z2722 53),Z4103⟩,⟨⟨(R Z756 u95 95),(R (R Z5586 u126 126) u127 127),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u68 Z1851 68),Z7122,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2934 121),(R Z4585 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,(R Z6342 u52 52),Z1098,Z1098⟩,⟨Z2174,(R Z7444 u95 95),Z2174,Z2174⟩,Z3547⟩,⟨⟨Z306,Z5080,Z306,Z306⟩,⟨Z1316,(R Z6836 u47 47),Z1316,Z1316⟩,⟨Z2440,(R (R Z7737 u46 46) u95 95),Z2440,Z2440⟩,Z3837⟩,⟨⟨(R u4 Z557 4),Z5358,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6998 u47 47),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u117 Z2743 117),(R Z4182 u126 126)⟩,⟨⟨Z859,(R Z5701 u127 127),Z859,Z859⟩,⟨(R u117 Z1917 117),(R Z7164 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2951 57),(R (R Z4690 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4932,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,(R Z6678 u47 47),Z1128,Z1128⟩,⟨(R (R Z2212 u47 47) u59 59),Z7469,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,Z3641⟩,⟨⟨(R u4 Z352 4),(R Z5164 u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u27 Z1346 27),(R Z6870 u46 46),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u112 Z2502 112),(R (R Z7788 u47 47) u95 95),(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3879⟩,⟨⟨(R u77 Z637 77),(R (R Z5406 u114 114) u126 126),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1712,(R (R Z7034 u47 47) u52 52),Z1712,Z1712⟩,(R u53 Z2761 53),(R Z4306 u126 126)⟩,⟨⟨Z956,(R Z5766 u126 126),Z956,Z956⟩,⟨Z1968,(R Z7206 u95 95),Z1968,Z1968⟩,(R u57 (R u53 Z3122 53) 57),(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4992,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,Z6734,Z1182,Z1182⟩,⟨Z2241,(R Z7527 u46 46),Z2241,Z2241⟩,Z3727⟩,⟨⟨(R u65 Z422 65),(R Z5233 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u13 13),(R Z6908 u95 95),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2647,(R (R Z7837 u46 46) u47 47),Z2647,Z2647⟩,(R Z3996 u78 78)⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z5541 u103 103) u127 127),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1789,Z7077,Z1789,Z1789⟩,(R u117 Z2845 117),(R Z4490 u114 114)⟩,⟨⟨(R u68 Z1006 68),(R Z5830 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u56 Z2042 56),(R Z7254 u47 47),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3327,(R (R Z4798 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4866 u78 78) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),Z6213,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2125 121),Z7423,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3465⟩,⟨⟨Z249,(R Z5035 u127 127),Z249,Z249⟩,⟨(R u121 Z1271 121),Z6798,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u77 Z2328 77),(R Z7669 u46 46),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3801⟩,⟨⟨Z526,(R Z5290 u126 126),Z526,Z526⟩,⟨(R u96 Z1537 96),Z6960,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u53 Z2728 53),(R Z4116 u126 126)⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z5666 u114 114),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u68 Z1859 68),(R Z7126 u52 52),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2938 121),(R Z4613 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4909,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1107,(R Z6486 u52 52),Z1107,Z1107⟩,⟨Z2180,(R Z7453 u95 95),Z2180,Z2180⟩,Z3569⟩,⟨⟨(R Z329 u103 103),(R Z5109 u114 114),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1325,(R Z6844 u46 46),Z1325,Z1325⟩,⟨(R u112 Z2484 112),(R Z7756 u47 47),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3859⟩,⟨⟨(R u4 Z564 4),(R Z5368 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z7007 u52 52) u95 95),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u117 Z2748 117),Z4206⟩,⟨⟨Z891,(R (R Z5719 u103 103) u114 114),Z891,Z891⟩,⟨(R Z1945 u46 46),Z7189,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2956 57),(R (R Z4730 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4940,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1137,(R (R Z6702 u47 47) u52 52),Z1137,Z1137⟩,⟨Z2224,(R Z7475 u46 46),Z2224,Z2224⟩,Z3675⟩,⟨⟨(R u68 Z366 68),(R (R Z5181 u114 114) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u27 Z1358 27),(R (R Z6878 u46 46) u47 47),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7800 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3883⟩,⟨⟨(R u77 Z641 77),(R Z5521 u103 103),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1734,(R Z7044 u95 95),Z1734,Z1734⟩,(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z4378 u103 103)⟩,⟨⟨(R Z968 u91 91),(R Z5782 u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1973,(R Z7223 u46 46),Z1973,Z1973⟩,(R (R Z3179 u46 46) u64 64),(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4997,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u56 Z1195 56),(R Z6744 u46 46),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u60 Z2252 60),Z7578,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3733⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5252 u114 114),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u77 Z1479 77),Z6933,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2660,(R (R Z7846 u47 47) u52 52),Z2660,Z2660⟩,(R (R Z4028 u78 78) u114 114)⟩,⟨⟨Z710,(R Z5550 u127 127),Z710,Z710⟩,⟨Z1805,Z7084,Z1805,Z1805⟩,(R (R u56 Z2883 56) u64 64),(R Z4511 u127 127)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5856 u114 114) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u112 Z2071 112),(R (R Z7263 u52 52) u95 95),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3351,(R Z4817 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4877 u78 78) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),Z6298,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2140,(R Z7431 u47 47),Z2140,Z2140⟩,Z3471⟩,⟨⟨Z270,(R Z5049 u126 126),Z270,Z270⟩,⟨Z1288,(R Z6820 u95 95),Z1288,Z1288⟩,⟨(R u112 Z2375 112),(R Z7688 u95 95),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3823⟩,⟨⟨(R Z543 u91 91),(R (R Z5302 u114 114) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1566 27),(R Z6968 u47 47),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u53 Z2735 53),Z4122⟩,⟨⟨Z811,(R Z5678 u126 126),Z811,Z811⟩,⟨(R u53 Z1874 53),(R Z7139 u95 95),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2943 121),(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4919 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,(R (R Z6585 u46 46) u95 95),Z1119,Z1119⟩,⟨Z2185,(R (R Z7457 u46 46) u95 95),Z2185,Z2185⟩,Z3591⟩,⟨⟨(R u4 Z335 4),(R Z5137 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1336,(R (R Z6852 u46 46) u95 95),Z1336,Z1336⟩,⟨(R u112 Z2491 112),(R (R Z7766 u47 47) u52 52),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3866⟩,⟨⟨(R u68 Z580 68),(R Z5381 u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),Z7016,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2752 117),(R Z4246 u126 126)⟩,⟨⟨(R Z913 u114 114),(R (R Z5730 u103 103) u126 126),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1954,(R Z7193 u95 95),Z1954,Z1954⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z4739 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4951 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1158,Z6720,Z1158,Z1158⟩,⟨Z2233,(R Z7480 u47 47),Z2233,Z2233⟩,Z3696⟩,⟨⟨(R u68 Z373 68),Z5196,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u60 (R u27 Z1398 27) 60),Z6888,(R u60 (R u27 Z1398 27) 60),(R u60 (R u27 Z1398 27) 60)⟩,⟨(R Z2582 u52 52),(R Z7810 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,(R Z3974 u78 78)⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z5530 u126 126),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1760,(R Z7051 u52 52),Z1760,Z1760⟩,(R u56 (R u53 Z2809 53) 56),Z4390⟩,⟨⟨(R u4 Z976 4),(R Z5795 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1984,Z7233,Z1984,Z1984⟩,(R Z3183 u46 46),(R (R Z4782 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5004 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1216 96),Z6752,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u112 Z2269 112),(R Z7599 u95 95),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3739⟩,⟨⟨Z462,(R Z5260 u103 103),Z462,Z462⟩,⟨Z1505,(R Z6937 u95 95),Z1505,Z1505⟩,Z2665,(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R Z5558 u127 127),(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨Z1818,(R Z7098 u95 95),Z1818,Z1818⟩,(R u57 Z2926 57),(R (R Z4546 u103 103) u126 126)⟩,⟨⟨Z1023,Z5989,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z7284 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3357,(R (R Z4825 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4892 u78 78) u114 114) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1087,Z6326,Z1087,Z1087⟩,⟨(R Z2161 u46 46),Z7439,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3531⟩,⟨⟨(R Z280 u78 78),(R Z5071 u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1302,(R Z6827 u52 52),Z1302,Z1302⟩,⟨(R (R Z2399 u78 78) u126 126),(R (R Z7702 u47 47) u95 95),(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,Z3829⟩,⟨⟨(R u4 Z548 4),(R Z5339 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1570 27),(R Z6979 u47 47),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u117 Z2739 117),(R Z4148 u103 103)⟩,⟨⟨(R u65 Z840 65),(R Z5686 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z7154 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u60 (R u57 Z2947 57) 60),(R Z4645 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4925,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1124,(R Z6646 u52 52),Z1124,Z1124⟩,⟨Z2189,Z7462,Z2189,Z2189⟩,Z3613⟩,⟨⟨(R u4 Z345 4),(R (R Z5147 u103 103) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1340,Z6863,Z1340,Z1340⟩,⟨(R u128 (R u112 Z2496 112) 128),(R (R Z7778 u46 46) u95 95),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3875⟩,⟨⟨(R u68 Z587 68),(R Z5391 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1694 65),(R Z7024 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 (R u53 Z2757 53) 56),Z4274⟩,⟨⟨(R u27 Z935 27),(R (R Z5746 u103 103) u127 127),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1962,(R Z7198 u46 46),Z1962,Z1962⟩,(R u60 (R (R Z3076 u52 52) u59 59) 60),(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4971,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1177 u95 95),(R Z6727 u46 46),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2237,(R (R Z7486 u47 47) u52 52),Z2237,Z2237⟩,Z3713⟩,⟨⟨(R u1 Z389 1),(R Z5207 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1432 96),Z6896,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2635 u52 52) u59 59),(R Z7824 u47 47),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,(R Z3982 u78 78)⟩,⟨⟨Z663,(R Z5534 u103 103),Z663,Z663⟩,⟨(R Z1764 u114 114),(R Z7073 u95 95),(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u53 Z2819 53),(R Z4470 u103 103)⟩,⟨⟨(R u4 Z987 4),(R (R Z5816 u126 126) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2030,Z7242,Z2030,Z2030⟩,(R (R Z3235 u47 47) u64 64),(R Z4789 u78 78)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z5012,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1235,Z6781,Z1235,Z1235⟩,⟨(R u112 Z2281 112),(R Z7641 u52 52),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3775⟩,⟨⟨(R Z487 u78 78),(R Z5271 u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1509,(R Z6942 u46 46),Z1509,Z1509⟩,(R (R Z2716 u114 114) u124 124),Z4056⟩,⟨⟨(R u77 Z735 77),(R (R Z5575 u114 114) u126 126),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R u4 Z1831 4),(R Z7114 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2930 121),Z4560⟩,⟨⟨(R u53 Z1033 53),Z6058,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u57 Z2100 57),Z7400,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3385,(R Z4841 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4857 u78 78) u103 103) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1056 117),(R Z6153 u46 46),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2119 121),Z7418,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3422⟩,⟨⟨Z228,(R Z5028 u127 127),Z228,Z228⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z6790 u47 47),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),Z7661,(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,Z3786⟩,⟨⟨(R u27 Z512 27),(R Z5283 u126 126),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1520,Z6952,Z1520,Z1520⟩,(R u53 Z2724 53),(R Z4113 u126 126)⟩,⟨⟨Z758,(R Z5658 u103 103),Z758,Z758⟩,⟨(R u68 Z1853 68),Z7123,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2935 121),(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4904,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1100,(R Z6394 u52 52),Z1100,Z1100⟩,⟨Z2175,(R Z7449 u46 46),Z2175,Z2175⟩,Z3548⟩,⟨⟨Z310,(R Z5086 u126 126),Z310,Z310⟩,⟨Z1317,(R Z6839 u95 95),Z1317,Z1317⟩,⟨(R (R Z2453 u103 103) u127 127),(R (R Z7738 u47 47) u95 95),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3840⟩,⟨⟨(R u4 Z560 4),(R Z5361 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z7003 u95 95),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u117 Z2744 117),(R Z4186 u127 127)⟩,⟨⟨Z864,(R (R Z5707 u126 126) u127 127),Z864,Z864⟩,⟨(R Z1919 u103 103),(R (R Z7167 u46 46) u47 47),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u57 Z2952 57),(R (R Z4692 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4935 u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R Z6682 u52 52),Z1129,Z1129⟩,⟨Z2219,(R Z7470 u46 46),Z2219,Z2219⟩,Z3651⟩,⟨⟨(R u4 Z353 4),(R Z5166 u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1347 27),(R Z6871 u47 47),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3880⟩,⟨⟨(R u77 Z638 77),(R (R Z5407 u114 114) u127 127),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1720,Z7038,Z1720,Z1720⟩,(R u53 Z2762 53),(R Z4310 u127 127)⟩,⟨⟨(R Z964 u91 91),(R Z5767 u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1970,Z7215,Z1970,Z1970⟩,(R u57 (R u53 Z3123 53) 57),(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4993,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u56 Z1186 56),Z6737,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2242,(R Z7574 u46 46),Z2242,Z2242⟩,Z3729⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5234 u127 127),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1471 u13 13),(R Z6913 u46 46),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2648,(R (R Z7838 u46 46) u52 52),Z2648,Z2648⟩,(R Z4010 u78 78)⟩,⟨⟨(R (R Z676 u13 13) u46 46),Z5542,(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1793,(R Z7078 u46 46),Z1793,Z1793⟩,(R (R (R Z2857 u103 103) u120 120) u127 127),(R Z4506 u126 126)⟩,⟨⟨(R u68 Z1008 68),(R Z5831 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u56 Z2046 56),(R Z7259 u95 95),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3331,(R Z4814 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4867 u78 78) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R Z6222 u47 47),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2126 121),(R Z7425 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3467⟩,⟨⟨Z250,(R Z5042 u114 114),Z250,Z250⟩,⟨(R u121 Z1279 121),(R Z6809 u95 95),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u77 Z2330 77),Z7673,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3803⟩,⟨⟨Z532,(R Z5291 u127 127),Z532,Z532⟩,⟨(R (R Z1551 u78 78) u126 126),Z6964,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u53 Z2729 53),(R Z4118 u127 127)⟩,⟨⟨(R u96 Z790 96),(R Z5670 u126 126),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1860 68),(R Z7133 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2940 121),(R Z4614 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4910 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1110,Z6514,Z1110,Z1110⟩,⟨Z2182,(R Z7454 u95 95),Z2182,Z2182⟩,Z3572⟩,⟨⟨(R Z330 u103 103),(R Z5113 u126 126),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1328,(R Z6845 u47 47),Z1328,Z1328⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z7757 u52 52),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3860⟩,⟨⟨(R u4 Z566 4),(R (R Z5371 u103 103) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7009,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u117 Z2749 117),(R Z4212 u103 103)⟩,⟨⟨Z895,(R (R Z5723 u103 103) u126 126),Z895,Z895⟩,⟨(R Z1948 u46 46),Z7190,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2982 121),(R (R Z4731 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4941 u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1146,Z6716,Z1146,Z1146⟩,⟨Z2225,(R Z7476 u47 47),Z2225,Z2225⟩,Z3684⟩,⟨⟨(R u68 Z367 68),(R (R Z5182 u114 114) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u27 Z1363 27) u59 59),(R (R Z6879 u46 46) u52 52),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7801 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3884⟩,⟨⟨(R u77 Z644 77),Z5522,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1736,Z7048,Z1736,Z1736⟩,Z2806,(R Z4380 u103 103)⟩,⟨⟨(R Z969 u91 91),(R (R Z5788 u126 126) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1974,(R Z7224 u47 47),Z1974,Z1974⟩,(R Z3180 u64 64),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5000 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),(R Z6745 u47 47),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u60 Z2256 60),Z7582,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3735⟩,⟨⟨Z440,(R Z5256 u126 126),Z440,Z440⟩,⟨(R u77 Z1481 77),Z6934,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2661,(R (R (R Z7849 u46 46) u47 47) u52 52),Z2661,Z2661⟩,(R (R Z4042 u78 78) u126 126)⟩,⟨⟨Z711,Z5551,Z711,Z711⟩,⟨(R Z1813 u103 103),Z7087,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u57 Z2916 57),(R Z4518 u103 103)⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5862 u114 114) u126 126) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7267,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3352,(R Z4818 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4881 u78 78) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,Z6302,Z1070,Z1070⟩,⟨Z2151,(R Z7432 u52 52),Z2151,Z2151⟩,Z3472⟩,⟨⟨(R Z275 u78 78),(R Z5050 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1290,Z6823,Z1290,Z1290⟩,⟨(R u112 Z2376 112),(R Z7693 u46 46),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3826⟩,⟨⟨(R Z544 u91 91),(R (R Z5312 u126 126) u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1567,Z6975,Z1567,Z1567⟩,(R u53 Z2736 53),Z4126⟩,⟨⟨(R u1 Z814 1),(R Z5679 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),(R (R Z7141 u46 46) u95 95),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2944 121),(R Z4626 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4920 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1120,(R (R Z6589 u47 47) u95 95),Z1120,Z1120⟩,⟨Z2186,(R (R Z7458 u47 47) u95 95),Z2186,Z2186⟩,Z3594⟩,⟨⟨(R u4 Z339 4),(R Z5139 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1337,(R (R Z6853 u47 47) u95 95),Z1337,Z1337⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z7770 u95 95),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3868⟩,⟨⟨(R u68 Z581 68),Z5382,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1668 1),Z7017,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u56 (R u53 Z2754 53) 56),(R Z4250 u127 127)⟩,⟨⟨(R Z914 u114 114),(R (R Z5731 u103 103) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1955,Z7194,Z1955,Z1955⟩,(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64),(R Z4741 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4967,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1165,(R Z6722 u95 95),Z1165,Z1165⟩,⟨Z2234,(R Z7481 u52 52),Z2234,Z2234⟩,Z3707⟩,⟨⟨(R u68 Z379 68),(R Z5197 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u60 (R u27 Z1403 27) 60),Z6889,(R u60 (R u27 Z1403 27) 60),(R u60 (R u27 Z1403 27) 60)⟩,⟨Z2585,(R (R Z7813 u46 46) u52 52),Z2585,Z2585⟩,(R Z3976 u78 78)⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R Z5531 u127 127),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R Z1761 u114 114),Z7069,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u56 (R u53 Z2810 53) 56),(R Z4398 u114 114)⟩,⟨⟨(R u4 Z978 4),(R (R Z5805 u114 114) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1998 u47 47),(R Z7235 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R Z4783 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R Z5007 u103 103),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u96 Z1219 96),(R Z6760 u46 46),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u112 Z2273 112),(R (R Z7601 u46 46) u95 95),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3741⟩,⟨⟨Z464,(R (R Z5262 u103 103) u114 114),Z464,Z464⟩,⟨Z1506,Z6939,Z1506,Z1506⟩,(R (R (R Z2713 u114 114) u120 120) u124 124),Z4053⟩,⟨⟨(R (R Z731 u13 13) u47 47),(R Z5564 u126 126),(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨(R u4 Z1822 4),(R Z7103 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2927 57),(R (R Z4547 u103 103) u126 126)⟩,⟨⟨(R u53 Z1027 53),(R Z6022 u52 52),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2095 57),(R (R Z7287 u46 46) u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3359,(R (R Z4838 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4893 u78 78) u114 114) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z6330,Z1088,Z1088⟩,⟨Z2166,(R Z7440 u46 46),Z2166,Z2166⟩,Z3534⟩,⟨⟨Z301,(R Z5072 u127 127),Z301,Z301⟩,⟨Z1305,Z6833,Z1305,Z1305⟩,⟨(R u112 Z2428 112),Z7706,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3830⟩,⟨⟨(R u4 Z551 4),(R Z5352 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1571 27),(R Z6983 u95 95),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u117 Z2740 117),Z4150⟩,⟨⟨(R u65 Z843 65),(R (R Z5696 u114 114) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R Z7159 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u60 (R u57 Z2948 57) 60),(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4926 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,(R Z6662 u47 47),Z1125,Z1125⟩,⟨Z2191,Z7463,Z2191,Z2191⟩,Z3620⟩,⟨⟨(R u4 Z346 4),(R Z5155 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1342 27),Z6864,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R (R Z7779 u47 47) u95 95),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3876⟩,⟨⟨(R u68 Z590 68),Z5392,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1698 65),(R Z7025 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2758 53),Z4278⟩,⟨⟨Z944,(R (R (R Z5752 u103 103) u126 126) u127 127),Z944,Z944⟩,⟨Z1963,(R Z7199 u47 47),Z1963,Z1963⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R Z4749 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4977 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1179 u95 95),(R Z6728 u47 47),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2238,(R Z7510 u52 52),Z2238,Z2238⟩,Z3716⟩,⟨⟨(R u65 Z415 65),(R Z5224 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6897 u46 46),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2639 u59 59),(R (R Z7827 u46 46) u47 47),(R Z2639 u59 59),(R Z2639 u59 59)⟩,(R Z3984 u78 78)⟩,⟨⟨Z664,(R (R Z5536 u103 103) u114 114),Z664,Z664⟩,⟨Z1765,Z7074,Z1765,Z1765⟩,(R u53 Z2820 53),(R Z4472 u103 103)⟩,⟨⟨(R u68 Z999 68),(R Z5823 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u56 Z2033 56),(R Z7244 u46 46),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R (R Z3237 u47 47) u59 59),(R Z4791 u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5019 u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6783,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2292 u124 124),(R Z7643 u95 95),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3776⟩,⟨⟨(R Z488 u78 78),(R Z5275 u126 126),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1510,(R Z6943 u47 47),Z1510,Z1510⟩,(R (R Z2717 u120 120) u124 124),(R Z4080 u103 103)⟩,⟨⟨(R u77 Z742 77),(R (R Z5576 u114 114) u127 127),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u4 Z1833 4),(R Z7115 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2931 121),(R Z4566 u114 114)⟩,⟨⟨(R u53 Z1038 53),(R Z6066 u95 95),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2102 57),(R Z7402 u95 95),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3388,(R (R Z4847 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1058 117),(R Z6162 u52 52),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2121 121),(R Z7419 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3424⟩,⟨⟨Z243,(R Z5030 u114 114),Z243,Z243⟩,⟨(R u121 Z1268 121),(R Z6791 u52 52),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2320 u13 13) u46 46),Z7662,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3787⟩,⟨⟨Z515,(R Z5284 u127 127),Z515,Z515⟩,⟨(R u96 Z1527 96),(R Z6957 u52 52),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u53 Z2725 53),(R Z4114 u126 126)⟩,⟨⟨(R Z780 u48 48),(R (R Z5661 u103 103) u126 126),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u68 Z1854 68),(R Z7124 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2936 121),(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4905,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,(R Z6442 u52 52),Z1101,Z1101⟩,⟨Z2178,(R Z7450 u47 47),Z2178,Z2178⟩,Z3550⟩,⟨⟨Z321,(R Z5087 u127 127),Z321,Z321⟩,⟨Z1320,Z6842,Z1320,Z1320⟩,⟨(R u112 Z2481 112),(R Z7746 u52 52),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3854⟩,⟨⟨(R u4 Z561 4),(R Z5362 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z7005 u46 46) u95 95),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u117 Z2745 117),Z4190⟩,⟨⟨Z882,(R (R Z5715 u103 103) u126 126),Z882,Z882⟩,⟨Z1924,(R (R Z7168 u46 46) u52 52),Z1924,Z1924⟩,(R u57 Z2953 57),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4936 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R (R Z6690 u46 46) u47 47),Z1134,Z1134⟩,⟨Z2220,(R Z7472 u52 52),Z2220,Z2220⟩,Z3671⟩,⟨⟨(R u68 Z361 68),(R Z5170 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1349 27),(R Z6872 u52 52),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7792 u46 46) u52 52) u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3881⟩,⟨⟨(R u77 Z639 77),(R Z5411 u127 127),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1726,Z7041,Z1726,Z1726⟩,(R u53 Z2763 53),(R Z4312 u127 127)⟩,⟨⟨Z966,(R (R Z5777 u114 114) u126 126),Z966,Z966⟩,⟨Z1971,Z7219,Z1971,Z1971⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4757 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4994,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u56 Z1189 56),Z6740,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u60 Z2245 60),(R Z7575 u47 47),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3730⟩,⟨⟨(R u65 Z427 65),Z5248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u13 13),(R Z6914 u47 47),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2649,(R (R Z7843 u46 46) u47 47),Z2649,Z2649⟩,(R Z4016 u78 78)⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z5545 u114 114),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨Z1794,(R Z7079 u47 47),Z1794,Z1794⟩,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z4509 u127 127)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5837 u126 126) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2052 u48 48),(R (R Z7261 u46 46) u95 95),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3337,(R (R Z4815 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4874 u78 78) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),(R Z6226 u52 52),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2136,Z7428,Z2136,Z2136⟩,Z3469⟩,⟨⟨Z251,(R (R Z5045 u114 114) u126 126),Z251,Z251⟩,⟨(R u121 Z1280 121),(R Z6814 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u77 Z2336 77),(R Z7674 u46 46),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3806⟩,⟨⟨(R Z540 u91 91),(R Z5298 u114 114),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u27 Z1564 27),Z6966,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u53 Z2731 53),(R Z4119 u127 127)⟩,⟨⟨(R u112 (R u96 Z794 96) 112),(R Z5671 u127 127),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u68 Z1863 68),(R Z7134 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2941 121),(R Z4615 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4913,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R Z6526 u52 52),Z1114,Z1114⟩,⟨Z2183,(R Z7455 u95 95),Z2183,Z2183⟩,Z3575⟩,⟨⟨(R Z332 u103 103),(R Z5114 u127 127),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1329,(R Z6846 u52 52),Z1329,Z1329⟩,⟨(R u128 (R u112 Z2488 112) 128),(R (R Z7763 u46 46) u47 47),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3861⟩,⟨⟨(R u68 Z574 68),(R (R Z5372 u103 103) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z7013 u47 47),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,(R u117 Z2750 117),Z4214⟩,⟨⟨Z901,(R (R Z5724 u103 103) u127 127),Z901,Z901⟩,⟨(R Z1949 u46 46),Z7191,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R Z4732 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4944,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,Z6718,Z1151,Z1151⟩,⟨Z2228,(R Z7477 u52 52),Z2228,Z2228⟩,Z3686⟩,⟨⟨(R u68 Z371 68),(R (R Z5192 u126 126) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u27 Z1364 27) u59 59),Z6884,(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7805 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3885⟩,⟨⟨(R u77 Z645 77),Z5523,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1743,(R Z7049 u46 46),Z1743,Z1743⟩,(R u56 (R u53 Z2807 53) 56),Z4382⟩,⟨⟨Z970,(R Z5790 u114 114),Z970,Z970⟩,⟨Z1975,(R Z7225 u52 52),Z1975,Z1975⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4766 u78 78) u126 126)⟩⟩,⟨⟨⟨Z175,(R Z5001 u127 127),Z175,Z175⟩,⟨(R u96 Z1210 96),(R Z6746 u52 52),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u60 Z2258 60),(R Z7584 u46 46),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3737⟩,⟨⟨Z459,(R Z5257 u127 127),Z459,Z459⟩,⟨(R Z1495 u95 95),Z6935,(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2662,(R (R Z4044 u78 78) u126 126)⟩,⟨⟨Z713,(R Z5553 u114 114),Z713,Z713⟩,⟨(R Z1814 u103 103),(R Z7091 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u57 Z2917 57),(R Z4520 u103 103)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5868 u126 126) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2083,(R Z7275 u47 47),Z2083,Z2083⟩,Z3353,(R (R Z4820 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4882 u78 78) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z6306,Z1076,Z1076⟩,⟨(R Z2157 u46 46),(R Z7435 u95 95),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3489⟩,⟨⟨(R Z276 u78 78),(R (R Z5056 u126 126) u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1299,(R Z6825 u46 46),Z1299,Z1299⟩,⟨Z2379,(R Z7699 u95 95),Z2379,Z2379⟩,Z3827⟩,⟨⟨(R Z545 u91 91),(R Z5329 u103 103),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1568,Z6976,Z1568,Z1568⟩,(R u117 Z2737 117),Z4134⟩,⟨⟨(R u1 Z817 1),Z5682,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1885 53),(R (R Z7142 u47 47) u95 95),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2945 121),(R Z4641 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4921,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1122,(R Z6622 u52 52),Z1122,Z1122⟩,⟨Z2187,(R (R Z7459 u52 52) u95 95),Z2187,Z2187⟩,Z3595⟩,⟨⟨(R u4 Z340 4),(R Z5140 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,(R (R Z6854 u52 52) u95 95),Z1338,Z1338⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z7771 u95 95),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3873⟩,⟨⟨(R u68 Z583 68),(R Z5388 u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1689 65),(R Z7019 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 (R u53 Z2755 53) 56),Z4258⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5741 u103 103) u114 114) u126 126),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1959,Z7196,Z1959,Z1959⟩,(R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64),(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4968 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1174,Z6724,Z1174,Z1174⟩,⟨Z2235,(R (R Z7483 u46 46) u47 47),Z2235,Z2235⟩,Z3710⟩,⟨⟨Z384,Z5200,Z384,Z384⟩,⟨(R u60 (R u27 Z1404 27) 60),Z6890,(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩,⟨Z2613,(R Z7821 u52 52),Z2613,Z2613⟩,(R Z3978 u78 78)⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R Z5532 u103 103),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R Z1762 u114 114),Z7070,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u53 Z2817 53),(R Z4414 u126 126)⟩,⟨⟨(R u4 Z982 4),(R (R Z5806 u114 114) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2000,Z7238,Z2000,Z2000⟩,(R (R Z3233 u59 59) u64 64),(R Z4785 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5010 u103 103) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1222 96),(R Z6761 u47 47),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u112 Z2275 112),(R (R Z7602 u47 47) u95 95),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3756⟩,⟨⟨Z476,(R (R Z5266 u103 103) u126 126),Z476,Z476⟩,⟨Z1507,Z6940,Z1507,Z1507⟩,(R (R (R Z2714 u114 114) u120 120) u124 124),Z4054⟩,⟨⟨(R u77 Z732 77),(R Z5565 u127 127),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u4 Z1825 4),(R Z7109 u95 95),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2928 57),(R (R Z4551 u103 103) u127 127)⟩,⟨⟨(R u53 Z1030 53),Z6042,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u57 Z2097 57),(R (R Z7290 u47 47) u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3373,(R Z4839 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4896 u78 78) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1090,(R Z6334 u46 46),Z1090,Z1090⟩,⟨Z2167,(R Z7441 u47 47),Z2167,Z2167⟩,Z3536⟩,⟨⟨Z302,Z5074,Z302,Z302⟩,⟨Z1310,Z6834,Z1310,Z1310⟩,⟨(R u112 Z2431 112),Z7707,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3833⟩,⟨⟨(R u4 Z554 4),Z5353,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u27 Z1572 27),(R Z6989 u47 47),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u117 Z2741 117),Z4158⟩,⟨⟨(R u65 Z845 65),(R (R Z5697 u114 114) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),(R Z7160 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u60 (R u57 Z2949 57) 60),(R (R Z4686 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4927,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1126,(R Z6666 u52 52),Z1126,Z1126⟩,⟨Z2198,(R Z7466 u52 52),Z2198,Z2198⟩,Z3633⟩,⟨⟨(R u4 Z347 4),(R Z5156 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1343 27),(R Z6865 u46 46),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R (R Z7783 u46 46) u95 95),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3877⟩,⟨⟨(R u68 Z592 68),(R Z5395 u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1700 65),(R Z7028 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2759 53),Z4282⟩,⟨⟨Z947,(R Z5759 u126 126),Z947,Z947⟩,⟨Z1965,(R Z7200 u52 52),Z1965,Z1965⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4750 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4978 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1180 u95 95),(R Z6729 u52 52),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2239,(R Z7518 u46 46),Z2239,Z2239⟩,Z3718⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z5226,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1447,Z6906,Z1447,Z1447⟩,⟨Z2645,(R Z7834 u47 47),Z2645,Z2645⟩,(R Z3986 u78 78)⟩,⟨⟨Z666,(R Z5537 u103 103),Z666,Z666⟩,⟨Z1771,Z7075,Z1771,Z1771⟩,(R u53 Z2821 53),Z4480⟩,⟨⟨(R u68 Z1002 68),(R (R Z5826 u114 114) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u56 Z2036 56),(R Z7245 u47 47),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3317,(R (R Z4793 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5020 u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),Z6787,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z7654 u95 95),Z2295,Z2295⟩,Z3778⟩,⟨⟨(R Z491 u78 78),(R Z5276 u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1517,(R Z6944 u52 52),Z1517,Z1517⟩,(R (R (R Z2718 u114 114) u120 120) u124 124),Z4084⟩,⟨⟨(R u77 Z744 77),(R Z5579 u126 126),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u4 Z1836 4),(R Z7116 u52 52),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2932 121),(R Z4581 u126 126)⟩,⟨⟨(R u53 Z1041 53),(R Z6089 u47 47),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2112 121),Z7405,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3390,(R (R Z4848 u78 78) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22787 ok22787)
