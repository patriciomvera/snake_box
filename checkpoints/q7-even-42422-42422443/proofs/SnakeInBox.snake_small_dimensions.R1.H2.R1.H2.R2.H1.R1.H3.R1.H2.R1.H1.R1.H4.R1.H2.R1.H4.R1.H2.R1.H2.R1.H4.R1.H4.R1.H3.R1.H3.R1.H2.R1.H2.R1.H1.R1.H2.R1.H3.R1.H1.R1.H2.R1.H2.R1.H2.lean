import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s34514 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 140750106181670) (lf 90117)) (node (lf 2617548835) (lf 981883685417205812) (lf 2617548835) (lf 2617548835)) (node (lf 113812943986883) (lf 9371972923417646891086) (lf 113812943986883) (lf 113812943986883)) (node (lf 8389533805) (lf 990874390789013516) (lf 8389533805) (lf 8389533805))) (node (node (lf 1384601) (lf 113258757996549) (lf 882809993186279486) (lf 1384601)) (node (lf 1532075) (lf 1144046257351671920) (lf 1532075) (lf 1532075)) (node (lf 52232104501263) (lf 1022421578413490188) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056419) (lf 1153022669206519822) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 981886982274367546) (lf 1812127763) (lf 1812127763)) (node (lf 64325255864341) (lf 1144026463994478646) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108004270018969750) (lf 1022421579755667488) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1711436586065756268) (lf 7969714098252183502870) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671579275) (lf 119855827861588) (lf 10671579275) (lf 10671579275)) (node (lf 16980091061) (lf 9371927876426256826426) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 138003206340696) (lf 1892455) (lf 1892455)) (node (lf 3227927) (lf 7969786161343779700768) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3375461) (lf 990893084902883376) (lf 1204359)) (node (lf 10773348927599102173188) (lf 927843788423544890) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 598087) (lf 1144039658134208596) (lf 598087) (lf 598087)) (node (lf 7584211047) (lf 7231916387398939181068) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 837768495663366196) (lf 14765490270) (lf 11476787339)) (node (lf 12684927117) (lf 9371783757939645825076) (lf 12684927117) (lf 12684927117)) (node (lf 12396716463577138528272) (lf 124809334865934) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16980549861) (lf 120955809284110) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981044251920580612) (lf 1144016568994218042) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424759956) (lf 1135024762163740726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733439131) (lf 1022418281489170468) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544365527102) (lf 828744801116946454) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805797013) (lf 1026938371845161046) (lf 10805797013) (lf 10805797013)) (node (lf 17047216314) (lf 8855365009061525962828) (lf 17047216314) (lf 17047216314)) (node (lf 62129454243941) (lf 140752723623998) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440943) (lf 140750106132512) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1220741) (lf 3457387) (lf 7305793455477668479024) (lf 1220741)) (node (lf 92370185240710) (lf 1135019266887614540) (lf 92370185240710) (lf 92370185240710)) (node (lf 1663051) (lf 9298239994716249522262) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 8560172032700990390284) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 1144013270325116980) (lf 140752253861950) (lf 1171471)) (node (lf 7449600039) (lf 1135006070466052148) (lf 7449600039) (lf 7449600039)) (node (lf 48933972254741) (lf 137998642167828) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001705) (lf 1153009475469443092) (lf 17249001705) (lf 17249001705))) (node (node (lf 7895918115861830975622) (lf 1035940071326973957) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 7600977394952135344186) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523604055) (lf 124809335062566) (lf 8523604055) (lf 8523604055)) (node (lf 3227907) (lf 140752253534230) (lf 3227907) (lf 3227907))) (node (node (lf 12684796045) (lf 1035953267547095140) (lf 12684796045) (lf 12684796045)) (node (lf 97322144410151951708749891) (lf 8412697194487219961932) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15638241449) (lf 140754334302278) (lf 15638241449) (lf 15638241449)) (node (lf 3473723) (lf 1153049058693939232) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598033) (lf 3187075) (lf 1044938479991849016) (lf 598033)) (node (lf 11342766245) (lf 139648580960340) (lf 11342766245) (lf 11342766245)) (node (lf 5167996941) (lf 9372081021903331885156) (lf 5167996941) (lf 5167996941)) (node (lf 974947) (lf 7010483402019495477262) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 131948911968263) (lf 120960775340120) (lf 3288473613)) (node (lf 3959857203) (lf 927843783054671926) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 1130491477735243802) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153056760913527000) (lf 140750106034196) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10805780631) (lf 981897974504865797) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 9371873833230728282170) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 1022424879901212728) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 990899680496353306) (lf 3260685) (lf 3260685))) (node (node (lf 87421577519247) (lf 1135039055815114757) (lf 87421577519247) (lf 87421577519247)) (node (lf 112713432342723) (lf 1080977167783460942) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941731) (lf 17181728862) (lf 1941731) (lf 1941731)) (node (lf 3162439) (lf 140752253648932) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3211609) (lf 1153025969352065062) (lf 286727)) (node (lf 12013838499) (lf 102265185058870) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 9372026966613175435342) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501005) (lf 1153006176397639692) (lf 8389501005) (lf 8389501005))) (node (node (lf 1138699) (lf 10603642885) (lf 104466221875262) (lf 1138699)) (node (lf 11879669925) (lf 1026919677798301748) (lf 11879669925) (lf 11879669925)) (node (lf 113813011087502) (lf 124809334849548) (lf 113813011087502) (lf 113813011087502)) (node (lf 1859763) (lf 140750105985038) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1035930177802911802) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447603) (lf 1080977167783411766) (lf 103916265447603) (lf 103916265447603)) (node (lf 5973401625) (lf 1130512368859136032) (lf 5973401625) (lf 5973401625)) (node (lf 208915598835820) (lf 738672808569372694) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14698111123) (lf 126450682986501) (lf 14698111123) (lf 14698111123)) (node (lf 4228341815) (lf 9371972912422530613306) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 12617277534) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195163) (lf 1153018272367902752) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3506533) (lf 855787295105073200) (lf 1335435)) (node (lf 12148088997) (lf 1026922980225876026) (lf 12148088997) (lf 12148088997)) (node (lf 5973286981) (lf 1135039055815114836) (lf 5973286981) (lf 5973286981)) (node (lf 7449927759) (lf 7010591487311040937996) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 927840488210939956) (lf 17181409374) (lf 7453250302387237781643)) (node (lf 846773498378748044) (lf 8043699249423435006004) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 5704933395) (lf 140754333843470) (lf 5704933395) (lf 5704933395)) (node (lf 8523800679) (lf 140747018584078) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925139) (lf 927853682484691020) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796967) (lf 1080983764853276726) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020867820175514) (lf 1022435873675477028) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1153061709118619886) (lf 972880883672088598) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10403094669) (lf 1080981565829988359) (lf 10403094669) (lf 10403094669)) (node (lf 139650796044446) (lf 981896874993287244) (lf 139650796044446) (lf 139650796044446)) (node (lf 13282128667113555558440) (lf 124809335308356) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506485) (lf 8560145022098342395936) (lf 3506485) (lf 3506485)))) (node (node (node (lf 122887) (lf 3408241) (lf 8560181059691454447664) (lf 122887)) (node (lf 126455045701766) (lf 981897979068366926) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107521091) (lf 8855464095949909688410) (lf 6107521091) (lf 6107521091)) (node (lf 141303419347121) (lf 1044956069225103372) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113810124955787) (lf 112159112134710) (lf 8560181070686570725444) (lf 113810124955787)) (node (lf 11142328850567661928462) (lf 9371909858729212428340) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 12544182333624451366932) (lf 1130491477466808342) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577798329) (lf 846773496901402644) (lf 16577798329) (lf 16577798329))) (node (node (lf 1253401) (lf 1080976068271767559) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 8412634134196832010298) (lf 3825655849) (lf 3825655849)) (node (lf 69825364451407) (lf 140752723427366) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 7010483408616565243930) (lf 3514795) (lf 3514795))) (node (node (lf 846764701211852940) (lf 1144039658604183652) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13624729795) (lf 9371927886321861476428) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 138003205570648) (lf 909421) (lf 909421)) (node (lf 3375425) (lf 846773497975144484) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1106053) (lf 3416479) (lf 990896383974686776) (lf 1106053)) (node (lf 11879653541) (lf 1144031963700510806) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 9372081028500401651824) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 1153011674090078222) (lf 811059) (lf 811059))) (node (node (lf 401425) (lf 139646903238710) (lf 140751984640088) (lf 401425)) (node (lf 3691405347) (lf 1035930175722176566) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038389123694614) (lf 124809334964250) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153056760108089528) (lf 1153025968144105492) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 12416393365) (lf 1035941173053407310) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 1080966172667183162) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930430971941) (lf 1044959920468590648) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211535) (lf 6493992592248802672672) (lf 3211535) (lf 3211535))) (node (node (lf 720663361889681550) (lf 1144046255673950320) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8412634141899923931268) (lf 8412679181188222074958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958115) (lf 7305550241306580729868) (lf 1958115) (lf 1958115)) (node (lf 3293511) (lf 7969786164642314584102) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 120957419896870) (lf 548875)) (node (lf 8338730055520019054755) (lf 117658348077110) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 1144031961552699476) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974509) (lf 6789122472035066576908) (lf 1974509) (lf 1974509))) (node (node (lf 1812062219) (lf 113260301500423) (lf 140750643232836) (lf 1812062219)) (node (lf 11476967565) (lf 7527109350565335220276) (lf 11476967565) (lf 11476967565)) (node (lf 1071970524325265550) (lf 140752723214348) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566549) (lf 1153025967741452302) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 1080966174210916410) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 119852807913526) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 138003474546720) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131228) (lf 6789194535126662774806) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 102815008776339) (lf 131948912214023) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341879) (lf 9298239979323086733370) (lf 8523341879) (lf 8523341879)) (node (lf 128108608413863) (lf 127558584074344) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457315) (lf 828750298675085344) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1597603) (lf 3457383) (lf 120958896963632) (lf 1597603)) (node (lf 1368103) (lf 1144016570537721914) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 9298140915524447191126) (lf 7047159881) (lf 7047159881)) (node (lf 909391) (lf 120958896668684) (lf 909391) (lf 909391))) (node (node (lf 1207006482449645572) (lf 1026919677798285319) (lf 1153029269497610302) (lf 1207006482449645572)) (node (lf 1062952877562298508) (lf 9298077846437966217268) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14698602707) (lf 1022408384810631188) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 7010438369321756573716) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 112159246417996) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 1080989262411497526) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853197) (lf 1022418281623388198) (lf 14832853197) (lf 14832853197)) (node (lf 1148555360443678910) (lf 990896381692985366) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14832328845) (lf 1026940570868416602) (lf 14832328845) (lf 14832328845)) (node (lf 3825606689) (lf 1135019264605585484) (lf 3825606689) (lf 3825606689)) (node (lf 15638257893) (lf 140752723673156) (lf 15638257893) (lf 15638257893)) (node (lf 3473719) (lf 1153029267484344352) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1171591) (lf 3359091) (lf 8560262124484747264048) (lf 1171591)) (node (lf 3825541159) (lf 1135020366399242318) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 9298194960918998990938) (lf 14698520779) (lf 14698520779)) (node (lf 1085498367919587504) (lf 1153002877996924942) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 927828394321764486) (lf 119855827861558) (lf 140752253911108) (lf 927828394321764486)) (node (lf 401425) (lf 9371927873127721943092) (lf 401425) (lf 401425)) (node (lf 1761367) (lf 1022424877619511318) (lf 1761367) (lf 1761367)) (node (lf 17248985273) (lf 1153018271562596372) (lf 17248985273) (lf 17248985273))) (node (node (lf 5972893719) (lf 1135019265344110668) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 9371864826031473524794) (lf 12416622761) (lf 12416622761)) (node (lf 729121) (lf 103365905178672) (lf 729121) (lf 729121)) (node (lf 3211529) (lf 846773497304055834) (lf 3211529) (lf 3211529))) (node (node (lf 990895282450497676) (lf 1080990363466727526) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1613893) (lf 9371972922318135263308) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 15235514462) (lf 909411) (lf 909411)) (node (lf 3547567) (lf 990893084097576996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3539325) (lf 990900782021263416) (lf 1646727)) (node (lf 15637815465) (lf 1135026963469008986) (lf 15637815465) (lf 15637815465)) (node (lf 1062970472097464460) (lf 1022398488668962828) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056437) (lf 747675609777618958) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 918836583665713159) (lf 140753058463838) (lf 10805715085)) (node (lf 12148170899) (lf 927853678659469366) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1022407286104293408) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 1044956069761974292) (lf 1040507) (lf 1040507))) (node (node (lf 14564139161) (lf 1135020364855738446) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 8486466146488078221370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678058756990325784612) (lf 124807321976894) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178773) (lf 1153011675298037792) (lf 3178773) (lf 3178773))) (node (node (lf 855771350710796430) (lf 1144052852743716988) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 9371909873022863589454) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 6051198665889813790732) (lf 1859787) (lf 1859787)) (node (lf 3457357) (lf 1153018272770555942) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 7010591507102250238000) (lf 1204357)) (node (lf 10773132748219717271556) (lf 131951999451190) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486466157489772093574) (lf 1135026961187029076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16980484301) (lf 738667311011233804) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403029131) (lf 131951999639664) (lf 140750777450566) (lf 10403029131)) (node (lf 15906250917) (lf 8412553066105004310580) (lf 15906250917) (lf 15906250917)) (node (lf 925775) (lf 103363623280654) (lf 925775) (lf 925775)) (node (lf 7852433461) (lf 990900779202691086) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 1135009369739460666) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 139646433132598) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844703002650) (lf 1130531060557086752) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089087) (lf 792716004097916950) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 139646903238740) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 7896134317226884448332) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 17181925564) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 972880884343177248) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3309929) (lf 7969849220534656024624) (lf 172037)) (node (lf 6912532515) (lf 981896879556739148) (lf 6912532515) (lf 6912532515)) (node (lf 14564270277) (lf 9371972927815693402198) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 990896381021896716) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758472331) (lf 1080962875541815348) (lf 990910678028714046) (lf 13758472331)) (node (lf 3288653839) (lf 9371873829932193398836) (lf 3288653839) (lf 3288653839)) (node (lf 14698569875) (lf 1022435872601735188) (lf 14698569875) (lf 14698569875)) (node (lf 2023639) (lf 7969714097152671875092) (lf 2023639) (lf 2023639))) (node (node (lf 118207768879251) (lf 981896874993221637) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 1144040757645852726) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087639) (lf 1130507971215212582) (lf 6376087639) (lf 6376087639)) (node (lf 17249050865) (lf 990900779739562006) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832378005) (lf 1135026961925505114) (lf 14832378005) (lf 14832378005)) (node (lf 1441185969377509408) (lf 8486466156383682871372) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 15638257865) (lf 138003474858054) (lf 15638257865) (lf 15638257865)) (node (lf 3309881) (lf 120957017243680) (lf 3309881) (lf 3309881)))) (node (node (node (lf 204807) (lf 3506547) (lf 140749300285488) (lf 204807)) (node (lf 7046766629) (lf 125354929586260) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 8855473108646722584676) (lf 13893197963) (lf 13893197963)) (node (lf 974965) (lf 1153003977508569102) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 126450682740741) (lf 140752253927494) (lf 2214731791)) (node (lf 16174686353) (lf 9298239976024551850036) (lf 16174686353) (lf 16174686353)) (node (lf 52232775720983) (lf 124804636852246) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248887001) (lf 1153022669609173012) (lf 17248887001) (lf 17248887001))) (node (node (lf 3825475609) (lf 1144026464598868044) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909034) (lf 8412643141396086767674) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 811075) (lf 140752723509296) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 140750106083354) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282395) (lf 1144040757645852677) (lf 105014166282395) (lf 105014166282395)) (node (lf 55531042086981) (lf 9298239989218691383372) (lf 55531042086981) (lf 55531042086981)) (node (lf 811051) (lf 17181728988) (lf 811051) (lf 811051)) (node (lf 3227973) (lf 990896382632509476) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646725) (lf 3441023) (lf 1044956072177893432) (lf 1646725)) (node (lf 352291) (lf 1144039660281905252) (lf 352291) (lf 352291)) (node (lf 5302214671) (lf 1022408384273760268) (lf 5302214671) (lf 5302214671)) (node (lf 2056439) (lf 990888684574605326) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 102263507550266) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1026932871938015286) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068102) (lf 1130504672277626912) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2089211) (lf 6493947550754970746902) (lf 2089211) (lf 2089211))) (node (node (lf 50031738707979) (lf 117656804573268) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548475) (lf 8412697184591615311930) (lf 1548475) (lf 1548475)) (node (lf 9003074085041039229124) (lf 108864268427334) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293461) (lf 1153012774809681952) (lf 3293461) (lf 3293461))) (node (node (lf 10805829785) (lf 837768497341087796) (lf 10805829785) (lf 10805829785)) (node (lf 98530627489893313900199942) (lf 9298140911126400680014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1663147) (lf 666609716973174796) (lf 1663147) (lf 1663147)) (node (lf 3244369) (lf 8560118003799113007142) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 7231979452087373643814) (lf 548869)) (node (lf 87650737709102135901454371) (lf 1080962877219536948) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 118210990497987) (lf 8855473096552094679118) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584194637) (lf 675616916227932172) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646745) (lf 119855827861509) (lf 891817192441036862) (lf 1646745)) (node (lf 1400971) (lf 1144052854421438588) (lf 1400971) (lf 1400971)) (node (lf 113813078204559) (lf 1022424876948422668) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056403) (lf 855787292823371790) (lf 2056403) (lf 2056403))) (node (node (lf 3422773267) (lf 981886982408585274) (lf 3422773267) (lf 3422773267)) (node (lf 11363716797751741530148) (lf 963883575726948406) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108003719927611542) (lf 1022424878290599968) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 208915598884980) (lf 990879889018322966) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12550660251) (lf 125351037140997) (lf 12550660251) (lf 12550660251)) (node (lf 16980091061) (lf 8486529196882861523002) (lf 16980091061) (lf 16980091061)) (node (lf 65428391796839) (lf 14765490275) (lf 65428391796839) (lf 65428391796839)) (node (lf 3277079) (lf 990888685782564896) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3391845) (lf 828759094768107568) (lf 1335431)) (node (lf 12148056227) (lf 102265185271866) (lf 12148056227) (lf 12148056227)) (node (lf 5973286983) (lf 1080990361923141716) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 990888684440387596) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 918833285130780677) (lf 127558114312296) (lf 13624270987)) (node (lf 15906349221) (lf 7600977391653600460852) (lf 15906349221) (lf 15906349221)) (node (lf 1728595) (lf 138003474399246) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1044956069359321102) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840614172431630340) (lf 927853678659469317) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 1144031961552699446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410684874907) (lf 103365099675684) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457101795695841518534718) (lf 8560117995003019984918) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805797005) (lf 1035945568885194757) (lf 10805797005) (lf 10805797005)) (node (lf 139650796044446) (lf 9298086866831360507980) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243881) (lf 140754334236734) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 7969849211738563002400) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1351813) (lf 3539307) (lf 8560172052492199690288) (lf 1351813)) (node (lf 1035920284480454790) (lf 1144026466142371916) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 9372026971011221946454) (lf 5302231115) (lf 5302231115)) (node (lf 7584161841) (lf 990910674673270796) (lf 7584161841) (lf 7584161841))) (node (node (lf 9961593089371192508422) (lf 1144013270459334708) (lf 140750239809598) (lf 9961593089371192508422)) (node (lf 11142112670088564097038) (lf 1144013269855010868) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 64327403610133) (lf 1044959918052671508) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001689) (lf 7231862348601457147924) (lf 17249001689) (lf 17249001689))) (node (node (lf 963853893275631750) (lf 1035940073407561804) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 918836584202731578) (lf 1515577) (lf 1515577)) (node (lf 8523604047) (lf 124805710594086) (lf 8523604047) (lf 8523604047)) (node (lf 3260675) (lf 1044917583902130198) (lf 3260675) (lf 3260675))) (node (node (lf 14832279693) (lf 1080989262411497479) (lf 14832279693) (lf 14832279693)) (node (lf 13356277955) (lf 8486484170782192386124) (lf 13356277955) (lf 13356277955)) (node (lf 16175145161) (lf 124809335472216) (lf 16175145161) (lf 16175145161)) (node (lf 3506491) (lf 7010510435711887654948) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335897) (lf 3219847) (lf 140750106329144) (lf 335897)) (node (lf 11879653543) (lf 981902377114878038) (lf 11879653543) (lf 11879653543)) (node (lf 5167947789) (lf 9298240003512342544486) (lf 5167947789) (lf 5167947789)) (node (lf 974931) (lf 7305631307199385174030) (lf 974931) (lf 974931))) (node (node (lf 139277) (lf 131950455947318) (lf 1044956074325377112) (lf 139277)) (node (lf 3557187619) (lf 963872580610506806) (lf 3557187619) (lf 3557187619)) (node (lf 103366625961301253300994070) (lf 103364428587034) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153056760913526968) (lf 7969849205141493235732) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12416393367) (lf 981897977524863054) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 981886979388637242) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 124809335210040) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 120956614590490) (lf 3293453) (lf 3293453))) (node (node (lf 105014032031895) (lf 1135039056419192944) (lf 105014032031895) (lf 105014032031895)) (node (lf 125907840311491) (lf 1135020364117213262) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056429) (lf 17181925470) (lf 2056429) (lf 2056429)) (node (lf 3211591) (lf 140748494979108) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 891803991993270310) (lf 548871)) (node (lf 11476983971) (lf 112160789856310) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 9372081009808703979598) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175177957) (lf 6051252709085342334988) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 10604290102) (lf 1044939579771912254) (lf 1006739467)) (node (lf 12685025451) (lf 1080962874132054068) (lf 12685025451) (lf 12685025451)) (node (lf 1071970524325265550) (lf 138003474382860) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1728691) (lf 7305766415188206534670) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1035930177937129530) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 1135020364117164086) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385241) (lf 1022435873407041568) (lf 5973385241) (lf 5973385241)) (node (lf 141304224719069) (lf 846767999477399574) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627467) (lf 126452763508820) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 8855473085556978401338) (lf 516155) (lf 516155)) (node (lf 108203214782563297027211302) (lf 15235252318) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244315) (lf 846777895753285664) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3359079) (lf 882808892869345328) (lf 1597579)) (node (lf 15369314469) (lf 1035930179480633402) (lf 15369314469) (lf 15369314469)) (node (lf 7047028805) (lf 1144046255204073556) (lf 7047028805) (lf 7047028805)) (node (lf 909415) (lf 828739303558807564) (lf 909415) (lf 909415))) (node (node (lf 1155085) (lf 98964972666932) (lf 140753059151976) (lf 1155085)) (node (lf 1062952877965000868) (lf 8412634130898297126964) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 6107619411) (lf 1022405086275698708) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 1153049057485979662) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147957909) (lf 112155823800325) (lf 12147957909) (lf 12147957909)) (node (lf 31339772796951) (lf 1135026961187029046) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224362949183415074970) (lf 124809335046180) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106302) (lf 120958896750614) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684845205) (lf 1080981567373705302) (lf 12684845205) (lf 12684845205)) (node (lf 4228325425) (lf 1026932871938080844) (lf 4228325425) (lf 4228325425)) (node (lf 13282160193960348811304) (lf 124807723860036) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522869) (lf 1153025968949411872) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3441009) (lf 1153030368069730352) (lf 188423)) (node (lf 1384489) (lf 1026933975342153806) (lf 1384489) (lf 1384489)) (node (lf 6107521035) (lf 9298185953719744233562) (lf 6107521035) (lf 6107521035)) (node (lf 141303419314353) (lf 140752253452300) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 711647915559436422) (lf 112159246352438) (lf 972885277960503364) (lf 711647915559436422)) (node (lf 11142328850567259275278) (lf 8412697181293080428596) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 12544308436063486623764) (lf 1022407285433204758) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577667257) (lf 7010555462912068419604) (lf 16577667257) (lf 16577667257))) (node (node (lf 1677910037) (lf 1080976069815566412) (lf 1677910037) (lf 1677910037)) (node (lf 3825655833) (lf 8486421110491804434490) (lf 3825655833) (lf 3825655833)) (node (lf 69825364418639) (lf 140754334040102) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 720660609083113498) (lf 3547567) (lf 3547567))) (node (node (lf 990879889287708812) (lf 1144039658134208519) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14161600707) (lf 8486529206778466173004) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 1044959922616074328) (lf 893027) (lf 893027)) (node (lf 3408193) (lf 990888686051000356) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1187975) (lf 3441021) (lf 855785090578890808) (lf 1187975)) (node (lf 12416524453) (lf 1026940572411920474) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097464516) (lf 16845865059) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 679987) (lf 846767998940528654) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 139647037456438) (lf 127558113624158) (lf 9731956877)) (node (lf 3691405331) (lf 1080966172666970166) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 138003474497562) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153055660596461752) (lf 891794096388620308) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 14563877013) (lf 1080977169192976462) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 1135009369000935482) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139018789) (lf 140752723574840) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244303) (lf 7231862355198526914592) (lf 3244303) (lf 3244303))) (node (node (lf 855771900802187414) (lf 1144046255204073479) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1026930679425286276) (lf 8486466157483194499150) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056431) (lf 639588119208902668) (lf 2056431) (lf 2056431)) (node (lf 3342663) (lf 990888686185218086) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 140752253665318) (lf 286739)) (node (lf 1351717) (lf 119857371365430) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 1026940568519524436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484325) (lf 7010483400919983849484) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885902347) (lf 113260301967438) (lf 972886383780364358) (lf 2885902347)) (node (lf 12684976269) (lf 7600896326860307644468) (lf 12684976269) (lf 12684976269)) (node (lf 647245) (lf 140754333827084) (lf 647245) (lf 647245)) (node (lf 8389566517) (lf 7305793436785970806798) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013756563) (lf 1135009369000722437) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 125351037141046) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374549144) (lf 124805307940896) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445872513900345131196) (lf 846773497035620374) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 120407194820755) (lf 131950455947348) (lf 120407194820755) (lf 120407194820755)) (node (lf 1040447) (lf 9372026955618059157562) (lf 1040447) (lf 1040447)) (node (lf 131407143297191) (lf 17181409379) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 8560118000500578123808) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 103365904941104) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 927853684028194892) (lf 6912548903) (lf 6912548903)) (node (lf 13490512069) (lf 9371927891819419615318) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 103363489021964) (lf 16175194343) (lf 16175194343))) (node (node (lf 1207006482650996740) (lf 1026919680147488820) (lf 990900782423916606) (lf 1207006482650996740)) (node (lf 1062952877964951692) (lf 9371864822732938641460) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14430134467) (lf 103364025933844) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 7969669061156398088212) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632912558071889926) (lf 963882476215304197) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 65424767508503) (lf 1135032458745249846) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353243) (lf 103365233893414) (lf 16980353243) (lf 16980353243)) (node (lf 17249067261) (lf 1153025968278323222) (lf 17249067261) (lf 17249067261))) (node (node (lf 14832607387) (lf 1035947767908483077) (lf 14832607387) (lf 14832607387)) (node (lf 175926021652528) (lf 1144026463994544204) (lf 175926021652528) (lf 175926021652528)) (node (lf 16175145191) (lf 140754334285892) (lf 16175145191) (lf 16175145191)) (node (lf 3522871) (lf 8560181050895361425440) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3391859) (lf 1153040263674527792) (lf 1237127)) (node (lf 7046766631) (lf 1144027565653999694) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 9298239996915272777818) (lf 13758980235) (lf 13758980235)) (node (lf 1153054011731837104) (lf 5903633721598635327502) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 927828394254614662) (lf 125351036895237) (lf 140750642462788) (lf 927828394254614662)) (node (lf 925745) (lf 9371972909123995729972) (lf 925745) (lf 925745)) (node (lf 52232775721043) (lf 1022425977131155478) (lf 52232775721043) (lf 52232775721043)) (node (lf 16443580633) (lf 846777894947979284) (lf 16443580633) (lf 16443580633))) (node (node (lf 2214797333) (lf 1144026463994478597) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 927843783457488954) (lf 12416622745) (lf 12416622745)) (node (lf 193520355442720) (lf 138001327194160) (lf 193520355442720) (lf 193520355442720)) (node (lf 3227913) (lf 990888685379911706) (lf 3227913) (lf 3227913))) (node (node (lf 990895282853150860) (lf 1135033558256893957) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 55530505150531) (lf 8855473095452583051340) (lf 55530505150531) (lf 55530505150531)) (node (lf 909387) (lf 16846127198) (lf 909387) (lf 909387)) (node (lf 3457347) (lf 8560118002699601379364) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1187973) (lf 3359103) (lf 891813887597920312) (lf 1187973)) (node (lf 15637881001) (lf 1144034162723766362) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 1022399588180606988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 1153012773601722382) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 918836587625283642) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 112155823800374) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 1022408385615937568) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007707) (lf 140752253517844) (lf 1007707) (lf 1007707))) (node (node (lf 7969822190145161576596) (lf 1144027563506122757) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 8855401027962940342330) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076771388835266596) (lf 138001461510206) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 6789149504627947126816) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 1144052852273938439) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 8412697195586731589710) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859755) (lf 6493920523659648335884) (lf 1859755) (lf 1859755)) (node (lf 3490125) (lf 846777896155938854) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 7231952435987167510576) (lf 1335429)) (node (lf 10773348921001831055364) (lf 138549069316150) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 1144034160575987796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2072813) (lf 6494001588452941152268) (lf 2072813) (lf 2072813))) (node (node (lf 11476770955) (lf 138549069389948) (lf 120960776110168) (lf 11476770955)) (node (lf 12685025421) (lf 8486340042399976734772) (lf 12685025421) (lf 12685025421)) (node (lf 925773) (lf 124807187382286) (lf 925773) (lf 925773)) (node (lf 2072821) (lf 1153030365788028942) (lf 2072821) (lf 2072821))) (node (node (lf 46732801122323) (lf 1144016568389681157) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025301) (lf 1026938369496236086) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844702937114) (lf 140752723378208) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529118) (lf 1153018271696814102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073868947) (lf 139646433132551) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341879) (lf 8043708269816829296716) (lf 8523341879) (lf 8523341879)) (node (lf 9076843046387410583718) (lf 1022424880303865918) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227943) (lf 120958896832544) (lf 3227943) (lf 3227943)))) (node (node (node (lf 303109) (lf 3342697) (lf 990896383437815856) (lf 303109)) (node (lf 6912663591) (lf 1026932875830526028) (lf 6912663591) (lf 6912663591)) (node (lf 15638012101) (lf 8855473100950141190230) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 855760901323079692) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187981) (lf 1080962875676033076) (lf 972881979425620030) (lf 1187981)) (node (lf 7449485351) (lf 981883680853753908) (lf 7449485351) (lf 7449485351)) (node (lf 981902380672499858) (lf 124809334915092) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114783975) (lf 990879888884105236) (lf 17114783975) (lf 17114783975))) (node (node (lf 118208171548823) (lf 981896878013235276) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 1135039055815114806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376087631) (lf 1022424878693253158) (lf 6376087631) (lf 6376087631)) (node (lf 141304291885296) (lf 891795195900248086) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12684894349) (lf 1144034161046044762) (lf 12684894349) (lf 12684894349)) (node (lf 175925618933792) (lf 8855401037858544992332) (lf 175925618933792) (lf 175925618933792)) (node (lf 15638257833) (lf 124807858077766) (lf 15638257833) (lf 15638257833)) (node (lf 3359035) (lf 1044956070567280672) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204805) (lf 3539315) (lf 855787295641944120) (lf 204805)) (node (lf 3825606697) (lf 126454441230420) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 9371981942711529554020) (lf 14698504387) (lf 14698504387)) (node (lf 958563) (lf 1153006176531857422) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 126452763508790) (lf 1044943972181196870) (lf 3288473615)) (node (lf 131953274978448) (lf 9372026952319524274228) (lf 131953274978448) (lf 131953274978448)) (node (lf 48934106488855) (lf 137998776385558) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248886969) (lf 855787293226024980) (lf 17248886969) (lf 17248886969))) (node (node (lf 5972959257) (lf 113258623828046) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957909018) (lf 8486430117691059191866) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 811043) (lf 103366441852984) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 990896381961420826) (lf 3178765) (lf 3178765))) (node (node (lf 88521357582479) (lf 1144040758115811430) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926090784102505085681668) (lf 9372026965513663807564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 614443) (lf 17181925596) (lf 614443) (lf 614443)) (node (lf 3260741) (lf 855774095462613028) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253521) (lf 3473791) (lf 140752253812792) (lf 1253521)) (node (lf 483371) (lf 1080990365010231398) (lf 483371) (lf 483371)) (node (lf 6375989319) (lf 103363489062924) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 1153018271159943182) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 102263641767994) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 1035940071326974006) (lf 31339638579221) (lf 31339638579221)) (node (lf 972895731106496662) (lf 103364831240224) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056411) (lf 6125039690877872898070) (lf 2056411) (lf 2056411))) (node (node (lf 1270046982567772170) (lf 119852807913477) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16980091067) (lf 8486484160886587736122) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229092) (lf 124807858847814) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326229) (lf 6789194540624220913696) (lf 3326229) (lf 3326229))) (node (node (lf 10805829777) (lf 918833290633904180) (lf 10805829777) (lf 10805829777)) (node (lf 98531217785703672605851654) (lf 9371927887421373104206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023323630321834) (lf 5903633720499123699724) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3260753) (lf 855787294433984550) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 990896382766727206) (lf 90119)) (node (lf 11208532131) (lf 1135006072748081204) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 9298194954321929224270) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501029) (lf 6493947545257412608012) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646761) (lf 126452897726469) (lf 972881985733853246) (lf 1646761)) (node (lf 12550758563) (lf 837768490630168628) (lf 12550758563) (lf 12550758563)) (node (lf 131405532684431) (lf 1022425976460066828) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056371) (lf 120958896685070) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 1026922978548154426) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 981897974504865846) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777753) (lf 1130511269347491872) (lf 1777753) (lf 1777753)) (node (lf 208915598884972) (lf 8560009908611962896406) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14698143899) (lf 125353251864660) (lf 14698143899) (lf 14698143899)) (node (lf 2072765) (lf 8855464078357723643962) (lf 2072765) (lf 2072765)) (node (lf 57731273252903) (lf 15235514556) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326231) (lf 792721501656055840) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3424613) (lf 8560118009296671146032) (lf 1597575)) (node (lf 15369281699) (lf 963872585442574394) (lf 15369281699) (lf 15369281699)) (node (lf 7047028807) (lf 1135033558256894036) (lf 7047028807) (lf 7047028807)) (node (lf 925807) (lf 792710506539778060) (lf 925807) (lf 925807))) (node (node (lf 11476885643) (lf 918833285130780679) (lf 17181671612) (lf 11476885643)) (node (lf 15906152589) (lf 918833285667848244) (lf 15906152589) (lf 15906152589)) (node (lf 5839167571) (lf 137998239514638) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 140752253468686) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182981059645284720644) (lf 927853682350473292) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857884217955877012) (lf 1026940568519524406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020867820241098) (lf 124807187562532) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304358953151) (lf 855787293360242710) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12684894363) (lf 1035945571099918422) (lf 12684894363) (lf 12684894363)) (node (lf 139650796044446) (lf 9371873843126332932172) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454227529) (lf 1022425980218163268) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375413) (lf 990896382364074016) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3285391) (lf 1153029268558086192) (lf 1613957)) (node (lf 1035920284480454790) (lf 113260301549646) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 9372081014206750490710) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488510992432) (lf 972854491634925580) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 87420906365067) (lf 102263507337270) (lf 990900782826569796) (lf 87420906365067)) (node (lf 11142328850567661961254) (lf 8043744285419708792884) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 64327135043605) (lf 140752723279892) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001657) (lf 990882087907393556) (lf 17249001657) (lf 17249001657))) (node (node (lf 963857191877664902) (lf 1080976068271767557) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825655861) (lf 7896125300132025040954) (lf 3825655861) (lf 3825655861)) (node (lf 52232909938767) (lf 137999850127398) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326211) (lf 140747555454998) (lf 3326211) (lf 3326211))) (node (node (lf 14832607381) (lf 1080989263955099748) (lf 14832607381) (lf 14832607381)) (node (lf 13624713411) (lf 8855419052257054507084) (lf 13624713411) (lf 13624713411)) (node (lf 16175145129) (lf 138003475005528) (lf 16175145129) (lf 16175145129)) (node (lf 3522875) (lf 8560036937906308562980) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598041) (lf 3375485) (lf 7231979461982978293816) (lf 598041)) (node (lf 12416524455) (lf 1080981568917209174) (lf 12416524455) (lf 12416524455)) (node (lf 12249124496039062568972) (lf 9372026979807314968678) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974899) (lf 990879888481452046) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 138547391594550) (lf 140752254074968) (lf 3288604689)) (node (lf 3557187603) (lf 981886979388424246) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151126) (lf 124807187480602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153056760913395896) (lf 990896381558767636) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14563877015) (lf 1026933973798649934) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648939) (lf 1026922976333430842) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 138003474743352) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 140752253567002) (lf 3326221) (lf 3326221))) (node (node (lf 105014032031887) (lf 1135039055815114759) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840344261) (lf 1144027563506171982) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941707) (lf 140753059471464) (lf 1941707) (lf 1941707)) (node (lf 3227975) (lf 6789194543922755797030) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 972868785286086694) (lf 155659)) (node (lf 12013854883) (lf 113260301500470) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 1080981565829988436) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980517101) (lf 6125039685380314759180) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812045835) (lf 10603642887) (lf 140750240579646) (lf 1812045835)) (node (lf 11879669901) (lf 1135006070465806388) (lf 11879669901) (lf 11879669901)) (node (lf 130855776895118) (lf 124803965763596) (lf 130855776895118) (lf 130855776895118)) (node (lf 9224480056518695862450) (lf 990896381156114446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 1080966174076698682) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 1144027563506122806) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691760790363645214744) (lf 1130522264463933472) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304224653501) (lf 7305658333195195957270) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111115) (lf 131948912214021) (lf 14698111115) (lf 14698111115)) (node (lf 8523341883) (lf 9298194943326812946490) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 16845865054) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277083) (lf 7969822190140798730272) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3408231) (lf 891816092124102704) (lf 1335443)) (node (lf 15369412773) (lf 1080966175754420282) (lf 15369412773) (lf 15369412773)) (node (lf 729161) (lf 1144052852273938516) (lf 729161) (lf 729161)) (node (lf 8523735119) (lf 1153022669072302092) (lf 8523735119) (lf 8523735119))) (node (node (lf 1206973497100812292) (lf 981883683739484212) (lf 990899682912272446) (lf 1206973497100812292)) (node (lf 1062946280492531852) (lf 8486421107193269551156) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 6107586627) (lf 1130491477332590612) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 5903633724897170210836) (lf 8523800631) (lf 8523800631))) (node (node (lf 810731505810817156) (lf 112159112200268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930791) (lf 1144034160575987766) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020317460381850) (lf 1044959919126413348) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153061709118619838) (lf 103364160110614) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14832328853) (lf 1135024762902249558) (lf 14832328853) (lf 14832328853)) (node (lf 4228325409) (lf 1035940071327039564) (lf 4228325409) (lf 4228325409)) (node (lf 13282160193960214593576) (lf 138001863393348) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3408183) (lf 990899680899006496) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3457393) (lf 990910677089189936) (lf 319495)) (node (lf 2751782949) (lf 1035941174596911182) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 9371972930014716657754) (lf 13893214411) (lf 13893214411)) (node (lf 1153054011731837160) (lf 140746884366348) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600770206283894702214) (lf 113258757996598) (lf 8560262135479863541828) (lf 7600770206283894702214)) (node (lf 1450033) (lf 8855419039062914973748) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 1022418280549646358) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248985321) (lf 990888684977258516) (lf 17248985321) (lf 17248985321))) (node (node (lf 2214797335) (lf 1135019264605519877) (lf 2214797335) (lf 2214797335)) (node (lf 3825639449) (lf 8855355991966666555450) (lf 3825639449) (lf 3825639449)) (node (lf 778329) (lf 103365904982064) (lf 778329) (lf 778329)) (node (lf 3383707) (lf 1153009475872096282) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853200020) (lf 1144039658738401380) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14161633475) (lf 8855464088253328293964) (lf 14161633475) (lf 14161633475)) (node (lf 893003) (lf 140752723837016) (lf 893003) (lf 893003)) (node (lf 3473729) (lf 8560081973902582349860) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1253511) (lf 3473789) (lf 8560145035292481929272) (lf 1253511)) (node (lf 15637749925) (lf 1035947771666677850) (lf 15637749925) (lf 15637749925)) (node (lf 990904631520952460) (lf 124807724097604) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111830139851395718072385586) (lf 7305658328797149446158) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 918836583665713157) (lf 17181671518) (lf 10805715087)) (node (lf 12550840499) (lf 1135009369000722486) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 137999044821018) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 972858889681436692) (lf 2056315) (lf 2056315))) (node (node (lf 12416458905) (lf 1080977169327194190) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 1144016568389894202) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280644) (lf 140754334187576) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260687) (lf 990882088712699936) (lf 3260687) (lf 3260687))) (node (node (lf 855771900802187406) (lf 1144046255808168048) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1026932878448541828) (lf 8855401038958056620110) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958091) (lf 1152999579327774732) (lf 1958091) (lf 1958091)) (node (lf 3375437) (lf 792724800190939174) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 140748629196838) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 125354929586230) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 1035947767908483156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 990879888347234316) (lf 15906676941) (lf 15906676941))) (node (node (lf 5033385995) (lf 117658348478550) (lf 120959568150598) (lf 5033385995)) (node (lf 12685025445) (lf 837768492375031860) (lf 12685025445) (lf 12685025445)) (node (lf 7583948877) (lf 1022405085873045518) (lf 7583948877) (lf 7583948877)) (node (lf 7852564565) (lf 882783598598979598) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161240211) (lf 1135009369605242938) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 131948912214070) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 137999447474208) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 7010555464011580047382) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 102815008776331) (lf 138547525812308) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341815) (lf 9372080998813587701818) (lf 4228341815) (lf 4228341815)) (node (lf 135805189808295) (lf 17181728956) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227941) (lf 1153022670414479392) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3178857) (lf 1044938479454978096) (lf 1089541)) (node (lf 56628540153895) (lf 112160789921868) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 8855464093750886432854) (lf 14564270279) (lf 14564270279)) (node (lf 17114734831) (lf 140750105968652) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155211) (lf 1035926877187244037) (lf 891817186132803646) (lf 1155211)) (node (lf 3288686631) (lf 8855364995867386429492) (lf 3288686631) (lf 3288686631)) (node (lf 14430134419) (lf 124807187431444) (lf 14430134419) (lf 14430134419)) (node (lf 2089207) (lf 6493974571253223391252) (lf 2089207) (lf 2089207))) (node (node (lf 10256777027746147745798) (lf 963882476215304199) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 30239992635415) (lf 1144039658134208566) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353229) (lf 124807187578918) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002353) (lf 990899680227917846) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10805747853) (lf 1035947770123173978) (lf 10805747853) (lf 10805747853)) (node (lf 175926021652512) (lf 8043744298613848326220) (lf 175926021652512) (lf 175926021652512)) (node (lf 132506789404873) (lf 1022435875957178438) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178809) (lf 990910676015448096) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1368199) (lf 3424627) (lf 120958090985520) (lf 1368199)) (node (lf 3288670245) (lf 117658348077140) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 9372026973210245202010) (lf 13893198019) (lf 13893198019)) (node (lf 1153054011731804336) (lf 6124994650483552600078) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1187857) (lf 125353251864630) (lf 972886377472131142) (lf 1187857)) (node (lf 7583703081) (lf 9298194940028278063156) (lf 7583703081) (lf 7583703081)) (node (lf 52232775721031) (lf 1022435872735952918) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443580601) (lf 7010591491709087449108) (lf 16443580601) (lf 16443580601))) (node (node (lf 3825410069) (lf 1144026464464650316) (lf 3825410069) (lf 3825410069)) (node (lf 101716906541208) (lf 7896134307331279798330) (lf 101716906541208) (lf 101716906541208)) (node (lf 827491) (lf 1022424879364341808) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 1153018271965249562) (lf 3260681) (lf 3260681))) (node (node (lf 88521357615255) (lf 1135033558861054054) (lf 88521357615255) (lf 88521357615255)) (node (lf 55531042021443) (lf 9298194953222417596492) (lf 55531042021443) (lf 55531042021443)) (node (lf 909355) (lf 127558584336488) (lf 909355) (lf 909355)) (node (lf 3178821) (lf 855787294299766820) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253509) (lf 3383707) (lf 990910677626060856) (lf 1253509)) (node (lf 8560118009301034123428) (lf 1080989265498603620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062970472097415308) (lf 1022405085738827788) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007251) (lf 6789194530728616263694) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 927843786745823290) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 963882476215304246) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1022413883174158368) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007675) (lf 1044916484390502420) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 1144027563976278094) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 9298122885732774887482) (lf 12685107381) (lf 12685107381)) (node (lf 134705812644037) (lf 107764756799556) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227925) (lf 7305658338692754096160) (lf 3227925) (lf 3227925))) (node (node (lf 270361) (lf 1144052852877934716) (lf 270361) (lf 270361)) (node (lf 56630687899719) (lf 8486484171881704013902) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056395) (lf 7231790286609372577804) (lf 2056395) (lf 2056395)) (node (lf 3178833) (lf 7010591501604692099110) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 7305739412282139934768) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 139648580960310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 1080989262411497556) (lf 1646665) (lf 1646665)) (node (lf 1941709) (lf 6789194529629104635916) (lf 1941709) (lf 1941709))) (node (node (lf 13624254603) (lf 98964972421172) (lf 118759873036376) (lf 13624254603)) (node (lf 15906349233) (lf 8855274923874838855732) (lf 15906349233) (lf 15906349233)) (node (lf 925769) (lf 138001326915598) (lf 925769) (lf 925769)) (node (lf 2007269) (lf 972855591146553358) (lf 2007269) (lf 2007269))) (node (node (lf 46732801155093) (lf 1144016568860000314) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 1035945568885194806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696388194831515674) (lf 140754333990944) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 846777895082197014) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120409073868939) (lf 139647037456468) (lf 120409073868939) (lf 120409073868939)) (node (lf 140200551866527) (lf 8412643151291691417676) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870067985174806694) (lf 138003474792510) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359023) (lf 103364831199264) (lf 3359023) (lf 3359023)))) (node (node (node (lf 565253) (lf 3359083) (lf 855780692532379696) (lf 565253)) (node (lf 88859811120682653817520134) (lf 1035940075085283404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 9298194958719975735382) (lf 15638143177) (lf 15638143177)) (node (lf 17114718415) (lf 1153025967607234572) (lf 17114718415) (lf 17114718415))) (node (node (lf 13758505101) (lf 1135006071070359604) (lf 1153040264614051902) (lf 13758505101)) (node (lf 4228259855) (lf 1026919677798547508) (lf 4228259855) (lf 4228259855)) (node (lf 48933972369429) (lf 138003474448404) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783959) (lf 720657310548230164) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532435) (lf 1026932871938015237) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 1144046255204073526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604059) (lf 1022425978204897318) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 8560262110191096102934) (lf 3162371) (lf 3162371))) (node (node (lf 14832377997) (lf 1144034161180262490) (lf 14832377997) (lf 14832377997)) (node (lf 1597507) (lf 9298122895628379537484) (lf 1597507) (lf 1597507)) (node (lf 16175145189) (lf 138001997611078) (lf 16175145189) (lf 16175145189)) (node (lf 3391803) (lf 140752253616160) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204817) (lf 3252619) (lf 972880885953790008) (lf 204817)) (node (lf 7046832169) (lf 131951999451220) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 9298240002412830916708) (lf 14698504331) (lf 14698504331)) (node (lf 958547) (lf 6493974567954688507918) (lf 958547) (lf 958547))) (node (node (lf 139279) (lf 126452897726518) (lf 140750776680518) (lf 139279)) (node (lf 1466419) (lf 9372080995515052818484) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 140754333909014) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248755897) (lf 972880883537870868) (lf 17248755897) (lf 17248755897))) (node (node (lf 5973155865) (lf 113258758045774) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957843482) (lf 8855364999165921312826) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876195) (lf 124807187726392) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 855768597904474138) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282391) (lf 1144040757645852679) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681079912863791333380) (lf 9372081008709192351820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176133264657432618) (lf 127558583386206) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3293509) (lf 972867685774458916) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384593) (lf 3506559) (lf 1044936275599802424) (lf 1384593)) (node (lf 3959775243) (lf 1135033560538775654) (lf 3959775243) (lf 3959775243)) (node (lf 5302181903) (lf 124807187365900) (lf 5302181903) (lf 5302181903)) (node (lf 2023635) (lf 990893082621181966) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 963872583764852794) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 1080976068271767606) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108004270019068054) (lf 124807187529760) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056379) (lf 6493974572352735019030) (lf 2056379) (lf 2056379))) (node (node (lf 1270064574753816586) (lf 119855693643860) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 16980091067) (lf 8855419042361449857082) (lf 16980091067) (lf 16980091067)) (node (lf 9003056068993060733092) (lf 118759873077336) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162391) (lf 846773497706709024) (lf 3162391) (lf 3162391))) (node (node (lf 88521290481808) (lf 927840489888661556) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 8855464089352839921742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 6493929530858903093260) (lf 1941613) (lf 1941613)) (node (lf 3375445) (lf 120958896881702) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 855775194974240806) (lf 155655)) (node (lf 11476967587) (lf 1144013272002838580) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 9298239990318203011150) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 693631314737446924) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 98966650789940) (lf 120959031279678) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 918833285130797108) (lf 12550758539) (lf 12550758539)) (node (lf 130855776895174) (lf 1022435872064864268) (lf 130855776895174) (lf 130855776895174)) (node (lf 1859795) (lf 103363623239694) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1026922978682372154) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1026933971449659446) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5973401685) (lf 1022425977802244128) (lf 5973401685) (lf 5973401685)) (node (lf 1711436586065756268) (lf 1153009475603660822) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550627475) (lf 125351037140999) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 9298185936127558189114) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 16846127292) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162395) (lf 8560081971703559094304) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3457381) (lf 1153022671488221232) (lf 1204363)) (node (lf 125906229436579) (lf 981886983952089146) (lf 125906229436579) (lf 125906229436579)) (node (lf 598085) (lf 1144040757645852756) (lf 598085) (lf 598085)) (node (lf 8523735143) (lf 1153018271025725452) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624369291) (lf 918833289090400308) (lf 127555966140510) (lf 13624369291)) (node (lf 15906349197) (lf 7896125296833490157620) (lf 15906349197) (lf 15906349197)) (node (lf 6107603027) (lf 140752723230734) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 1044913185855619086) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 927853678659469319) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 1035947767908483126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126020867820241050) (lf 1022424878559035428) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304358887615) (lf 891816090379272214) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14832378011) (lf 1080981567239487574) (lf 14832378011) (lf 14832378011)) (node (lf 17047216286) (lf 963882476215369804) (lf 17047216286) (lf 17047216286)) (node (lf 62129454227497) (lf 1022435875822960708) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424565) (lf 855771896439357472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3375473) (lf 990900781484392496) (lf 1105927)) (node (lf 126455112851590) (lf 963883580558852174) (lf 126455112851590) (lf 126455112851590)) (node (lf 6107553867) (lf 8486529214475047567450) (lf 6107553867) (lf 6107553867)) (node (lf 141303419363505) (lf 120955675066380) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113810124972175) (lf 102263641554998) (lf 891820484667686980) (lf 113810124972175)) (node (lf 11142328850567661961230) (lf 9298122882434240004148) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 12544308436063486623812) (lf 1022405086409916438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577798361) (lf 6789194534027151147028) (lf 16577798361) (lf 16577798361))) (node (node (lf 963857191810515078) (lf 1080976069681348684) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772813353) (lf 8043699252721969889338) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451415) (lf 1044959919260631078) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 6493974574551758274586) (lf 3416479) (lf 3416479))) (node (node (lf 14832607373) (lf 1135032459349426276) (lf 14832607373) (lf 14832607373)) (node (lf 14161584323) (lf 9298140910026889052236) (lf 14161584323) (lf 14161584323)) (node (lf 8855486620552901755048) (lf 124809066037336) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3350935) (lf 6789194542823244169252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014184452) (lf 3391869) (lf 7969849224932702535736) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 1135024764445753430) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849541) (lf 9372081023002843512934) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 1153009475066789902) (lf 811091) (lf 811091))) (node (node (lf 270353) (lf 138547525812278) (lf 1044953867785846872) (lf 270353)) (node (lf 3959873587) (lf 1026922976333217846) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 1022424877887946778) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1108019664322756792) (lf 855765299369590804) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10805780629) (lf 1035941170838618117) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 1035930175722389562) (lf 105015911276699) (lf 105015911276699)) (node (lf 59930430971973) (lf 138001058086968) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162383) (lf 140747823890458) (lf 3162383) (lf 3162383))) (node (node (lf 105014031999119) (lf 1135039056553410672) (lf 105014031999119) (lf 105014031999119)) (node (lf 918844288368394372) (lf 8043744299713359953998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941675) (lf 5903597691702104670220) (lf 1941675) (lf 1941675)) (node (lf 3260743) (lf 846773498109362214) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 8560262118987189125158) (lf 286731)) (node (lf 12013887651) (lf 10603888694) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 1135024762163740756) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177933) (lf 6493974566855176880140) (lf 16175177933) (lf 16175177933))) (node (node (lf 2885787659) (lf 113260301500421) (lf 120959433932868) (lf 2885787659)) (node (lf 12684976293) (lf 1144013269854765108) (lf 12684976293) (lf 12684976293)) (node (lf 130855776862350) (lf 137998105296908) (lf 130855776862350) (lf 130855776862350)) (node (lf 8389566565) (lf 855762000834707470) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 1080966172666970119) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 117653516222518) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 124809335013408) (lf 14564384969) (lf 14564384969)) (node (lf 141304224522429) (lf 747680007824130070) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698373275) (lf 131950321729620) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 9371981919621785370682) (lf 516151) (lf 516151)) (node (lf 135805324288199) (lf 127555966140515) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359011) (lf 990893083829141536) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1597587) (lf 3424615) (lf 972880885416919088) (lf 1597587)) (node (lf 8412526037914533249156) (lf 1135009371282964538) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 860233) (lf 8855419057754612645974) (lf 860233) (lf 860233)) (node (lf 1040495) (lf 855787292689154060) (lf 1040495) (lf 1040495))) (node (node (lf 9887797105876965343236) (lf 1026919680013271092) (lf 882809986878046270) (lf 9887797105876965343236)) (node (lf 1062952877965000844) (lf 8855355988668131672116) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 6107586579) (lf 1022407285298987028) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 6789077440436839301140) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 112155823800327) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 1035953265466703926) (lf 34638441930775) (lf 34638441930775)) (node (lf 139103053766861) (lf 140752723410980) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153061709118554302) (lf 140750106050582) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12684845197) (lf 1144031962157006934) (lf 12684845197) (lf 12684845197)) (node (lf 4228259873) (lf 1080976068271833164) (lf 4228259873) (lf 4228259873)) (node (lf 132506789404901) (lf 1044959921273897028) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424567) (lf 8560172043696106668064) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3482023) (lf 972874282844225584) (lf 581639)) (node (lf 3288670247) (lf 1080977170870698062) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 8855473103149164445786) (lf 13758980291) (lf 13758980291)) (node (lf 9445818464107210014896) (lf 666610816484802574) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 927820697673220230) (lf 9060384822) (lf 120959433162820) (lf 927820697673220230)) (node (lf 401449) (lf 9298140896832749518900) (lf 401449) (lf 401449)) (node (lf 12544308436063486509076) (lf 103364160151574) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17248985305) (lf 792714904586289172) (lf 17248985305) (lf 17248985305))) (node (node (lf 3825410071) (lf 1135019265209892940) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 9298077849736501100602) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778273) (lf 124807187660848) (lf 778273) (lf 778273)) (node (lf 3178761) (lf 6789194537325686030362) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853200012) (lf 1080990361923141637) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8338874188302428700867) (lf 9298185946023162839116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 140754334449752) (lf 892971) (lf 892971)) (node (lf 3522881) (lf 1153018272636338212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1384583) (lf 3506557) (lf 1153025970560024632) (lf 1384583)) (node (lf 12416589993) (lf 1080983767940464730) (lf 12416589993) (lf 12416589993)) (node (lf 1062962225558880396) (lf 124809066274904) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 990883187016384526) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 918836587491065914) (lf 140753059414120) (lf 11879456911)) (node (lf 12148170915) (lf 1144016568389681206) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 140752723329050) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024123) (lf 8560262109091584475156) (lf 1024123) (lf 1024123))) (node (node (lf 14563942553) (lf 1135020364721520718) (lf 14563942553) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 8043744288718243676218) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280612) (lf 104466221916222) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326223) (lf 738678306127511584) (lf 3326223) (lf 3326223))) (node (node (lf 855771900802154638) (lf 1144052852273938437) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1026932878649892996) (lf 9298122896727891165262) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958059) (lf 5903624713299868942348) (lf 1958059) (lf 1958059)) (node (lf 3440973) (lf 8560081975002093977638) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 846777896827027504) (lf 1138821)) (node (lf 55528894308389) (lf 126454441230390) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 1080983764853276756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941733) (lf 1153009474932572172) (lf 1941733) (lf 1941733))) (node (node (lf 9597722763) (lf 131951999623280) (lf 108864268386374) (lf 9597722763)) (node (lf 11879620749) (lf 8043618184630142189620) (lf 11879620749) (lf 11879620749)) (node (lf 647241) (lf 1130491476929937422) (lf 647241) (lf 647241)) (node (lf 7852564533) (lf 1153029266276384782) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 1135009369000722439) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 138546787287094) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844703002698) (lf 1044959918857977888) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9335178535360133824700) (lf 990888685111476246) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 120407194820747) (lf 139646433132549) (lf 120407194820747) (lf 120407194820747)) (node (lf 69823216705591) (lf 927853679062138956) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 17181409403) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260709) (lf 855787294031331360) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3211625) (lf 140750106263600) (lf 106501)) (node (lf 3691307043) (lf 963882481047224396) (lf 3691307043) (lf 3691307043)) (node (lf 15638012103) (lf 9298185951520720978006) (lf 15638012103) (lf 15638012103)) (node (lf 16175194319) (lf 7969849200743446724620) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758472331) (lf 1035926879268028468) (lf 1153030369009254462) (lf 13758472331)) (node (lf 4228259879) (lf 9298086853637220974644) (lf 4228259879) (lf 4228259879)) (node (lf 14698569923) (lf 1022424877485293588) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 6789122476433113088020) (lf 2023655) (lf 2023655))) (node (node (lf 84023517546404981246148614) (lf 963882479503720524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 1080990361923141686) (lf 34638307581975) (lf 34638307581975)) (node (lf 138553297944780) (lf 1022421580158320678) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249067249) (lf 882787996645490710) (lf 17249067249) (lf 17249067249))) (node (node (lf 12684894357) (lf 1080983766396960858) (lf 12684894357) (lf 12684894357)) (node (lf 175926021586976) (lf 8412679180088710447180) (lf 175926021586976) (lf 175926021586976)) (node (lf 132506789404841) (lf 124809335324742) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 1153040262600785952) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1630343) (lf 3473779) (lf 140752253747248) (lf 1630343)) (node (lf 3825541157) (lf 119857371365460) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 9372081016405773746266) (lf 14698537163) (lf 14698537163)) (node (lf 1153054011597586608) (lf 675618015739559950) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1140973581) (lf 125351036895239) (lf 120959567380550) (lf 1140973581)) (node (lf 16174686377) (lf 9371981916323250487348) (lf 16174686377) (lf 16174686377)) (node (lf 65427317923927) (lf 124809334931478) (lf 65427317923927) (lf 65427317923927)) (node (lf 16443449529) (lf 990893083023835156) (lf 16443449529) (lf 16443449529))) (node (node (lf 5972893717) (lf 1144026463994478599) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 8043708259921224646714) (lf 1531963) (lf 1531963)) (node (lf 843875) (lf 124809335144496) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 855787293628678170) (lf 3293449) (lf 3293449))) (node (node (lf 88521357615247) (lf 1135033558995271782) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042054213) (lf 9371981929517390020684) (lf 55531042054213) (lf 55531042054213)) (node (lf 811083) (lf 138004280344680) (lf 811083) (lf 811083)) (node (lf 3195205) (lf 140750106165284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384581) (lf 3408255) (lf 120958627856440) (lf 1384581)) (node (lf 1400875) (lf 1135032461027147876) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1130491476795719692) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 846773496498749454) (lf 2007219) (lf 2007219))) (node (node (lf 792721505079378060) (lf 927843786880041018) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 837768498751226002) (lf 981896874993221686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804116066455) (lf 1022418281220735008) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 140747421237268) (lf 2072827) (lf 2072827))) (node (node (lf 50031738707987) (lf 1144027564110495822) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100906021045) (lf 9371909862027747311674) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474179749) (lf 124807724630084) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 747685505382268960) (lf 3277077) (lf 3277077))) (node (node (lf 270353) (lf 98966650142772) (lf 270353) (lf 270353)) (node (lf 56630687948871) (lf 8855419053356566134862) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056363) (lf 990873291277369356) (lf 2056363) (lf 2056363)) (node (lf 3211601) (lf 828753597209968678) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 7969822198936891752496) (lf 1138823)) (node (lf 10773348927598900822020) (lf 918836589168787514) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4899528773) (lf 1135032458745249876) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 846773496364531724) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 98965106638900) (lf 140751985410136) (lf 10403045515)) (node (lf 15906250893) (lf 9297996781644673400884) (lf 15906250893) (lf 15906250893)) (node (lf 925713) (lf 1022424877082640398) (lf 925713) (lf 925713)) (node (lf 2007221) (lf 1153040261392826382) (lf 2007221) (lf 2007221))) (node (node (lf 10182836929063844724740) (lf 1144016568389681159) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 1080981565829988406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439179) (lf 1022408385884373028) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093884496544902398014) (lf 990893083158052886) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8043618172539877081226) (lf 981902375571374166) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819316894) (lf 8486430127586663841868) (lf 12819316894) (lf 12819316894)) (node (lf 1908841) (lf 124807321206846) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 1044938478381236256) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1155205) (lf 3391851) (lf 1153025970023153712) (lf 1155205)) (node (lf 127004935774371) (lf 1080976071359070284) (lf 127004935774371) (lf 127004935774371)) (node (lf 1044953874296258756) (lf 9371981935014948159574) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1144046262788341966) (lf 990899679556829196) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1679501) (lf 1144013269854748677) (lf 120959030509630) (lf 1679501)) (node (lf 4228177935) (lf 1080962874132299828) (lf 4228177935) (lf 4228177935)) (node (lf 46734814781461) (lf 124804502634516) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 8560009907512451268628) (lf 16577781975) (lf 16577781975))) (node (node (lf 711652314142883974) (lf 1026932874152804428) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407757334) (lf 1144052852273938486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054863) (lf 1022435873809694758) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 120956346155030) (lf 3195139) (lf 3195139))) (node (node (lf 14832607393) (lf 1035953265466703877) (lf 14832607393) (lf 14832607393)) (node (lf 4765294659) (lf 9371909871923351961676) (lf 4765294659) (lf 4765294659)) (node (lf 15638241481) (lf 1044959921408114758) (lf 15638241481) (lf 15638241481)) (node (lf 3440955) (lf 140748226543648) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335889) (lf 3449251) (lf 103366441812024) (lf 335889)) (node (lf 7046897705) (lf 138549069316180) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 9372026978707803340900) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 6789122473134578204686) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 131950321729590) (lf 1153049061244076102) (lf 2214731789)) (node (lf 3691421747) (lf 918836583665713206) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 1022405086678351898) (lf 65426780905495) (lf 65426780905495)) (node (lf 15638143161) (lf 120958896734228) (lf 15638143161) (lf 15638143161))) (node (node (lf 10268893333) (lf 963883579015348302) (lf 10268893333) (lf 10268893333)) (node (lf 11585104749883086422042) (lf 9298086856935755857978) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892579) (lf 1022421581366280248) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 1153025968546758682) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282383) (lf 1144040758250029158) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115941660810297348) (lf 981897974504915022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958125) (lf 138004279394398) (lf 1958125) (lf 1958125)) (node (lf 3342661) (lf 1044956070835716132) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646737) (lf 3539327) (lf 140749837156408) (lf 1646737)) (node (lf 1400995) (lf 1135039058096914544) (lf 1400995) (lf 1400995)) (node (lf 6375989263) (lf 138001326899212) (lf 6375989263) (lf 6375989263)) (node (lf 2023603) (lf 828740403070435342) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 963872583899070522) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 1135019264605519926) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 138001327063072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065756268) (lf 6789122477532624715798) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671579283) (lf 119852807913479) (lf 10671579283) (lf 10671579283)) (node (lf 1548469) (lf 9298140900131284402234) (lf 1548469) (lf 1548469)) (node (lf 9003074083391570215076) (lf 124809066807384) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211543) (lf 7305703374689027883040) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 98966650388532) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 9298185947122674466894) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194661) (lf 7969669056758351577100) (lf 7584194661) (lf 7584194661)) (node (lf 3424597) (lf 1044938478783889446) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p34514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48cc36f8dcf059a16cc2e183430bea2f2c1f7923708e148d691a8752a46f15440df8d1ca46b21743fc4bcb99261be42fa86fd08de36cc2318bcb16922f441c69101239148ce2fa8045007e11bc6d98c9308c624fa918c5eb0c991e5642e8794a45f27244e68086a45b1a042f586710b7a193c14a857aa4571be437e83a4a4530b640435101a2020eca913c38d1b4548960b880868dff441434885cd0dfd488e25883cb0825482637d85290a4e17b49045221830644361bc910ca43f0bd417991b68f8b1f143e88814a1fb1bd41cb881c901743f440547218de614f4390521d81ea07f2403c85f100d20f631185470d5620f290dc7d10f8948663d89217909e20c290ac18503d5461637a839723091c861c68720a42710442cb521190e61eec907c6f10e3a19941ac520d9036154a905d12110c9482633e8730a40f1bd41c49184a40b12ac29c8516a40721a440d518d8aae4632900c6a90c4e1c6a8ffc5f10d0e14aa8fec5a10c8947ee226846aa3f310ec04351f78dfa43dc1b790f905e60bd48dd478790c21e1a8b9d17300cd43de37e85f9050a0a1c87b47b9902e1ee28fac60f0c9947ce311871a908321042ee51f18c6a1ca28f7c61108ae473a8f6c6bd0e5146e637e868b05e60bd48dc852c8e8f1d1c433519f8de61114304919ea3d71a3c89e51e78c3a479a8f4c28106f2479e05f82aea3cb21d440551e38de21c828f0c62d0e41477e31a872ea3bb0edc43388690f95476e31b9156903b1ab438f47498e9220720a3c10d028d476628384e4a3af1bf41ce87308f3b45f43ce51d581821232280c6fd0332441a27dc5010cfa13ea8e9c62f23a31bc4356839b0e39473e31b85faa39b116422a8032a3971bc437f919723931bc435486270e39162e2ab858aa38f157c31d84110d7e16728e2c44d2345470e30487098d221c2241fc26704c215ea41ec83f0e351d363a6883d0bb947062ee886510ea20f2121c55f0ac6090a409c7491025468637e91a0a37f152437891bd0dfe21943a6880b10e644728dec549088e18b437886590cba1c6c87d8516901b21a440651bb88ba46e622d8032a36f114c2278032a36b1c6c87dd0fb101946ce1bd861b055546c68c88878a35f198c38d51ad8ac2158c01951ab8d56152c38d51a990da1fc642787f0a34f1914433886910910cfe1a5833f029a0ee28d2d0ff108d468e30e9156a3430df438b519f90ee1d1c40688730e9a219437f865d0a2d4676311919b8de21c728ccc55d0c2e455a8cbd17d10e54656378872310ee1d1c3de827b2309464e3d0919190be20ba8c7c27b058946361fb858aa31703cc16d51898e4645e41625187817e0ac28c2c2e706b1460e25284e08e371bc438d518184f60b4c162517f901645f643a88648f47213c3d1517b8de209ec1cc82cb0e4645e63d1884f10f545de082812ca2eb01541205173908a1d528b8c3c308290c9e0218261040a08ba18ec31d0cee0c9a8b7c05504c609028b6c4b10a4d45ae08581090d1945a617683689dbb19fc34584f885f73b7417d905ca2cf459c7bd825f1f0d459e12d825d1f2545960208169010d45462c8843722a1458e2af85930bf5458634f8320a2bf015c1e4844d082545768ab85fb0df6067a8adc26304c20aaa8acc42f084e3eba8abc6fd050217ea8a9c171087a454a8aac44d0bf5454602a9150a2a701541328086a2a309140188416a29f015c21b8086a29b190c7e0514b86aa452634f8324a28f06840d28324a28b06d40dd83248f27218c3c9514184c245028a1c16d03f9450602a8205048944fe02a8263048d000600880050002019c1fc874f0fc321843f0513d8e9a44ee4328706a2730a0415881b106dd44de37b86130d421c4a89ad1350e0e21943a687bb10a20d642ec866ca26b172c2e7866d06b244ce42a885f0f7d44c603d8512a25b129428384e0a253064c0cb8032a21312c437d91090a5a116c20a512190ea1eea87ec875103143ee3a38876a1eb43d42964c65881600ca5e9c34507691f3e53d8c650f9e21943a6880b10e6308c89486f1225a2f4c87d8c4f094e447489090fd180543ee37d853121f544b6894912d220a313c0c290fd0926300a896c4450886313c601818521f91f3e3e78c6318ca1bc48968c22a25f0bb4192512d8d221c0a3e7c69b0f9d44962aa860707b2133c17f85728f9f319453d86f10c361bdc1c291290e2e1f3c406874710ee4492895c6f70c360e1434d8712a1f7061437891290a52149c22b84b121f5448e2ae8578a2171e0442e876aa1fb44a437890fd18761aac88550fda1fa445c62750fda2521bc487e86630a2e174c89151298a7a150c2a08c4f180630ec893c6fb030a4422892c62f22470e4c390512182ea061428c8c4ea1fb1bc438d85d321f94476378862d088e1c6c3318516a1f730ec60186ab0c5a1c6a3e7c6f10a66313c29e90fb22391d2e3a587cea23f43fc40c511d8a6614d46278bd3088a145a88dc7050b9e0d6288cc6fb0962115c29251178df6442288ac877222721a43de511185c20d62887c6f1101620343a6874710ca21dc37f85c90e354436140836ca21718bc38d510988ae441e258852c907f177443b8869107d441637984a70a2d440e1e184330d3a0faa880c7c921ff21d443950fd8a2e43ee2538c22a1f314ac345836ea1ef14ac87ac4b7097200ca879c3c90835) (ReplayFast.packedGroup 6 0xdb637e836c86df1bf41b7457f8aba15fa38bc6f70e2d1c5637b87148e271bdc38947118dee1c42944c6ef25114a1e37792869dd7010c77545798c1615e28ffc6fb23fd090e02a8242a2070114881473d8e7a0052950c0cb01424a7e05185faa53b019c08f87730ea14a6e20b856107961a3294cc68d022e4a4a94bc5f3050e0a143469295896612d401952938be617c405491aca5233f9c80b83311e254a3e7d09063076240da946c6270b114a2e339867b0dc14a2637986f516fd49d634e855d0af61b8c1359274a50f1bcc3788c56a4271ae431b855f0b66484a93ed27d250b015c27d52838ac617cc11782aca5030b64935527fa0fe0ec47df4fad8a8615045f74f6d9f5a15ac7b6527d8d7213ec27e83cb08291bae2a1853d17f11ba6374866f0dd549ee22c80c9015149e60b281630dc949d637086e302e20d52938c637249f113424650b58a2213ea775c06f004608ba727ce4f08fa3baa747ce8f08fa42d2908c63724651eee37787baa40743fc41051eb8aae18ac35891ea90cf480c43351eb8476162289dc6ef242121ce43a88732391400e8c982c493af1a3c30289c98dde44ea4e0c68f12871814380c6ef0e011ef62af92708e573f5c77082ff20c501a602285790dda01a46b6867b0abe250c39587bd1391250e33d91f107411ef61c98da08e3b111c8824241807e010c15840698f7a01142bc86ed1286275c6b6871900d2006c03b839304820e84938871d20112356302868f23951c7631786ef11aa1ab411d871d138221cc30291ea91b70dcc02080430d3e44ba46ac8d50d1e236a4ebd27500d201dc00d824124e201142bc89d713913f0e3599134939301a403b801b0482010c02288e91392276c1d0891d071e155431586b10476400c7e1827b0ad6481c9278588a4eb49e435a872b0082010c93a839d110d49e60208043118249d634f882e92871ef4022857900d2006c03b824124e2250c93a871900ea0be403b835507421a4c1c988db068a41ba93ac07505f201dc1aa9274a4ef1e1c0bd52758d260e4c46d834506f2418a46dc8d511b618148e5494380d201dc00d824124e201d417c83550dda35b44eb88e90742276c1c78942a4e709ec90347038dde1c0a888c27b222149c62d986b7179549be14585faa4db08c416682c4a4d718dc32952698c66193a933c4ab0a8e1462908c70122fb45f49085081a11615ac840513d8a8e1c6a3ddd13d0f754996438874b07654916275868c9feb0bdc3464c9385da0b7448a86f504f60e541ac494384760d147fa4831a432498a417c2ed06ea0c923dec9430b662754315859f008a15e44e385550dda324c47286b104761624416882f106221a442f884f0f7a1e843d89263117a491401f8043059a0b1413b827b05620dcc48a526385be0d1419d52618dea09ec1ac82c724b71e8c3e05133a26619b2649c39319261ad44f85245807e010c15682770502245490388e4a46b09346a35231a4b6019a6e7c06724b602ca6d9c379122935b601f804305021c1a649c387072627c4395c6350e552f2e319859892871bb44a189f113af1ad48f8494fa2421f224a1c94312de18dc32649438a8618b437888e50d5a0e6c391887710d21ef432685ef1286245413d91848af3157434e85bd0af1250e01f80430e0f0de415846ed93ae1bb401f80450bea11bc649894e8ddb275c01f8045246216cc2cf8bcb0df21bb42fa86fd0c0a1a3c23787071926250c477838d23951c1e34786050aaa25544cc83d90e0e20942b64827909e209a649cdb308c6324a2c3c6270b0d347637c86fd07411d4e42e875300cd337691a806693af19c433c9245246217142f586531796275c66e8dc11a3a373c36f8d6ca477019c91d82189b471a3c30285550646084c2b78701104b209442f886a9adb35b437c86fd07420eb46d14dcf8ce219e46e08d1d0aa2373a92fc163010d492627881ee9b83492c6a586e48efb21843be4d4b82da492266ec5eb0c0a17d402880570916352c36f8cdd1b82497a429c86910a619b26e0cdc108fa32a292fc68300a6015c33c84ff12be373c26d8dc099bb014c66e4d4b8bea01442f580570916014c37d86f924be33746a583311ad9352e02a8d4aa4bf234446691bf11d51d563aa80668ee7218c3b9525d80ce02b492dc75d0ea1496607d8134a4ab1be492a92578a7214ec29e8bf0a4ab1bec37c925397ce30cc29f8bfa97cf15042a18be693af17ac4eb8652a4a3059409f524d87122cfa91cc6a90d622cfa913c2e105ce2a323d7c85f0f5d44fe34b885590be2154336476790c21d9a4ebc9d7246134e61c6839115d9275e2e285b3249a1bf489f89d71a722e345768393247134e637c86fd0742489a4ebc6f90dfa0e844eb88e7072634e2927d2170f81493637c8c670dfa2e5489f8b3f07420e2c69c475d90c61d72921d2431a39492e0b7924981ea021a69cc23b1a71491e2de864ca48b17ac919c5c30c9948b605d82ae9797366433c867117961b94921922d02de3472916d2430ce219e45e586e30b8617149168d1d0bea17ac329923301ea021c8a780511b82122c654847d12c9490e2a78de2a4831d74431877ea47f0f44263523984761be437e83a1247148f6033821b24771e4c3a85239848e34e291bd1130f592f2e2f58bcb0ca51d563aa8121108a1dda5e5cbcb038e376a5e5d22d2462)) (q (ReplayFast.packedGroup 6 0xca9b0c6b70b394d7e3498691157d4d7616f869326a94d26173934898771ac43598c3aa6b7057c09f5359845a15ea9abd1b123d5486690c833aa6ab155c3588854a6a70bb41b553518b3e16629a7c6930e054d363ac8864a6971d4c3b55009847640228ecc4a523b14d2616f8a9ca68f17e415753458956129c606534382ca05129a0c0f108dd4cfe3d5866ca67b0994123533b845a208a99cc2ed06414b5e1bc92d685470a8c2fd533782c204fa99ac7730e9d4cce11693318c2e15fa997c61507d54cb634892ab22fe4422995c45126154ca60c79320a64f186c1c28716a64b1294263511f8d56141c38f911f0aa54c8e1408368a6431144298852aa63f0bb434648678d22141c38188670aa5337666e84a0a63b1a3c380531b8a6a1c5a98cc28122d14c5e11182aaa62b129c97f531382da021a97cc6b725f14c462088486a60b1a443558507260a154a987c3c707cd4c3635d86390e514c2e30e80bf08e1443e88785170b9a174c984c701232e1c6a983c69910a94bfe34886ff221e145c43b92fea60b206c40c874721fe4c0e38085c90e354c0687f851725ff174c38d52f98b6220fe2cb859b0bbe20fc97c9174a5fb465c38052fb900621ba97cc2050af54bde1e18412a5eb18e435d8435087a165a979c26722e94bc60b48354a5df08348ba52ed901a145a975c3db0f8e019a974c6130d421c42973c435086e1b82972c86109150f9630a83e522454b8e4298876a5c3204c3c852bb8c264aea96fc3d925914b7604f80caa5b7058c09f52838d364a0a96cc2730b8d4b5e140836ea5ab141c906c6ff24194b4e1ba836ea5a317bc1b652cf84de0d52966c4e1100e203a1adc2e106b5034e04f80d2a59749fc82c51398c0e44e2964d19522111bfe40687470dfd4b1e01580caa58b0f6428384a50d2a131a961c73f0ed14b0607d92bf826e4af63be8744a5771a8489152b9813e033295bc44d090d4ad6222883a9017202c2a952b38ada4ac626392af900620a2956c5330e214aae3048700a55318642978710a54345fc381528d8c7a47b2941c6190a6a1c42933c4450a2d496613885c6a40b111c28b5195898e46263ef880ea30f18248e5517b8962149289cc3d90ad944d635a91258c7a1ca288ec0ef01a112262f68488a2370f0c20b51119026145a884c4452209373e01b8dce9b471bbc6d1483d8de220f287cc6f1231143d61cc91949a971bf489c48758dde44d2434c6ef2235218e34b912490c30144950485f8aba4a0a37fc6ef0dfd217637d90f490b718bc8bd485980ae442242bc6fd21f121462a4911c909f155c946484d8dea4442422c04b24b1161e2ab8586908709bc6a548418de2499a41dc6f3240920ae0b18354904718748c3481d8de220721aec6f506b915b62aa856c823f00e408f421f8076087a10dc03b0435087601d821c843300ec10c43dd807a0f721edc03d07b50f7e01e83de816300dc05840ad806e02b2057c037015d02ce01b80b2826f012c09b4135809604d2099c04b0265048e01c812281870124061423d809a08f2092c0390249088601d8220824300e409043fb809e0fea1fec04f07f90fe602783f887ff013c1ff471f8de21c7a2c4c5570b11207e43488228eb321d43ac475790ea1d5a3fdc87510551d0e42287428fb721143ed4797908a1e5a3b0c8450ec11db6422876c8fcf21143fd47e5908a1f9a3a0c85d0e811f6642e87d88f3721743cd478190ba1e023bac85d0ee91f4642e87e48f671f443d947ab8fa21eaa401c81f10051fce40f87f29073213c42043c1909e0f02101c84f04051ffe427884c8f4f217c3d347df90be1ffa3e3c7c70fbd205e3e3883a8fd71f1c3f547d7902e20e23ccc8170f311cfe431873e8fa7218c3eb478990c61e2239ec8610e7919b642d866c8f232164336478f90ae19b23acc8510cd9177642185dc87831f4c1e042038f22080a3abc78f0405019e3ac80668ea31d5c033474f8ea2019a3a2c74f00cd00563a280148e871d0c00a47418e82005239fc73f00294a9e1ec86070d2a119405582b1042615ca8f0c6f123c10d6637a835886b71bd41ad435f8dea0d7a382c6ef0e091c8e37887228a371bcc28d45178de6145a28cc6f30a311476379851c8adf15542b745718aaa15c22b9c5550ae54a063089280a4a3014c9284bcb8abe2f2a952c60f24d547a630e91e88ddb1bdc376522380ae488a886c6fd2219488637e9220a3bf1be48ef51f18df247c28f6c6f923d94a8e1309174907f157441f5177808245da8b8c05722e146ce14091b2828f014c0a351ab8c5a46aa883c6fb220d45b637d916ca2d31bf48b4515184ce4542122c0550489092602a8248882f015c20b441b80ae106a20ac0570829104e02b84128833015c20c50f380ae43ca396c6f90e591cbe37c872e8e531be439447318df21cc2123c055048d14a637d85288a4f1bec29343718dfa0dc2296c6fb0a59149637d85248a571bec29542118ac608421e7c561079d033e02880ce81a70144069459d8abe16720a0c0530281050e0298142828b014c0a240d180a20342065c0510195033602880cc825b0104096413f80a604fa2bdc55d0af515f62ae857c8b37157c2cd45998abe16622cbc55f0b2d08be021822e87d301141f443e7808a0f9a1f6c04507d90fae02283ea87df01141f743698dfa0da21b5c6fd06d5) (q (ReplayFast.packedGroup 6 0x524636286d10d190f8630783e108dd47de0c7853123ed523e07692dca91b0a1c1b751b98d1646e2143c5f9050a0a1c42e52ff894e152497f548b8d5a466aa44c4510a49521e016822ea90b1a6c9cc54838c6616cc32654818eda1e3232bc6ab0956443a32ac6570bbe1952a3fc70122fe4812a3ec63d23ad51ee16f86b30eb151e60169174a37314b422e91b8a8ef104435f84f8a27b1aac89e54758c2e0abaa39c501033217e41b85471a43621fc8cd546fa33617541ac546d8c6a47b299fd3dd05be4cfaa35d30f07ce0f0c27c4829904e20423f9c7f3105151a621d83eea7df0e349f75467902621bc3825465929e0ecaa31c20522e9518633f831e903f207c424545f85e204a4190545d85660abc11182830065516e33e86e6a6770a0499d545983064b5aa2bc18f28ab12c499053598c2e4d62088c10f02221b1e36986c70d1904e6016802702724f0aa29c2ff0431514620b841322be4eaaa27c143289b0444087868ca8970fe43b7c7eb0edd51260ed80caa88f50f43a254458982048e07d8122a6c3177c2f6846e88eb4d842e3446d88ea1794236544385de0d52a20c2f3050a0dbaa1fc6170af545561f583e70c2a4552a1ec77d026550ee01b80e30e8916362c684850829163e2c784ef082d50e62f385f908e149fe18b812c8f0b1a942bf448f8fd61e12244c489091d3cee027804b1e75382631c8730847b0e4c1c5838f15dd086e704823d1f7e086c82c927f285f1544874421b843650b6042807f0c820b6a10dce09047a086c7df86410aa243a493f942d20b149fe5cf86df24fd08f6169823ca097412c2408e7a847b126424d823ca85b3f04289423d9c12086c320823d0a9e3e24079854d1f6e50a616d939d810a0204289423d893e3824a14823d0a9e50b27e0c081273908f6704823d0f37153c70b423d81de190416d826f04c609a4138824b1c1202cc3af854f1f823dc47bc8f950f2a1e6c100823ca85338242a78f88a0a750bc0904e098d6a382407a80f10e5217bc2ef82d32851382635a87290bda1cb489a821b20a605bc0fe81d903ba077c70454378ed21d740564e09a86e126424f849b287206f40df8e8928764fc4704543ba79a02443b4875d015e38d2a1cc49b093e12647528f411eca024406181010ed21e240be930b0a722e62a1bcf671d52126424f849b279a02443b4875d015e39340de90eca0a71904a1a82d320a550d616d826f04e21ba2995c531265550ce31e924ea863177c2f68470a0a741642a69052a85f1f1c3bd542b8f920ed2a11c1bb05592e7e32190f084370b4c24f849909361904a15930d251a508c8f685ed0bde177c10d8fbd26164a349868b9f01ea0b6c1318af10476404a10dc641043603d40df81bd05b609a4158421b8c821274a1782db049609bc138826904c63e547e08f711ef20804026821b02aa3b040e281c30561086e01d874f1b9e1e4c70b821b017e16845cf542f81e603bca16ce1727e2399a11ec21b043216841a2823ca857508c8f685ef0bbe3e2482b81bd2853415c0df82aea7c318049f05423a84650962a79058a84707dc320942305b6092c131854f2849509e2128752a84b07dc0fa9015093612740268dcf21520a6c726542381e603bc2a78e4d1d52126424d93f0a843021416d541f8c0250763498700a83717942fc82aaa833186c351c6a30e2d505e12b803b0096053c8b9541582ae03ec26d8136a82718742395411a42e1e3aa07c1130d19503607d8120a8170824117400d823e003405654098c2a1e6634e857a8ec71e643b154078aee0faaa02c0fd0241500e05080cea8031dfc9ffc77302414ff607d93fb82421dc49fcc77d10894fde3cc8778a7e3022c9f853f58c2e17ec148857aa7e7047c9d68134a7e3030c9f887688f1704040be81350f021e2a2bac57507d54fc63ae80ae8f0f0234056817d0f0e1d6a066c09701d60332907d0ff2242483a9f7c6f527da20e43e0887b241d4fb6330866927d7466c88ad11506b14fa622b852ca7cf4a549e184f9027a31929f2c28125ae0de417682f3055e0ac49f1c269045d4f868d38700a7bf47349d553dd85be0d1418153db81ea450a64bc0e701ba325a8fcc04523f14f6625884fca7af12ac2528c189f3342742a78f98a7ab17248cd5133a26621329e9c8250ad94f463328358a79f15346c653cd8122030a72ec0e701ba39729e5c62f04f644ea9e4c63709194f1e6da8d3f0b0a372a915c0ef245621829e2c7510fae16b29e1d29509f94f0633f868b09f94efe13d82c6a23710cc88d53bd840208629ddc69315954ee6022803f08dd4ede140836ca76b465c38253b3894a132a9d8c16102894ebe08f93ad8ee61dfa9d5c63b0bf54ea63d38304a74f0b7c9aa53a589262eea9d1c2ff1c214e8612c9172a6f3181c9bc539f8ec21dda9cec07b05b54e6e2228464a733186c1bd8712a72f18243825395821a05029c9c34505be0cf29c8c28106f20da29c7cb5d271b124c5a6538b8c361c4a87cc62f21f14e2631d86bf0822165a9c3c62f23c54e16409938390de4e063488702a6ff1a8c389537d8b9e1c029bdc4a70a314de61ec8572a6ef08b41925375874e4d4a9b9c22d1a954dc61ba9168a6a70dd49a9536f84d20b6a9b6d1cd0bf54dae38091970e3d4da622693118c764c4297cc69d25f14d9e2eb8516a6cb1ad43965363812e) (ReplayFast.packedGroup 6 0xefca0a87db07bd20260b795108a1b14349ff8808aaaf555c36d9036aac716441225557849600b481a82532aad558621d83eaaabf501c815555d886e105aaacd559205d556e4c3822eaab31b7481b5557a2ea3f9aaaac6d72899554e1228fe6aaa31304aa7c3e7205555361e1843307cd552e21c8512aa9306e4818551381c6544aaa3c08d015d551635e950eaa8710841fc554182de53e607681fca803052ca0094f8aa7f09941aa553d81ae118ca9dc47f27e14e560ea9394aa7310e404355378116035c0614141a89a05028efc73723bd54d636f86d9251d54ce21a8412aa6313741fc552f84da453a397c63d0e5d509e0279426aa5b00640108086aa57082417b431986320c2c346400d8eba0032a94c853105a162aa93c46907cd5496185822e863704b4186831b0d19548e1e1911b0826548631d85988137026c04e85faaa3f15dc1f4551d88fe030aa03c43b280d546e23e80c28eab00e43aa55198072055c2168754aa2f079496e55158116544e23180aeaa2300fc0788086aa1f18f4398550d87162132880c6ad07220d14880919aa8330e04a0c550b878e0fb2241c483090a17ea3b1c4db026902c605887632779542607e82ff023d541e018802d07d6020c096550380fe01f41f59501806208baa7fc10d24a144c603f9130a9eb0934100821ca7fb052c9fe44738c1e11caa78c24529cb00a40674d5d9a9e0ec46ae4d8b813e46b2692c5f32a01229ea7f861b0ce60e1438987330e7217cc12087170d1215742b0853507da362c45382b129d253940d6812925ae09a42f885f31a4a53d4a7891aca9eb256424d89ec9a4b07cc2f885f31a4a53c48d6805300a207a2a78d4cf015134961d18d251ae1539e03582daa9cb1a2433983210dba534a775cd2514620e2450e4d25871a0e4450448a78aba15841f68d8b0be6090434386890ce606c405a81c3052e0c9477594f5114e46b46928116917709bc41548a79176126c4534d25996a054c02991ad01f2047c3bb879729ca48d469a93bd1a49539636c94e49dd70a5c2af8563247a09bc36d82451dd548f6a738d5c9dd70a5c91e4d8b8be6090433d85e90be21a1c344855d0ac619cc15782ab036202d40e194f529e25334a60822f1dd61b9c0428081235a144c08b84f1090e362c69a54f18d1219cc19083430db653c2a7fc61b0ce60e1438b85f329fe06f415794ff01ea186c1c286730e2e1c4c39c95030be606f4158822905b5541687f871eaa0717cc0de9501856253a415754ff870a33f2a7ec46301c602caa7dc14b29f303ec09954f78ad63492a71c42f084e36ba91ad4e3246a34b291ed4d91b22349465a8d771a6a538c21781530ad6013410080e7247953d62f9855f0ac653ce8ad8244a9e353642af85631b22353c6ae8ce5196a35dc12e80e504d653340a980fd08560be408f877722e601341228d34a9df03ac04b80caa9db037ca75c08d015953a62ae856327c5539e65a82ff1a4953962a88d7ea9c709641298d1ea9c300f401d8d26a9bf080491d4d7b8b0a35ea092c1250e9d53763a9874f0ebe00363b9800c824b1dcc09254db88d20fb2a6cc039007a32daa67c0ef05b5362e2af8d911a9e362c6bd8643299d535e18b94cca9ab025c0674d13a9a6342c2a68d12a9a715442a78dc6a9a31e0c09a54cf88f616146014d578c86355aa66c55d0ac652c2a65d1210f4953260a681348fb71f6c3c154c7809e012c66954c5818e1232a61cd0f0aa2370aa60c55d0ac609b411752b38c0e0f6495954bf9b6213046e654bd8a7252ee2558518a97315742b083eaa96f1f5c3a848318d620e3c8f5823b106152d66e685511a3552ce6968cc305fe35a2690cd210ad63582973cd0f1ac60ec46ab41978cf619cc9734193832e064c8d654b184d608baa57c6970ad60c0aa56cd1b1ad60ec46ac54ab9b76371c26d8cd8a953098c12254a58aba157ca4fc0830102171a350c73523e106361c286a10e2d06260c6818900654d663529358a933029c089819e995315045b744f7809613dc72c4ca7864e261e30b912291630594278814289ef013c74d84f709e23a7c2a68ea88b270f0c1f544f789ee0134739804f1d36454475588b11d3e261c0418085028600b408285930489261e4588e9f009e3a6c0268e7322a23aac4c394a50285261e27b804f1d3600bc0168105082e164e728804f1d36013473985930cde1a7c881869d29323a5c73484c10ad6261a458c04f1d36013473991511d5613dc0b28143020a1a7c88186d70d3a394474b8e81064e39a417f856b116113de0268e73009e3a6c6548ca709ee05942788435028600bca268595082d3a4622b848c89ef13dc733804d1ce6013c74d949f009a39cc0278e9b1952329c748802f005a043c12284f5010a105a748c161009a39cc0278e9b1952329c0a1813f09ea07741068e91048a098c1328e7b07563a02a51c63705b513de0278e9b1952329ca5484f52946013c74d804d293e39ca27ac4f509ee1a32a54c04d1ce652a40278e9b041a527c12254a984c60994a53ce7b07623a02a51c04d1ce6013c74d9151294652960b186e8a947050c8a8802d0dd252861328244a93f16442ca86e0a2ef057c8bb549d857e3f9aa4dc26304e2166aa4cc22f064e09b42cc436985e60a141b452f38b3a4bcc2cb54978c2a0f8c2bf54958c3a0ac2a49c0f308dd)))) (q (q (ReplayFast.packedGroup 6 0xbc084810b097a130c70f846920610cce01781730212042c25e832b1efa039c0828f13029a041c7a8804b27fe03e43a287670efa04d42688763205a0ccc73b93cd08ee104c21a87db8aa240ba199c173020a3c4c1958f7d029a012c0178109021612f407393ff0e8a1d8c81681071ea2130c70f8021003203ac199902f02d61ee621a808686670cac199476382e6041478980f906563df40a6877d2ad604d22c7c0912a3515d601781730212042c25e832b1efa039c0828f13029a012c9ff80f91a9e354c2c787450efa15d481687630f71163e017803d007640aca038fc88aeb10dc07c93ff02e6041c7a881051e260cac7be802f0212042c25e84c31c3e039c0a68021005a1d9c3be8133026a1344ab18413252211dc8b293cd01d639da25ec41d085e108481a84bd2059130e01b80e7029a012c3a7875d29d912f66a78d53084e10b4815902f0aea163c34643ff8d961b5c8b5432baa9205ce19584bd02c251148178ec9098613048158173009e01248168e77086603b4a9641739d920cac0868f51097a511481784c307fe05cc81a8431229e00e49ff802f0e9e1d743ed807f01e2554470f8d5188be551a3edcec9004e0cac0868f51097a511481784c3098240ac818914f02e640d421893ff07fe00e43a2876702c2008400c8087037a10cc70f902d011a546ca248e7689870cac25e816107fe05cc81a9445205e10c48a78ec927fe03e401080190eaa04840278049000a1ddc8168e770ec203b404384332056544cab344bda88a0ccc81743ff81ce038cab38f7c86575114817914f1d9203e4789832b205613043bc93fa86573c4ca22902f0ef20cac199c5511ef90caeab383ff205a10cc789804b02e640d4a22902f0862453c764803927fe03e4017832b202e05b4a9680d501da1d3c3aa8e770eba555a195d02d086610c401c93ff01f200bc6a88d4d0a1a130c25e83eb0aca012c071943b0ea21df43eb81370b5216b4195833106661884a9443ff9e26012c0b99035288a40bc218914f1d924ffc1ff94150efa40c40de943b1c3d0ffe7648173206a453ca22902f1e26012c218803927fe00b4aa9929d1c3e1f6c73b847d01ba0ffcaafc7eb00cd1f6e0168173206a554c7899445205e10c48a78ec901f251e47f392910fb60cdc814835503be0be4066811f08ee1dc43f083fea53b00b48ba929ca7f34fe43a2529d9e26012c0b99035288a40bc218914f1d9200e49ff80f925221f6c1aa82f901c64a72aa9c5810b0a554aaabd5510116553e22f80aea88b5114aa75555a6964f32aa7cf7d0a9e40caa9ad0372a231b3c361944ca88b453c0b990351d924ffc010801902de10bca228f13009654d4816954f2a22021c70f80d501da50ec73b876708fa022c061554f887240acab2803927fe509c3af9031037a069c70f8f51011a544aa9ad4451e26012c0b99035085e05bc8a793ff0042006421a9511010e387c06a80ed287639dc3b3808b2a3a40caa22c16f288a40b421a951989e2144aa22c10d1ea205cc81a816f229e3b2401c93ff004200640179445205610e4a8880871c3e035404694270ebe02bc22f83e6a88b013c0868f51085e00e49ff95691c3e48c604680e32462544a8a7cec90296055c0aa8f13205e405c6a78d530d9655523edc16102da4a423bcc4d9206505ce0b98ec9005e1de43ed902f098240ac818843b2a4d1f6e01087da8ef305cc0108779205e1f6e15995348ef3555c76493ff01f254640b9903103ee06f47be41739d92557c70f80e31d92387c0b9877908be555c07c93ff0eaa107401784272a9d1de6aab80f902421ddc3b08d4f1aa602bc0468f51022a044c3bc87b98d8e40ba3bcc0f927fe54620b9d5571d924ffc0178173205e055c260902b08760f9c22f80e3085a373a0b9c1731f923b246a78d530ef204447894779887a4ffc07c802d025e052c36f901705fe047c3bb87790f720d3cab792912ac6505c210902c856710f440442a98552179c15941739d9205cc78987db005e353c6a99407229e40aa3edcec92abe555ca228f7d0fb64ffc07c956caacf55a470f555f82ae055481786df202d555e016804f009a40b4ab18fe6a88b154481781731e26353c6a98110a29f1304088902e8fb7555c213902a82e7555c815842702e50a4614885fa82e71f6c8169557205610dc764814b009600e49ff802102e6453c03d80d50e8a1d4c3be875f0dbe51147be951101da387ca8a8e76a29f052c025803927fe00648a7955f0f06559c8b9555f82de3df40b8944581f204bca64813309a2454494841738fb640b4aab902b1d92052c025812f27fe03e400c902f09825114aaf914f02e655b63aa9565aaca55a60de9030aacb038c70f555f8982052c02593ff01f203543aa54458296012c9ff80f90eaa006406a914f02da55923edcec9005e55a43ed902f2abe052c07c802d077e1304ab8944505f208bc2b283df2ada1f52ab8c0f90ee255b63be87628fb755a43ed812f005a1b7cab6556f825e008400c802d01aa021c0b8956da2ea4a42ab4c41f2aae40aa3edcec9029600e43ed902f2ad255ae26e9032aad310f402593ff01f2008400c81370f0645cc06a80872acf05bcab2c0e71ef9123e24783fcaaaf00bca0347db805a00bcaaf94150efe1dcc0a587db288a159417c822ea7ff555c80b82511fce092ca3c47db8982) (ReplayFast.packedGroup 6 0x43561fb90d4a5cb168463347fb8ff6211a80fc5ef0be617e49724f8d9f1a0eac1d68f809f1b407c1d78f8cab6f4bcc2f683ceab6b0f3425d55b39dba494428155b18de6129c42955af8722522a976d13d0956151c9768876ab5b184432955ab84f60b9c11d87b186760b143d187b0a4db18cc328926d179551863379460a62f09fc98b55a9818e1222a46c1992919569e35690ff2242466c2ea9206ab4b1814347856eab47114429451bb8d160bc48dd852ca523189494855a1ab3a0624acfc5270a5212e422e8032ab3b12dc22d8524a827114405f9412ab3711448d1559984460842acbc6870bf556561d383a12b27060cac8c2ed25ad563e18e941b055206a4295558d8c22562e14082aaa00708ec801957aa41709ec4e0920b240d5626380886522420e3435692070baa55faab2c8650baa5592ac3c2810c22456aac2c437082547f616991fca92b18ac2d09290a3b7184422b91daa7c71874a4a93e3055d560e30385ff175d56060c2852caaff4bf48cd52198d6208ec90c957aaafb5074905884caaf716848f555298aae54a29efc55f27bd029e2fa80a6aadf1804ab7450d82ae1432058c24d01610c6e0b4831aa9cf01bca7353f58aba4fd288fc541223d4a5e37e9296a537015c94d50f58c5e43d28c2c6ad2309525e1bf9496aa77037ca9d53258d224c92948c601252132a629e8ca8827301d409c53ed8ba24fb296ac53925a94b2625392c8a5bf1a5496f485f8bc2217aabac6392ae9522e311948a8e2b183438a5535884654d2a84c1552a11163e06e858eaaf30384057551d81ba5472a91c4332a45545606e9514a9e303bca78557782a604829f8c0d727e1514e12b9452a6770dd499d42038ab6080a3abc55b0ead0f062ac83c0831b18540c6554382ca550aa8dc26d2a354fee1c193fa9aa7114c6a9552584d65492a8fc43b2a3d549e21c9526a77b09349de43e1889e0f82692c5e11a4949fe0b4927e8b1b10dc2c64e5d81d23972427c6a9109d21160a588448b0f1aa42c344f7809213da2c9c4330b25535607594d4a8e310e4a5c4e098d763822999c6a526654bde21992f68ddb178c37652a3840a4a8a8b8c43322e146161cb9471230955d635d92f2814f0454053819eaae70b4cab6557185a64994a0f540f85e2503a90fd1b7243e061c1b7556fa5fa522a0c6c535031955b61c594652a1949d62de92748e2b0e1439a8714aad70e1438a5569a43621c438151f18d6a47c2ab3c1fb03f2021aab2d12106b1525e352822d1046525c141827f00660bc40948324a6ff1144298852887030e049bf5563aa9a165aa42c739290955663e2835eaaaf43ec39155538b92173c9f555518cb21c0aaa4c5bd26b148961379224aa8713cc0a1553990a61eb419d417387ce05cc1f5553589aa11ec1fc459b8d7e166aa98c04b02a21d4aa01c0ef253f033ca01929eaa5b1adc2cb55218bca1232a8dc577045d0f6e3088650801700f43ec875300160f6aa76c0ef25b9532e3ae84bca99300941f554458bbe17bc155543d8d72140a052c0a7014a17eaa0ac45f2a99503e1778032a81b18dc226860f0bf55006a658304a46f0b9c1a0923706b147c639b91f0a63f1bf498f53ff85de0bc48e653fb8a6a1a8a9fcd2d722ae4cbe0c5818723594ae63079271253b03bc430529185a619128a7c6750cfa1b92817c625058d40b643f91e29fcf08941084f51a65e11c2789c86d104e15ca70fc0ed2571354e05c8d4f850602a23edce9d08fa43523dac6330ca11de607d94008ec707642944581884e0efc23d95308aeb052ca0643ff87ce55341e284868007353c6a980031e260ffca9a902e85230a9414843ff8a9a40ca089c75d2a8d000e6a78d530006052c0a781511d92405c1ff902e800715d481780030d8640da001c779202e000c2ba902f025e4ffc07c8d4f1aa6044c133826d0da64a447e4916b1d920bfc1a7943d0f69044e08984d10006021401790350fb61d8c1308fc91c3e044c2688575205e1de481a87db000600bc042876304c23f9c030902d1ea23f2420b8581202e4ffc6a78d530b5220dc3b9914f22d65424764514f8ef215d4817812f0cea19dc36781172a924a3a816cd4f1aa604543679036a05752dc2d44fe7a06a10bc001802f010a044c26887db0ec609847e4803b082e160481a804b27fe1d443eb85a91c3f15942b583eb20551f6e089956b20591de62ba95588ec7104ca908416822b0454a0745758ef2044a25ec08b01ae02ba089c1130296053c0a88ec9202e40bc6a98d4f07fd05ce30a857a822705cc76481132a923df2199c3bf2a850cae23d954282e700e4025800327fe00bc195879702e600648b9902b085e40d4133826d04e63f9c7e4901704020bfc10e85652ac105ce0718e1f022655a47be411380964ffc017814d02e63d4408a8113020e3b2401c80e7097a4fe2195c783108905ce025814d01f253243c1877f0eba000c04293ff005e039c81880192056549c70f8d5107cd006601e842722e5000e1958f7d02e6041478981071ea2042c08493ff005e12f42618e1f066600f4815800301d61f6c010801902d654e2001c333000615d481a802f02e6042408584bd06563df407381071ea200b473b8763205a163c23e876b0fa2554c1fd4763866600f4815802f08660f9c199803d20564ffc0b981071ea20414789832b1efa)) (q (ReplayFast.packedGroup 6 0x14ccb6357238a7a314a9f6c7af27d95c8613f917487d30f0c1f4571f8c6e122ab8ec49917b159fe319967ea6db18dc9b6571b8a7a4daab8cc7eb07f558ae304962aae2f1bd4317827b10715bd6b7a87beabab0b9c37a853d094e5752b8ac49909362e72b89c49b15455c462a191e0ae0f4e24631546fae0e1524a37570f8c360e02b86d19b239218b4602570b83aa13ea933c53d24cd5c262088502ae0f18b42a487228a9718b42a58722ad3f0b9c1cb969eae0b17942f6864eae070a2414c85faa823041cade45b58aae50448f544098b6a1afc31984090b2d58062aa83d92c015c06510938914555bfe05b845308e15bf630a91b72dfa00caa3ac28128e9057e0af8142adfb0f8c23556bfad7e47b2b7dd5532afd4f5625393d4adf309ec3dd45af8c661afc2d78596ade30084b7855d188ae5744892565f8c22193a3ddc7bb06b14f569ea85cb0ba255faac7d65f2b1d5bde0e182a8adeb1e9c181436d86da17bcb3e56f38c021c02b78c06d02594c6e30c931aa69b15549a689c0addf102c1e753a9a75221aa41fd1232a9a20fab76c23b0f7e1ebc19d536790d6219442a91e526cd5bae955919723554df6889874726fa0d62b74c1852c155b9e0b18142aadf188cab756e3830a5b8ab6cc27b2db1575687e96a510f2174442a517b86fa5752297c4510a5e45eab72d5f523d55b8e35f841128ee53fc28156e1830a441aa39c199237251ca9eac6ef10a6215443b886b27a95b7e42090fb22795a96379871b10f25a9443b53eb873218bc13d93ea8d470e0c35156dd90aa203c28b56dbad6617b48bd56d98c62110c3a65629888e58a2b6bd119034e445ab6ac5ef055d52262989488ada7184415656d190d61f7c26553d5a7aa1c02b67c611055d5b36313858aa82714c4a0956cba2fe4deaa78c26329e15b260c792d6ad8f06148b656c5ab92542c29656bbad7647b40c296bead87596443c56c18a665062b5fc5ed220d5af635e868cad770e7cb4250679f1a419ab5cc30f0d19149629281b30a5957560c785332ba95ade0c79116ad6b010c0208324ad671af439856b188221afc31d92f2ad5f0e4cb4d56ad8cfe1cc2ab1c6332ac546d68da9108aac716bcab19122ad57204c8845653aca64b5ab54c23b0b155a9e2a4871cad4b2154b51c80d26cd5a8631b86508cdb1bc4336569faaa65622b40c6f522265a02b4ec54726295a6e317919aad33188c300957ea8df43ec90253ed8f7e4fb2336c5d90cda215490d93ed90f251ba2ecc5d927d95a5e06082caad2b07bc0f5809f019d5a4eab4884cad2310eca5c568f886e13eab46c4fd09f612cc20a568b9f7a41ec1d89056ad1306fc6cc568788a214c48bd56858d7a1cb2a10c07f28415a0e1ba91f6a1ef063c87b55d3873a0664ae95681ac82214ab3fc5af0ca159f635e91d6acf712947e15679830a4dfab3bc60f2bc959d6226846eace7113498553f986fe0bb414093f91046088c90f480b8a76202cb31561381f6052cb0952bda57a04d2b38c3d1266559be0b781fcacdb18e42cb55c585a65712b35c43907dd59a640084c6accf07cc0e45665873a4882b31c53b0e3959862cf9388acbf0aa40e1831ca5bf129c96f565d88a211c2b2dc86b2cb31f7c263565782d204b23d5c7030f5621c2b2ac6830d0e5032b29c183074d4d4e0c19352aca3038ca6e564f8e065936432964ba24254327e1c6ef07120b9c7e15649a24259028ddd1bb2c8f17c434656458d721a7c176929725a546ee17791baac7f58fc4325643a81e1a328c9c4a5232559062ec866906b158fe8909272ac7b167cb1e44d789ae2152b1ec3430dcd58eeb029020ac7315ac1ee5637871e2c02a2dc67528b54b4e17692d2ac6b10bc3a95633ab2a4dc2b18c21327b958beaca9318ac5b19dc33f86e6ac57110c41c56298c6220e2b06d3cd02b25832b13c3450609589602a80570b39588e2fc82acac430214122561fa6924d52b0ec86b0e05586e0c79590ac0b581481d5619a236121ab0bc18f2ba958561d583b11f49584e9d78132ac2303f408f560f807200f4266560d885e4d2a8c9c5572325582e22b85289feb00bc0188ff48f53200c3d452afa55e15ca40fc6950c06207c89c56098d8a0c6ab03c2ad089e501ab02c3ad1f050d761c5827b06b9580e1bf80bf2872479a3f9c7f32735580626388030f2157fe258868cabfb0fac23653fb8c324feaafdc3b11f3d5566aac95ccabf30e2c81451938d5e21522c4c2c523261622afbc12f0a054d463d187ff058a19141189350a8cb09ec169946506b157d62cf9358ab330bbcacc55f38c721aec2cc55f188720f9aaccc27f2b3157be2f285f9056157b6021803f055157ae05e80b7019557a624684411071579e999935908760f9aaf2c44d08e14dde08a819e8d4b1a949bb55e3871e0edaaf0c44308c9577e0d482b0abbb088c15855db83520c5c15455d985a62ceaaebc23124c54c661b99318850f0a1c8dc836eabab149c294868b0bf20dbaae9c3710bde17e439895d18cfa14b2ae7c5570d6208eca9c55cd894e5732953c8270fe24a9aae6c4450a39207e40f8644ab97177c2f6846aab930f141f655c788720faaae2c6250c89570e2d895c18d6e1662adfc3c507cd15f634e85b125f215ee2bd857d08660f0c30a83e6a05710bc81555bd82d604b2addc057081e00caadcc5ed0a59) (q (ReplayFast.packedGroup 6 0x5e9e8cd865922755e961cb948aa63b181c98e57a38c1a0e02ac2c81310fa205490d977a8b3b16742cc83c92b09496e1ca92730476496c16256f585c2213434996f4a31b1a7c951917504ca0c7a314c62923195e863d393dcaae30e3cab84099813200caaffc6fb2bfd5bee33586630cba55961c695532df65594380579f8d3e010c0208322af3b060c969579b944e14e451257378d7618e4b3697370b315e6633287baaf2f456c1235795809a0932b98c37f2e6156e6adc8730adb31bd4b6c57938bbe121a9e9c60527a62702bc7d78f08d55e4630296caaf1f071c2375785af0a44e23cec6250b4a01243ce578da08a15ac7e7578b84c60b6a70fc1d71c3d5e262a1854116a94c961ec91c325f64c92bc3c54316ad5e1641291c2af070fc4bc0c637090d4c068f29300a6ef598c87d9376aefb0e64bbe577f8816121abbec27b21f120761c8881caef70e349e857798c5e5dde1c991e2aeeb465c8f157738c0a1c229d9c50727653ff61cc91e29d0b40c474282b91ff94efe06082cd277d5dc61c891c90d414f468f1871f0baa4f42bb7c18f0a595db613d9628aed7270443587df094e0f64996854d098d57ae226863724e2121caf585932e695d8e2529762aed306149905767894e0f642665081a1023f529d7c0fb02964ebabb2c54923c15d8e28384c6aebf1114253860707b21bc42aa922d22124b7c408880f104e1fc441c87df2272119431384cd04b210bc0718157248d1fce1ec87f326f11ede3cb87b686830d041f895f6aeb70f6486755d58d5a5752b4ec6ab2d395d6631191e2ad97129ca3f479d84f60b4c4e0879d058d4d2e7e0921ca31f5b2c38445a585a6189437785ff0aaa0e2c13d89c110da219443887a30ffe20e4890874b231e4efcae2835d07660edc12980dd08f216949e6815926955d46253853b28fd4bce20692f2ae9f5d3c398569f8d5a5a7aba7c1852b715d2e3008708a2ff57348bf91c2aaaf102c2815277a4ee1dc2a5bc38d2336465c9c053778c5a152438d48418a8e555c4204715888e1c52956c86d0ffe4a42954c5bd0ca9493e31a8b70a48f52dc2d5522da21220a49bc51258a624462515c63d090d1a863508a2a971f121c5c6c435082d2dee35c86e696e3182c9234b5b8c2248b25a5c0a526ed1c5631692ec8d432d2c5ad8b8d0e2a1a845b88b8b171e449489e8b7aa24b2e3489291ab8c1a1ce434d92aca27b111431792eca24b5d3c38a4b8b8d6a1ccc8924b4b89261c5638a8b4b17161a845b890ff16ce2e3cba88b8c96cf150435591f296971c5487f91e5171a2d2c3508b710d361ce49548b7b1076174c89e974a8e2b1c545a5410382060b8c54dc44908961d0a38ac6a116e22d9c28384a50ffa2e3430c8a9b098e0f4429a924f16f611ac220844d10762d6c409849910fa2e2c8d58715171d493e5c685350c3211442354a9b971a1a649fd8a9a971b1a845b88b8d249e2e3c2a086ab16ce129434893150a0e2decbac87fd10ca131c95583d128262d2abacd24f171e1a845b897538d56150487f974d8c5e1c6aacbc18527d1493e5c6924f23e22e2a927c6f90d422dc410d974d070e1c9c169849916b65d6443688650f46479424d8b4b089a493c06081e5205e09dc2ed883b16f61874acb93e8ae9b1ad4ba94ae989ba4362485c39323c11a865b3975b12162e3435c86a1171e150cba6975f15d22deabafd75b12162e34297849316952ba6b31881310fa1c6c3568ae892175d6c4858b4b2ebe2e3cbb1886523ca43fc428968716f55d8e9c08b669217124cbad46a18d42242abadcb5b2eb6449c5bd57618a7a4c52baec2df0d32214abadcb672e9a5d74bb08ae90e320e4429e975b171a0e8429a90beaebb2d2c5b38ae92e9a5d74bb0cb8f2ebf47c4485575d8d5a14f48da575b8a7a478c37f8876aeaf05bc043843509115d5620284889217242c5c586bd2ea7543cbaa490b9716242c0f2974f1696086c393924f8932493c5ad4b83868a55c2485cb8b05a60e1c37c89091216086c393974f16965d4c5c6945516f65d5cbac886d10d61e8c3ef849916b6123424380c10192079c0ef902f04ee1874241855d0d121a1c68991ad1706141408b868f16ce046425384caaeb318043848b66aeaf1134baac49916b55d4e5c597518e66086aba7c49b17155d36ba6862517155d36317974ba3e22e3aa6fc6b50e61093612694dea94703bc94e94a301a105160a2813f0d725132ba4c439008a01440779224a0df0ebc837539989de1222970d3990cee4e4287bc6f3256a12ac970485790ae14cc87b5653825a07223a1c7430f1a05ea9c8d653272147d631b91f4ae8f12ac2a29204ae8b569441289c0ae871ffc3e0475581f61d52ba0c44510715cfe2558fc2ac7310acb1c46578a7a195a09cc06d027159fe305967e8a971aac2a553798d2a4de2b66c6a92d995cd63079674a2731a5489c55258412549242bc53306fa063c1b786772e6a215ab9ec0510911511e0269446ae77054c3aa56ed85ce5bb493957398c3655aa9b3c4a726ce1c042e585cd10aa203c882566d8d7659b2396c39f0e595cde951857a89cf013c02584e69867129c2528c32ae6b179438b573381221e2ab98c0bf05515cbea26813eae5b4794b3153f382964fcab95c18503d14fce07d93f2ae5309ec1ac427d84fa1e2ab84c6bf2e115c9e29e8c16ae4b) (ReplayFast.packedGroup 6 0x530a63ccd2d049a31e465a94d8995f34a42608caea9b3157461094f71aed31e6696824d187e17c42f0855f2282533417c97d9052e538c23794d9184e2c645d9823b18f153662f885e108de5f74a6c97c3196d5366a6c97c31a76369c026825302ae5942be1d7d307b25f0abeecc83190e130463857d98bd2178461f865103295f4e2ae8cb518415f0e65a8bb2af7730fc9454d2d8dba330e0ca8c3f2f85093661f8de50dba30fc6d7855f0ac6372c6618245049a351c04197bb1d425f62661c5f30bc209ac13782ab187e372c6d785f30bc209bc13582ad187e34b40e08cc29a5b30fc1328d470abe5f4a126cc3f1b5e372c214803d0abe158c1228d47009a5f74bdd97df06aa3a8417c8313198634b40ab84c1049a266406a8086afbf30fc2af81692fb15f762af89deafb717842f982410bd2021c16c83daafb3330cbe9c4c12fa55f5e39c819493bf23ac11d89de9af735ec69a4195832a229ca6683130e763652bddcc3f1b210656bdd8194afab37946d8856b1a5d06560ca855f0ac609bc1228c3f0aba37946d88d2f1a9215ac62d823b1669065661f855d1bca36c46978d590ad60b4c62f4191832206548d64d7f8be617841584cb59afe35dc2608cb4af8b17cc34497c498f334ec2318c78afa7309c11d8b18a96b17a42f08652a5b3077c8a14c3f987e4b6436d86df16320e9ca5a97d3164530fe96c86db0dbe157c2b18273048a0e9c6a4823b184e52d461f97d38a0e3732a5ac6db0dbe52d433d868703ba13f296cd7d50db617cc9b8823d1b41370636d82730cf615742af867325b23704be957d58db61b7c139835502da52d2be9c5e90bc2194436d8652a97f52fc66257d18be6178415657cf8bc217cc15557cd80fa02040fe5229808609a491457cb8abe15842788416af9303d4bde57c79a3e15ac69d54a98abe158ca545265a4ca2702be2d32f06dd5f0e2f485e10c995f062f485e10ca11ede0e387b6a5cb4b9463049a784da269c21e8474af6f158c2b097b6af7f0b8418157bd83ba07f2bddc8a70e754a6633d86870d121a0433981dd03b24a62bdcc55d0abe01fc03e85c68f6f06ec973434f869e1edc9de57b7831247fa6aec6431ab133f66ae8cfc9aaf355c6ea57b586ea0c7abd9cd2b0ad636a2bd8c5f10aba17842b0847107d9362e0868d8aaf5f10f42e357ad8c0246faba7c39305a640fab9ecfbd0a9e43b2a90cfbd0aa243929d4d05721820ebc7de50d785a6415a808c5df2a413cfe9d487009d430c541aa4ae98b86171404349219d4211f486b48f395d23d02463c0572e7916be86e847d1d5114be02b80510a5e24848f889110b5e241cba745af9222126c479452f80da01c428985af12325eb4463852f1205231e2d789192f5a14f429a805500a643b48088f3f0dba41dc19888c6af5b5eb4479543d80ae014ca1e45af80ae014c2d789032dd250f6258943cae9f126447b559f8d7a12c4b9b49078c7a567a2d7c05700a216bc24488f68b5f015c2238499122247c4490862d25da46fc47f8605120e16bcba757ad80ae0144244849311ed5eae90086a0ae9f1a84354976111f55ba6038806d0a255b3631b805700a2567e226848aaa5f1d1c4e046bb8c721aecb12538d8c6e1794326535f886a121a894d59d2252567a632c5b32a59269e021952e916310d445884f1005e104a3d9c26522e914062a0853d185d0676356839124c5066e3d9938d26be066c0ce85010a823102280c37d031e15044d389ab050d066e0cd819d98d227b44f4885683375b3422b850114fe1ae422b8501222e066c44b819d113246b425886fb0d36319434656cdad9a150c0cc896b180e25b41bd8286ad9b150c527535fa71a1ecc9af96e92d995cde02980570a0556ce4b6896b00653196ad9805718c95ba654085432d6e293a632c2f318ca56cab66c7b326be2a042a08a64ab6719fcad9535fa71a1ecc9af89ed033227a4ba755d38d565a6a9afd38d0332574c43b874726bd574e2a0854323a62c7c88b8b08a6bf06649af52c3a586030a9afc7032b224d7a9c6c7b3172615042a18b73145a449c5ae43418d5208ec8e9839b10f621e490b87af06825b323d9d5d32ede0e743d98b5d2cf24e323d9c4570c7a121cae9976f073a449c5b987b32dd214cc5c88b690a0e20b45c293250a622d32416c69d105920ceae186170b624a8c3cc482d8b625cda3d9c3f1073a2bac8938b730d660e1c350911b0c5608ec2c5882d10661d1c3d99263153a4ccc5c289c117162e42bb7ca2d1132225c0c7974f86f20a1aae9d5d32e9e5dbc0c7976caedf5dbc29f8a64aedf293ca8784570cfa5dbaba7ca2d2ba7574c35a974eaba756e433e84b12a1e2dcc29f8b5cab730664ae9867f0d1656e2bd4c47f27e14d6e082935a8f73015c3dc57a7831e4432b00c6952c015db688385ed2d655b8e25896e2ae33423c76f84c121350b26b8c806685870b242ea82c2ae870b7c34c83452a71496e315925aa22b18bc88a47bb85c21a4c3dd46298d5e18a2b21c69f0df617c422e9642864b06e419256478df6591c29651bb8d3e1bec25886bd2376441a336c4a50d5619b2b76c6b12dd94c1e2539306ad2f5a5c248564988b2032424851c18dea1c0443688652c925db2334c5550c0a47044e046618cce196c330866910e95626a8697432b8944ee3479588a22b44ecbd3865f2229))))) (q (q (q (ReplayFast.packedGroup 6 0x4e6d58013196e153c0dc8d028027004c61f8d610232096c12b8d5511d6349a009cc3f1ac205540098cd101f6086464182b5023e330c0f042b5987e358417f8d27054235da10cc01319a203ec0258c3f1ac2055408c8c6d0bd215742f080e303c2047c17c82ff1a4e23ac19394c11aaa34ec6d794e30ca2229c19886431b9e2cc459d846105760ad433441e181f6012c61f8d6102aa00e42af85610ee21ddc3be9173083a538c2108da5082e134409b833113be34ea009cc3f1ac2055401c89db1a6a1ddc69f81e1193e01243a787930642349c17f811f0026086204cc5630ac200fc04c4321987e35840aa81e1193e34d43bb81190d1219cc63782f90642047c07e8d2919cd31be61f811911d635542ae8327057234ea0f0cd3f1a6a1ddc4ed8053187e35840aa80390aba07846aa8d5f1a4e010c6c58ce701fa047c17c8327298235dc69d8daf054231e4641875d18dd357e69a87771a7e276c61f8d6102aa00e417f811f000e004c91d41e1987e358408c88eb1a4e542467381e129d934fe06a80dd01c6039c64f8c831a0634de04b94489a6b330c01c89db187e35840aa9173001200143cb8761023236a4a2980ad1a4e320c47581bd038e33f24edc41d085a10844ed8da698df0384a754c3f987e340c2a88da70dba36c261fcc3f19861d7469a8c6f190534d6a758ce7034e36a23dbc0fd0f6d34a60d98da89987038c0738c831a0631be0dd8d76987f34b408c80391a76013461f8cd1029631bc661874f01c6320c34480e901ce3554681826f052e06ec0b6914a997313444224c3f9972366c0b18d3b009a00e461f8d55049e0ae464f81e7027e009c06580d501da340c0a9874f198710b4a7186df1b4d32e661f8d55075e340c6bb81bf1b5132c60ed81fc987f36c413781631a76013401c86db187e36bc1aa86dd04a6369c0ab874f0d1219cc07380e31a06320c14b9144995f1cc41c9819098df094c6378dae98f30134129874e98df1b6c6d8400f801e02b261fc55d0abe107461f88631b5d30fe20e8cb1084a276ebe58da491d71a243398295064253a2431c2710c96171a3dbc153023d06560c091ac832306441c78194832323a44758195070e17cc344823d06e2064450e4195832a36540ca8da10f570de41d041958abe1eac59c855d166a218c2cf88a7167e18144e0886d0ffe0654166864b13b62cf20cac5f30bc215743d58b35114e2cfc431859f187e270443688272b4a084c15681950f6d30fe43187ab18de167c2af8b390aba2cd4347974504265f3c166864b167a18849f0486390c61eac47488eb2f8a0e846b848638f56157c59c855d166a30fc2d08b3d0bd2178443182950ca1218e3d58c79151e157c59c855d166a30fc2d08b3d0e722cfc3d5855f1672157459a85a1167a19ec0ca86730dce14144e0886b0fbe21b441385e90be2178432882cd24ca51c4bc78b0110c62c6263cc7ab187e19ec0ca86730dce51c40ca86890ce60c8c2ae8b35038a5eca61fc7ab187e31be4538b3e987f1eac2ae8b351b22270443688272b4a084c61f855d166a065434486732966368c5474c3f838a375256bc34524c9041e02085630ac2027c083803293bf157c2b182670489276e31086448f57276c1d08d710abe158c12489db074234dc11d81951abe0d1456b87ab0706319a3d5c55f0ac609244ed83a11a6e157411d8c5b24161eaa4edc68925ae157c2b1824913b634dc1b18d3493b7157c4ef823b13b64cba3d5c23b0d4115b6358862b072a56aa126c083010a0d520cac24d032a15b4041808506aa15742b093fb07d9093661f8d2d0abe093463381950ada10cca3893c70cf61a1c616850709f231122d6c7ab1a0d15b6a5c8194849b0654a388c3f251606542ae859304990c96217842d1b95093639d8c3f064a31bc166826f049a15b42d68db48adb10942118dca849b157c2ae8c5b0d1e181439d86411a5a30fc1269235032a0f441a189c110da21c4413874b0ada16ac40b8c790abe157462d8b390be649941c3838926e21a8263cc9dd13b20d0c1aa814900ce07dc1dd4c6f987e5f02192c73b1a5a30fc9e385ad064a34b461f824d032a17a42f886890aba17842b086730ca209bca5c808306aa0fb42388551228a1eaa192c5e90bc230fc39d81950ca209bc69694b901060d5412686890ce615443d581bf0649272e2ae85610a620fb23d5ccf30b0a345a327c45f07d916b62a68dba849b0654a3897bb04d61b7445394cd0626084c0ca83d11a5a30fc2af873b06a6093428589f518ce2cfcbed8433278e08ec2a68d428a17181434783059e262702126c55d04d6533418981951a5a30fc2af89cd18b65f6c2198d7b1b21065663c8195062653320cacc79032a30fc1a185e90aba17846948b35049a046418a8ea115a609bc16f864f0e72318434987ab0609093666186dd198615746948b350abe316c4e58d2d187e48d4a708c79049a06543208c21196234fc2858c6f1972131425f8dc30e1e31849c085ad10d620dc9aa879305be32ba285c4c10a1632ec9e281f7037e32aa69fccb1196e369c0ab8da9278a07dc0df8d02996310ac2188da6995f530c65794f51a7e130465854c39a4e53d469d4ea182d23a82696c55f0ac65282694ccc30d0e31e412697d70be232d429285372f6532d62f885e12f1d31e663c94d718f234b46bf81c3036a) (ReplayFast.packedGroup 6 0x22b64568ce72702219447ed0ff0726472431796af23c61aac47e827b241d23f648488fd2426150c47a4ce78c2235b266cc6a92d5d22b646f88ad0d2201cc03b82db2d3e33c448648ad915a01148e988770e8e470c2bc8cd9008a00fc2288cdf8c1e11ba66cc9c1127d335611d819c915b336466a839119be339c456862f22020b34678c3792bd9339e1c886ad0d224f5416e82df28b2221a66fc6ad0d22228448082df27a9336635686910d3e33541c888db12024f5416e837f2d693356348969e99070b7c6414cd3a32e5bca665c48127e1232624d88c8997f3af42a88eec996f010402195ed063a0b341a19264995f1ce4bd14cab8c461912242c60d0909327e29e958524cd27ae021804513d5326e34a975e991b067411887bc8eab012c3aa4c878c4618049844c8580964afa641c555227d3206300870498e706cc88b4c718d2259ea4f5c69d2661270e30e82ac921f14fc86a48e18d7a4f622c8c6952565121639c956a87d3521c09642cb91c2380c165804d1e1e3cec30e86110c2e16447a183e9121e12144a443e98596185c30e8f3b07d23cdc79d804d1e1e0b2c30886170b223d0c30e88e11c061214231894891c30b2c0268f0f1e76187415286110c2e3c242c88f43090a23844e1459184ce10dc2c885c6921f10cc2318f3691c315ac79b886188660fa2165c0491cae0b2c07580ef00fa013478791752546082c156459587623c82165c0491cae01347878f3b19b63364639848304160b2c8ba448598e2190c78c42cb9e7601347878c810b223d0c66d80491cae31cc208859519b2120c13b848510c2098c78c86510c8626a447086b3059627ac8eb950f121e0e1c91b42cb809201341cd862f059645e43914c819e7601347878cdb0092395c6398cd90906082c1244c73819e00ac01480a10146458cb10841498e319040268f0f0092395c13194ce98df514c5f3d3f72a1116d690091972ee5086635885b4822f11fc23e90c680c301840738117036a070c687411780c2045c0d180e717ce31ba08bc06101ce1a1c3448117043231bc3438689022e018406e8219037a3282637c0dd19292f9e030803f01aa1a1c34480510432045c0ca92dc843300fc2b185610431218e00683d10ad65f1c690833119950186071806110c6321433d85e90be21a1c2af856117ce13f421a8415091a039c63a867b0bd2077c6578c8097cf323433d86890d02157c339929b086a1534643406181ce31d45f38061191930fe3be813480c3218c6428c7301ce31d403080d50cf61a1c61f966f09f930fe63880fb001a0f4433d86890d02157c339929b086a5f7464384d90a19218e6398c3f191a137463880fb001a0efc23d8862987f039c63a8be783723222247c48f1089277e26c81349397018402f87d70b51218e02e8061026a1e0c3f283f88c9f4e7caa34013884a45ca006c01328e20032192c0ef2a2d0036a69800c8227044c3a742439a5a041e027804d1a79033665b8db6801b004c006864f020e03340da97b0819b01142f485f10aba164cbd88ce7090e033204bc097013e0742083c00d002651c43278107034e06f40dc89cb2972020c0428433064a03b402880450cf617a42f985630ac233540fe803303be076c93d94c70e621e4c1218be71a8630fc6e38cd91bba367c65f8253066e00dc07181572581193e00689df194206fc64d4107ad22004a006cc9f13be004c2ae8561192a558400640b18aba157c431400d9a2e003467882590076157c2b1842f0c9e51c468580b119ea320c07481070f2a54c466394a119e64ef417c9176820f041c66f875f1a1e15742b094db07da31d422f808d2af102c62b080b101c631d42ae94db1a1d02c60068cf1295233cc077864f28e2342c0838d17085e096401d8051008a17cc34485630ac202c463a8097006603e40828cc702a2511c19b83311a0233dc1378ea105b60dbc39b83a0816333cc0268cdf1a2e10bc6788259007615742b0808d01621d3c3ae954f07d902c666f808d19e651c46858151198e31bc22f917705f202c2327cd17085e32ac6698c7501c6340c327815502ae33dcba48d0a8c9f003467894a919e6013468b8259007601142ae85610e9e1d746938cdf0c9e551a693d4a919e603bc02885630ac2027c6c58033198e03e4a2383372a2e3402681ccd3001a5f42669c0510ac2158c0228097006603ac343868929aa032c6698195022d334e2f485f10abe04f4b0c4c838cf619cc28286e6801b334c68b855d0ac209aca6694d705f232aca388d0b02ae320ca6d8039085e31d4071800d18f2090c6794c838be2320a673c5630ac2014404b8ce6993f004ca388c9e99cf00cc343868903b6075c08b4cd580a21a1c34481fd19aa076c08b4c9f80265a4494549cb939647fa4efc0130abe327c23b917113bd33560fe819582fe065264fc013193e02fc6374c9f993e31ba669d47119a319ec33986e68eab052c3aa4cc382c25ef265bcdc309b6335a64fd47108be4fc461f4c83a61631be2ae856107d931b66ae8de4987f321c2a68c8c97cf064433d86870abe45c4281925717cd277e23f847d1b75276e34793d28f2752ac3c984d509b2334a3c9cdb509ba3352230c16127290266029810d01310c8621a97ca857719ec343805300ae13fa15ac1010269086602893628027004c6d4410780a2041a0f0c8a70a6d)) (q (ReplayFast.packedGroup 6 0x5b2a678c6912ea1262e347898a92fb17dc4be496f8bfe25ba1bbc04f06ed339e302913a996f1a4cbdf4c9381da4b622cec5ed0b39319622694c493e31a54bb347f38c0e1fca1cac3952dd927ae2a0930493d31a7c8a3400b8296002a424c2ed109101e634f807893c70e74adc49d589665bba4e3c69f267126ee34f931e93331a7ca2f431f8d3e0c7a165c04b0595263e0eb948e93171bbc9a64985806256da4bec5e7203d25d61bf958e8c431884801496f8c4247f24b5c63725712556a5c9154928f1a7c8a2492d8dde58aa492c6f32c5124763059562922b0dfcaed490dac2a5812484c3912b4d029e2f880a6806b1ab487a4011802e10f4138924a801703ec08f400588c6002c3af80af000a004401a4905878e5582480c46311710fe60a580fb09ba0fe4a6848f98e8e444c170941d0b9e0d62477c6ab2ac923a634d91a08e2f1a6c38b48e58af227b227fc6b909fd20a688488292271237eba5919716cd08061008c6e86471a7c19148db8da21b14a2648c581da450a3f2c60f290516de2db92688edb150c29d8a7286ef10941bb4113806e044a1fcc76d0fca030c00883f8918300dc0718750917b109c01e80e702b21d3a139c0170cfa1b848a78273262522e606f9546916f109c21790c8915f00e401b8dee912f0af415c9004911739e473782b71d19212634f97b48e23133c7d583ab1f29133e1d8906e8993005c33f868b2e6e5bbc019449582c620ac34f814486ef00ec9d0407986ee44ba03bc4cf0cba132203ac5cd0e0901ce00b8087244a09c437140458c1616f43cc4043802e014c92f4041865e53ea01fce3908c642b201ac03d08c6109c975401b8bbe17bc1584017803623e4039807705b600d400b401b8082005c03a8073008a01dc03c9333003648ba01ac37f2bd9006e00d80350082247490588e8806b236c00b401b8e2201044f88017008a4ccc00d88f913c5006e169864100e601dc16d8711138e17fc00d859f0e22239402089f1006a57144249113007e1b6c89a403f8e22005c649979e806b1c4424c896e80371c444728077003645d402089f12be627542d0823b1fdd005e00b8035111624944778499128d00d6039807711de0b6c01f8043008a187445482ac803b4ab4a0f40179116005c477849b12d5005e01a8387092a01cc03c888b112e005c067803f003a01147048415022e118c6f5847b1bd112561c388971116006c00e807700f211fc23e82bf1c12091420a900a806b1254477871113c6182401a957d121a01cc477807705b633c2454c5f908dd222e4458897808223bc4f4803500e601dc16d80410e2227c4a0f886522425434678891c9117225c169888a91431ad48eb489b872a55f244bc88b059a23bc01f804311360aa444b803511de1c444f1889d8d265a4a44dc8ef071e237a44bc3791219222e01a88ef0e2201d4039807705b6222c4f1889706aa23941a2838f20320e74ab98914912f1c4444d888b806a1ad444b8601283e21c43a5889d07660d14445863d23ae55f4462489d8c7a0e1ca6f48978d6a00d4477889d2ada2434a3e8896913b23bc01a834511bd221e17f8f68806b221c02088c1115222741c78077003645d431e88ef11720b4c38888bd006a1ad4a3e88a10f3a20bc45795c3116d22a647788b9093222a2477c04111de23e446048fd871655f2477c711008223f447789f091fb01142bc804100ea01cc01f807700f21a4c47c922f1332181447e89550c1e5cd44ba97511376114423748fd808201dc03a807300f201142bc922f0c0a0644349870110ca4484a86891d09265dac4ba91db137523e638888ef8e6e23ba417c27b24b51c460398077070a57b446482da822f045c74a847b1d2501a630d8710808301cc03b806905b620bc02047858bfe0e4c31791fd234a4722020c04100d201cc02180770f0a0b6c47c8fce8f0b1e1403482d313c501063c2806913c60b4c47c878500d2278c03980410086011403b82db07263b4447e88bd05fe0ecc4f587cd138e1ffc2ff978d195523f6039807700d20b6c3c289e32e9e1c6446d83a091f301a438c873a84830b849f5406991f21e1446495ed0c220b3403482410c9623f4140891491fb232431787850082006c0218077073223f445e831d22ea23941a187bd0d5a56ac4ea48fd84f60e64317878505c254349f587c10d4e1aa43d1926d13a92326306869b119123e63178785070a23e413d918511c923e63c28db291eb0bfc76848c98e721c4a417c3852bd91e163c28641105e232441787850c0222b447c88fd08a21134480890911e923f6417861d27712326039803f008601dc30e828105b60ab2455c601115920be3c288ab105d22b61cc8cf2915721dc3a3974b093624b2417c78523a623223c2c98f0082010c455869f105e22ac02293330c221e1430488ad120a18bc1c9868f2afe1ab446248ad8f0a18241c9837f048209dc88a48ab915a22ac3c286090e02219467388fc91571a4c455495b8d5615049844785915a1e144c7892d072601144ad86050af226124adc8ab0d26256c97e969a92b700fc02297350d52256c4c5957d237e157c31988f92b3625f249fc63318c923be30880688f0b010c022898f0c221e1467a893f07261a3c3028cb706e64f2c4774cf580860114308803f06fe57bc2374cf384f644524c7c8ad131d242634885492d95) (q (ReplayFast.packedGroup 6 0x2c3bb87610f2e088410f805f001d4ae612f803902aa509a7a4d3cd057a3d22959c28b053a120a958c47d0b1e1dbc1fd52ad807253723b2c41f077e11f4a8a83fb0fd61d92286c4db01f6143294cc16f0a2523be170869311dd21361c5884ca2174a8c133910a9fb33f6483482ff1dc94a5e1068244a52b4a6c8dd8416a527153c7a6528b9e8a0cdc80a4a8f85c20b9c5474b1d8d5a1aa43558b1ca4f72ddc29c8b80a4db03bc04352699bf238ac17f8e18903320642a9525f80aa099c043525b8a0a5962562c53d0a822b1292bcad10a722b22929c6950d322b4a2b7c6950add492e35990f6a3134624884523ba71e48de24d922589322d02531ca6314e614e45344a638a8214f453151ff8d7247fa90fcfb11c2e54f473351ffad1e1b828fec6ad067547de1e880768fe7167c3f951cda382294c29f8a68a383150c2a08a46a37f495c92951bb805e00c417b51b98a8614f452451b784762b9a8d8c56b08564f128d6caef05be2a828d4c5cd0cba145a8d2c6932d3d3f567ea905b05fe3b6a8d0cd03101d45e62588684a2c70b841ac4e6f88b639ba03dc07b06a945563d69392a2a718acb54514f967a126c580514ba2ea099413386e2a28f129c916854d228b0f64958937889933c3c264513f87221ab417389092aa62194382466d8d320b84336513b8c12519c95a512f83da07c40fc814299a7334c5b34fe784fe3f9a894c3c707d54456137826b0551442e18f82ef22e943d601b80e122e543560719546a1930dbca20868905ea37a2863c533264d41beb7191168ba3174c2e896dc82fb04040be501f80aa08146da50198aba1a7434650059e2614f4b5550038c2e1e627b4c16b2a95277e08089de9e770e840f547238d5a3c4c409853d0de2129c28b85d30bae1c8cbae88769e6f14f49c34f138a7a21f49c34f0f90c2542cb3584f89e130e2c8e04eed84f61894169860126a21f0443697290cbe5bca762c38b1a753b0e1c288c89c7f183439c94829bef54dc04594369bcb442ca9b4bcb850602d40c0927a929f09c41318bca909b0edc4a7884c8d4b0dccac8828105da1a9430b822d2bbd34ee330827b0dde180431282d30e0a21b443288710f461ffc41c91210e9640bc16295c506ba0edc1d980dd08f2094cb0649d98c1616f432849d38de65d0205bc0b71bc9273e3618884937f00dc01d803d00723b146f884691d8526ce348896725f65bca4d1c26b06a921a61c6919b10ee444c3a387030cbe21a24c4c38b28c925061c8946e91b34b5c8ab82f51abd22d61c891c8910b45acade483d8aee3dc23f9c3430dd11ea61cd8d3a831b1ea40c689b311b2274c29987ef8c361c5a3d4c8d9070a274a0c6c18d0d421fbc45a82e1007600e44c484a70d32583c3d483068fdf23644e993fb0706250424d88c9139d063646c89d306fa186c4c4818d27f650643f789411dda181c4df418d91b2274c140837d006e00f401c88b50fe6250405f8535031a37dc71f950727c51fce46c89d31312129c34c960f10021fc401b803d088a11943019485139d1fbe46c89d306fa1fcc01b803d27f6250422284650fda47943f787df110a259cae6865b02ea4b4c46487331b9609dc4e789d9107a268a3f9c8d913a64fec4a08037007644dc4df87f313113bb6176937292cf129cb0748d9910a00ec01e803911b225044c486910a1626fc6d588b5270221ac3ef87a72c1e19ac18348d991b2259c3048eed0fe221b478748258c0a27044128f089ddb00dc01e95e091b300dc01e8f131282182446c8eed136523664c484571e26250430488d9139e18dc01d803d00721a44380886d10d6209c3ef87a70ae613344df866b060e22d4243954d26653c4e78989890d22129cb0787df2c393c2601d803d0d1e15ca46cc8d90936250246ccf0913122364789d32b13652366253960f25f600f401d850b137e3c4c4a0864111b21a84b798693267622d2789c64111b21a843008037007a111423287ed0fe2479443692ab0cba1a4c28e88b502ea564246cc9cf0c02236490d88711e1f1c04784c69113113bb622287052352119246cd27311b13a861989612832b091c12480850062105200bc01703293a5600b92989b83005c6e04e93802e5eda574c01715d13a3600b91ba9cdf005cb214e57802e559a3dcc0170f71380600b91289bd7005cbab4857802e215a6f4c01726d9379600b96fc850f005c1434ddd802e51ca6e5c0172c89371e00b96829b77005c9fc4db7802e56ea6dac0172b4136ce00b948c9b63005c90f4daf802e4ffa6d5c017292d36a600b940e9b4f005c9124da5802e47da0c4c0170311064e00b81929b47005ca2e4da1802e46e26cfc01727bd366e00b93e69b17005c9e14d7b802e4a526bbc017252d217e00b885e9adb005c9494d61802e492a421c0171085357e00b91cc9abb005c8db4d55802e46b242ec01710b9350e00b91528067005c0194087802e021a420c62f108134fe2318e009a7b47c40ec83a69a7708ec2a54d358c6a0e9a342c6f92d7918a600b868505ea0bcc140936c86db060c1ce836c8a9718a48d8854a9a5b155434b82df10a517562e785d52eea1c02694c4b70962106a693d7752de5348631c82448267053c099479d87161e7268bc6952ed5342e37793669a071bcc98346698dde19a2680c03b2f2933d634a979090831aac4204cf38d22) (ReplayFast.packedGroup 6 0x3c4612582471fc9382e7308e0a9c8305340ac8f110c863c8a710ce411c413bee026804b1df533860748ce09be300e401d80371be13e0e10682f69ee7122421a84169ed7190c7d4400f85fe003a45bc421116d37166e2825704be3f7a78ac49b143e27ec44e8a409e1b096c1278f729e0b15847fa4f019dfa190c7824eff9f06190c7dd4ed5829e0064a0b8f6a9b93012c6e44ecb8c8657ec6f944178c7a12342448455082d375e0258dd69d7f0ec41d78ed49d67551435e8e091d6532e60a98cb89d6745c42814eaf8df21c941b0868c9cc3097412a825b194e3f4a720c6431c81397e3218fae9cab3954821841f2091395621584252081382e6538e0a9ca7158c3464ca7994e3f9270dc427085e410a705c25704be3f32702ceb50c863afa6f9cf7b0c863e4a6f3d5fb2069377e0c580329bb7109433c4dd7809e01347864dc9809a012472a4dc59fa2096483c4dbd80aa098c0434db9a746382a6d6d159085e1084a918fb2996303b40b08cb09b1b54dc9e68e049b0f126c24c89289b03153c2a8904e9ae7153ca1748618876218423a45a58c8248ec24d84992e2a16945d141258072049204fc09f03ca067a6b3c0e301ce385a6b2c08b2a3935160aa815302963bfa020ce611ca6010472f4d1980a249b268ac055010d344624d93f09a1b3e547d88f751e9a05549184d098e761ad4a874d05885e108486f4cff9be6389c6fe8e1b0dba3a8470e4cf99cf64fc47134ced84d209bc18e4ceb8d3e0d443734ce181ce038c7074cc981ce332266dc49b093228ca664c0e301ba379a65eccbd1d8d330678883ad1e2932f61d68eca997305640a68eae995b153c82a40eb80a203ac0434ca59dee3d14861928b2c25328e2f185f508e125ce0a98972992f015c2198086991f4a5c8a0914898ff1be40a18725289931de07b8086987f1544871413781f604da4b9c15702963c0245ec14d02b63aca009c04f00251d46086814286031dcc45e42cb8c1e47ea061c617015f1a748914001815e153c18080af0002030c92186fb0dee330407385511b92374c21a816b035a1d440e18ced0a6e144c64786d90dba117c2788ddf1ace22e416585ab82b238343af4301815e030c92183010a9e154436e8dc8860302bc180854f1acd0c06057854f060202bc0a980390002030c92180e70aa237246e984351b1a071c0d98c8f19da16ac3af85130db205946ef82cb1c1916ae48090d5282a36b2180c0af000213442a785511b92374c2788cdb1b1a03ec0a981c70366323c676808d026a1e2c9f9877f06021d743b9890121aa4b2409040af8002030c9218d0d1a2216ac05780e318ee071c67f4961958a495a2d5c435029216aca8c8cc88b57053c36e8cf8815f10d468a80af199213c40b28512815f02bc21a85ab12c210bc36c8d1892c3012c33c8cad038606b42898c7719c21344a1d8101187d19e602580390e8a1df465c85128b57012c05786fb0df21bdc0b58cad00721b6428885371a32495422f842f08ee327466e4001818616ac000854f1a21000663f85f50bd6121c37d86f90b5646fc26880c32486153c684847b0cf225cc05780010dba33e40aa8cad038a33fa057c6d90dba346412f8cf8800311ec210804f0a9e00043a7874512c21d743f0849b015e0cac1998c77077a549c6824973992e038ca6a8c7692c3108402786fb0dee4cec66e46798df61be44b0853d12e516ae63f85f50bd6121c06192430df61be433c86f71a2a36f40738dd3265e1b746b381590db2165c6ef825f0a6e117c3a885ab193b190439d4751807200dc66081c3191d16ae210804f0ea233743eb847d0b5632942c294f11a8931fe2fa85eb090e030c341867909f2495468a85511b91030e06186fb0df217d42f58c9d0a9a46fc651816f18fd328e6e281bf1b0132760618c9d191637249848dd2993b374c37d85f50bc61bdc29b81bd08dd322e0b7954a98ff4d7c28940c39bb64c4c98f86f90bea178c37b873b1ae6487432581db03aa31fc6c381bb036e11c499c8dd3197a375c6458ca319d613c436e80e3011a11fc0618db91aca4ae43b54c7f8df61bdc0df81bd1b1a31fc64e97a92677117c29b4d738dee1be439d8d73263e1a0c33c97370bea17ac2f1932f0ca213e42d98ae922e24d0499cc6fb0dee14dc6e9854d1b894cc60da82aea65f1be42f585e30dee1cec36c8650a62719e4341850309fa10d4b9b86f90bd6178c37b8ddb0e761b6432882d71ac135ce2fa85eb091a4c7c98981df1ae61be437e823c9bb75a246ed4d739b3a06fc6b9531f8d0619e40b0816f09f94c4e2fa85eb29f21232984c1bf279d4c1e1cc839b15c94c165c092fd87122cb297dc6eb0a7a4a4e582913f16ad48c62139230a0fb17842f8846e9a1b34542a68d0c9ff311f42c7876f06653fbe34f83110d193dd6027804d1ee93f967f78fe504ba093c7fc4fe59fde3f9412990249fdf094412f825b1fdd3846102916e9c1b097cb1a4dfba046190c83e4defa5263d9a1a7ce0d1bde37ec7088e0b02960cc412882ff069d4bae5d08baf2cc62f1296cc42107f311ec1fc52cd9c96118c86840698e661a6c03487330d3606fc9c545af8b5e11fc23d8e9a800b109c00252c18c7a5dfa2e8c5d12d494afe25592cd2e8d493e39b924ea34735748d147618d26461a110c55d0c2e17ea10fc69f2d71017e9ab91d2801f)))) (q (q (ReplayFast.packedGroup 6 0x29436e86c30e66190436c86cf19161be43938887018621349ce885f29aa06c48eb918b06e23e6c15182471d9239b401c85a490bf001c05286dd0d861ccc36c86cf1916330c42f86d9273a0e7ca2094ef22ea428a42fccc3000e029436e86c30e66190436c86cf19161be4393884d070e4e74a3e918b19fa073429b845710be4d7c5158291252a379c3218fc919fe3bb47f94cff89362a42661c007014a1b7436187330c821b643678c8b109a4e7463ad4d519b607a463a918b19f921369ce91310c8207cc94c966f19864bd40de8fb32cca462c123884d05f20b4c78b8ecd20423a847f54c8ba73a1904a87918b1916047c6a2818f19fd351632093b719ff3ebc91d4c8ba9be543ca6a85e922621be40b7966f0346513c0f84887acd61d949fa485fa2c20c743448290814b001c37c86c30d9e322c0b58f690a2601c4052861d08de17c4af78453089e273c8b58223006502963209131273a0b6c320800722624e7470d94df191605ac3dc851310be107436c966d1ed2030c39986cf0dba1be46a282a9014a31d44e791411fca375c6c68ce119fe06b477f8e41110e379a6c6cdd7014a068467fd5910b49322e3209131273a0b6c003864122624e7470d94df191636340e4861d0d9e1b0c36e86d90df2479c6a28c9519c247a4141827f18ea04542379175083210e4a918fe51bae144c0368033078e3c1417c8cff1bce10bc443c643110d322e36c80070d861ccc64581c903a614dc0c2818f22624e743208e1b1b5b0e7ca6f4c8b8c8244c49ce8e1b29be322c94c816f198607f40618df5086a4bd47d991d7048e437a67fcfe519c210647028ecb1b5a4ab467f485f90be28aa70dc2db18fd363630e939d2262322c237885f85b63252003c0070db2217c14d81c71aad217e9ce9131000e19041bf82db10bd1d9621c95be814b00f401b8e20800f001c0d780a481a310e41e38172814b034400386cf0d861d9405281b308d90296898873106c6187437c80a50c824e7416d81150872144c03681b326563f4c98580a700623f347d483ea9a7712746dc88868ecb06cca1840d18c824e7489882db0d9e1b0c37c8007022a1b643b2863d2a1e41b4a8b80c3091a3a440684765800e06ac39986cf0db21d943938c750df241b46fa80c306c64e741b8824721c51d968988007034a1d94690c1650ea11d96b4a8cda86e34bd4b3695f3082600c48ba40d19f9a56d469d4007800e0344393863d017e53540dd81ed19b5034637c80d129be44c400382930df20a9c2fd81bb0db24e7439986dd06e20de41cf4371854e0a4c150829b0df21d940f4844d08ae120c29b966d03823bfc1238db91d9a3f2c7a9902104023faa1a7d63b121a0ebc834411f8a6e3c8c77f40078df2001c068c1652a22050a020c2051a41001e00387270bde1be436c86c30d9e4e7402085df0c8244c416d82ad018634ec34583710c7a4d8439980d103d60dfc73040d182de07f41bf81f129ca556a020c5df0bde19049ce913105b60ab431e863905461c9c36786c30dba1b6437c8c8b1ed210e46708513029205940f592a301a23f946eb8041023e117c1a78d8d1bf70ebc1d88e289b1b12746e7434f893a221a08fc4392cd60f9c9879359221a3c12020cdd71fca33844578e051be636b481e87530e8a1dac3be804108fe3d246c640078d9e1b0c36c834f01864e7489886f90c82001c30e846f08a20dfc81240078d9e1b0c3988c750db20d3c9ce873322621be4320837f139e3f1c16d87330d86448c0e585370a2a1b7420c837f0db21b3c7058ce1023e001c6dcc3b10a9e37ea003ce1b110e012c0038dfd0f0e3be2443c49b0a9e373c712411f99c238148ac84191bea37cc780804b01f63b543a987770ebe047c4438db929fa397a891c37906fe44c40f9929902de07f47d9884c9f8f37d41bc837f01864e7437c828f064e3f1caf9845721c70a8c86fcdd70b49428eaf98f72a04b3f1c16d8fcc9f8f34ecaad802d2b693c5614e926e9cc3190478a838b2475382e7058e611f8e09648124d3b843e394a1a7d39d0e661b3c36186dd0db244c437c864119163da421c906d0a26117c30e806d02920594851900302e6164c0178031089e59b48d182db048a3f946eb8731070e0dfc67084870eca0d3c24e8df11b9e437c5028d3b13f1437e2a79268869f33846eb8fe5069e36b46e750a38df20a3c23381caa0db10e4b3583e720060f14147504980fa394a769c36329bd3b2676483b11da5410e1388d18912f225c445429f83d20e7a146c28d053e17ea6f3cde720c135162f085f3055d341e3218f7c992b17949a34c7f8bbe5b5220cccb91a890a8e21a8418851f0a3c1514c7582ca31fa3b2c7270df24a7c0f445ad801a16b464a8d070eca31d2820c61d08e140f681e83ab07623e9a81ed03d075a3e1281ac5550aae316a7facd5f09153f267e4901705fe3b227f9c49b15613f7e32190a29fa735749854fd189322c2a78ecf1d20b60cdc7f94fcd8bca588a7d9c08500e237ac0ef950e909b19047c9923b05a621327d7c2d32bf13c8e791963a9ed70eac7b54f238c863c8a7bdc20d04913afe0e5829b039932f675f8cbc910f3ad44438f7a9cdb013c02680491cd937d601c803d006e37d2729d55b2816394a7d4c17f044a00ca75bc38b246d35166a28ead029e3ada7c9c4992e253c8e1d783b120d9) (ReplayFast.packedGroup 6 0x540c4e146198d721864371846d2872410430e96068c331b3c03480a72a8235146518d111995067e1c7838b1411029e651850f198650c46a280690c82029c0e58619033e1b4c714419f80d235142878cc31946072c35c811506f2067a30cc6b90d9e1cec08a8ed3033d029e35c80690d361864238837d014e072a47acfcf18ee23d48134e0b8c0233c26f2c6f91a2314440a2406980d232b636e8f72916f11dc732406980d206ecb458069037622da645c3850e7523a670286791e0101a603481b72e7a01a445cc1b7116f1b646568efe8e1b013c64544158e0a1a44b684275891213c40f4406980d2435a08fd2411171029635c8e0b0dc617044828e2280d3190403480a5070a3422052cecb00d21b6423b84d103be07746f28d111f8d01a6765816f0db201a402881df03b603b478f86bd1c121cc40679431005657c42878e57082a092c45b8ef1093e0b4c78b814b0cf101a67658641265e1b64367811f00d239f402984f309da04f46b6868d04ea38247bd80a484eb1cec7c8870d11d2143ca9582f71cae083413a4e7d80d2047c0f840699d961b6432081dd00d21cec2688e7d06fe3b2422f8ed71f8e5ea47f54ed1ab8e164c25985029cab4c2c1158e5480d33b2c0348f1e9a2312646884ecda61e55342814ecb823e072a73ed0550c8643aa72ac3c52b8d075e13f8d7a823f39540eb811f03ca4ea273cce651d4a11fc8764e55830a3952711c5930a0537967118f171d9a379473c4e659c963bcc7528de51e8138b67168fc89cbb399475d8f031c2a37966f288449cab1444287811f1caa014c0ea84f1035e03dc0438e7d1e923df49668e5c9cfb3ef472e845f259a3b2c2e094689cbb16bc7168db89cab06940d781ab023e332c7de8f191d4a43b4725954d259a54ea665c4d108be332a705c6b90cea440c2814db9a0b2412c67c4ccb85a63b5a63bcf1b27e63b421e1c3270559065679c903e823f06540f281d71e3e1af4a8787312db653542ef85ed08e21b64399811e832b06940ca41e389120c3c922419583561ae43678195091213ac205851103c50c3e2f885e90919078e99786cf0912015c21a86d9035e3bf463b4195835e1b6407b83c30a22143c187932f03c639740ca84eb261e3bfc6dc8e54994f329c705419583c60d8cb9b8503002e021c3468efd081e46ec10f819504e90f0e0d785110db2143c187932f03c603dc23683c309d61b6422f81e31cba3bfc73e83b119950f0eb9b8503010e0f0c77e430f861e13cc0f7430f8d9e144436c850f035e03dc0f7805309da005c0438fd30df238243428f7f1ef60c3c13a4f7f83063c1477ec06f02fe060400b80330d1a083410482749d6b09d4187952a9bb710648b38f871dfa3ad46ed8f7e9e3f190478f4ed79c463c5c73c8ecd1dae21127e9c6411fa13c7e3678fd09daf532c3bf4ccb9c46415473c8ccb208d1c463888f889cfb3c7c73e8ed720f241c47e990769cab39e47668f1720aa411c72a83f882fb02440be4d8dabca50c42f18d8c9fd7190c7514fd3884a0fe27e8d3270e7538b6a5383b127e238b27e4ce6727e2385a7c8c3830e750eae83d905707564302327c0e30c9d2e7e5cf90589eef3f247e697929edf3aa49f88e4c9e934ba421c8f492cd534463218d111d453c667798ea521b2415c7a090ed01b64b62723ce4708c6433a2cac5951e313d2e81e902320d60ebc7c84ebd9e963e4475e8f6f04023dda7e5d54103953f267e682ad0bde121a5c7c5610abe17c42f48b8e9f8f190c7244f43874207b2778cecd0c863bc277acf190c863d0a767cecf0c863bd27d9d0330c86429a7d7d2a304920bbc18f4fa982a63b5a555caab0b422ab2115c22b20053de67bc8f9504023dc22bfc2250afd39ee06e80e91cf5027604e89869f3f59ac3b2828f287d001e003821a9efb487c7df4ed982a6056476c4f738dbe38a27b5cda922913d5680c95c69ea705c42894f5181b2037c6f642c9893212741644f4988da18649748471089e0faa7a3c1bd2b95342e3488d0a9e730eb48134e219c423fc2786cfb11c2e3e247a68f0d246134366868e169e47354c6d44ef98c3a0aba776c2511ffd3b5634d938a9d9714dc7144ec9870e0e74750cf93246e22747e882d31cc30d14ab64e5fa59a3a949f88e4a9c8303cc0394e29a0ae190c877472d8d6a1cb2713c2d3205d3896898966e9c4301346fa8e27208a409c7aa82512461225e1c28536911703bc03940a5912e222c052903a9c3b45347c44e1ba5ba1222707c5311695383674880a709191d1602580390e9e1d143b9877d001653ec1a28e1d09863d3a6f3cf6b1f0e3d1c7078e0d0ebe551a6c6c46d2872113421c89550786121a656cdb9195922a62f388a89a8b51c463a4d07819e07a2661c46d0056114c7a84c8b80963ce263ac5e10be211aa443c3ab1ef9217e6838f9e909b4b44a6f40a5857e3faa003c0a5017e001a2d2c27f10b90dc66d4916082bf04140af409d8eca0882003c0a5000e1be432086d90dba1b3c898939d2dd20dc40d481b50b4a1c9c63a816b0f721b3c36184870bca17c404e845505b6273c8b593170065169639981c303521904904918b023d0dc6b74864122624e7439986cf0d861b7436c80a5000e1be46458727110e030c426885f06e20b6c37c8cfd022a545c2468f730bca506c6af95f3262e0c9a1b8ccdb000e)) (q (ReplayFast.packedGroup 6 0x28caf895bd220e123c75f81df1f263adc7ec47118166003c320829506fe0de43ba87110d9e1cec36e86f9139e48dc7c98ec907163f62388c3790e223adc860471186f20dfc388477586f20dfc0df81b303da1c461c38ea083ff5ca43508aed2af62e1a059c00f0c8207fc05945eb8a9e3bdc83f8c6f1fc507fe07780cf05b60a74115802b08a6571cbc740b3801e190405985eb03fe06ec236843929ce395c0088e548bd7003c36c850f052a4c2c14d90030b57113cafe41ffae7a02ce22f800f059a19040df81b3038a071c0f68cc9070e17ac367873b0dba1be4393967d03d2544414a805309da13c41bf8f150d0a35747c181ff01663af42f1871123ba3202059ce6d0c4a37c424c87110c0232042a7886d0ffe19143ba93f1016616ac73f47759c5637e47038c6f1c311c465858ab71cc22d7a2f5c1bf036607b410d87aa8bc711fc23d8e628b8f19e4b9e45c1896214922cac601234e32022c6c4b108a2149216ac5af0eda3dba034cea327e23922007c069001e178434385f128e20b54267c70f0a4a123ebc7853685ab003c16a8c6c88cf19ec34386890ce6591c1b2ccb50a6d0b5603481b30c8201a400794a5087a5ee492f855d0bd2269c36f81c51ad635246978cef04023312007c069037e003a10fc13d043d0656210848e81a3108495840418bc617d4237400f80d2071c03481b3001e034402086df0db2065416a81e70e210b5603480d1038a065445782d509e2014c02086df0db2144421e80f724be021c12585c128d234347604195801e034402086df0db20d940f384cf06ca010436f86d9001e03440f3819486cb0b540688069038a014c02086df0db2144421e80f724be021c2e0946905a6225c71042d585aa034427880410db20d921d4c3bf083e0ff21b2c45f05a636e216ac00f01a2010436f86d903ce1c44020800f01a2079c36c86df099e509210fc21f2a55034603481b300d2010436f86d909a2071c0e2849b19c20342007c069036601a4007846719b5003e007845f00821b4c36c843d00d219040e281c7036614c41d485c706ca13c46f2936905a90d960208069038e33840d981c508be1b7c36c84d101a30d947608e171e9a0344783432786fe0c9a1d4c041001e01a40e3807d075213c42c686d90da6379429881b3038a117c16a458d8b1a122216ac2d50eda3efa2c6c44d090e4d8496395608753010436c8069038e099c0d986df038a106413689bf001e1ae476883a91df63c321d4c3a90081003e03485310366071c0e280410da61b64007858d1bca34443b68de285ab1db424e8ef720b2393486e8f67009e0b522c6c45f0dbe1b641d48419115e3e247608f951c2e3d3478390d504b6012c3af92310eea3ec4a84883c87531b7c36c83658a9e4b2a007c069038e1854020856508be1b4c226846f0aee0f8c00784f1090e17ac688400f88ee01a40e381c500821b7c36c859506ca3b047ca8e171ee2003c783436586ca01a40e38f7686cb01a40e280410da61b7c36c843d09d6163400084d111ea4a3435c868d12aa0d941d484ce8b2b38b467c404180d206fc02085951c39225e0a981591d8d19e6639853685ab054c16a80de8b2b01042a78b9e88cf445c44b411f908a126c08f404180d206fc36786dd00d21c3c288850f038a071c0d98ce1193a0104233813d09da13c4342966d1ef61654bb6853708be19e44578df31c0a3dd40aa8de68cf3153c7a5459580a60e740f380f71d6a021a233c069038e33840e286dd0a22143c20c846722ce3814780849d0cf1119e36e8069038a071c64e841919c21654b368f1108ce012c69d45958dba01a40e281c7193a106467086cf09d61a14233804b1a76092c9778fe488cf153c77a43c38d7212c41e1850281a3034442243c3a20e216465685e50bf220b41e195f281a34904aa34041993a1be428880412a2204fa020cc9d0df201a40e38ce10366071436786dd0e1e144435c850f00821c9c6608503096214dc24e846706fe0342233c4190b2a23a2068cca708ce0a3c06845958a9e165433c8ece9bb711345154cc1993a01a438786dd0d9e07140e381b3008213ac757839e8083106467085110d72143cbb695451c121cc429b936105a63acc06891711bb612740208cc1197a3f943a24e9587a2596a746d24909113276034870f193939f6506854314393996169882e8edb1db48dc8a528c531a24314400581c60012693c6231a4d388e0ef8e949c1b4cf47d74dbb81c202ca547ca8f235936c631b94c493bf056c4ef41238296048a09bc14b026d355e22a92c0917b054c45e4d458c6e4ada665c1612f9132b6acf8e8c84571704115404184c201024eac45513a9044e312935081bf037c0894ca38d263cfa45cc61d1b7518662fc8db0814f14f4354931480d332b403480a7036e5a2a053c8b900d3328c99786410d9e1b6403480a70d720e1439d861919b6332c34594ef03c5332eaa28d571d5e330e1cf95449947029c0dd968a8c3302fc053c069014e186488c8cda8c33186486b4c778912078c24680571b5d18661bc8619265e190436786d9014e1ae403483850e76355caa2863d1f3e0dfc63b8115013e383263bc5110db2030c99786b91f96072c246848903fa3f34275904893871aa48da4619814e01a466d40a7814e1874b2e40a78a2201a405381fd08da50e430c869f0d3a) (q (ReplayFast.packedGroup 6 0x183c36c81e50d9e150c31686b9265e19442f686332f1e0f44ae384b30d1a0b7410782458d224e0443588650fbe43fc8d784c6841f2dfc3388c5083cb1ed406a40a58a86195436f860f0a22143c32985ed2f1e02940fd92ca81ab150cb3193772b0a1aa4350400f81aa079436c810b0a0a003c107850f0af24c3c36786b9265e1c3c346420f8a0a042c0f286d901aa003c445863707b5003e07b8bfb1816129c007869127023a542bc40f78c1e5a82007c60f0ca217b431b978f18160f4400740d581aa03dcb31849310264e0c5ee40f789262f2206ac47703ca1b6408585110a1e1414307820f008a15e41e883e304564cbc328967f22e2035404389f5137a1a443e640d58456117c3cd86dd0db2141403580d503f602f407b9431018a06cc0e28225048a00cc7f295110832375c1d084971b9e1d1440592fd1c251d166fd8cbd0e8a37f2107c10b0c1e1e6c0f286d90d9e1ae4282932f0ca217b4bc783d12b8e12cc34682dd041e4e044329121107b0e2cb94420f98ae318434a87cc83cb079408585110a1e141441e820f2552222a107c6371136083cb2f489b9b621794935420f841e27d4574488b97f6302c5d28d17180120f69528bfb181625dc2538691270221ac3ef84c707a220f45748654907b183c05e93610ca50796085883d0a6e19543cd86ed0a221ae428786d30dbe17142de888b15d2395c1bf80bb110a072c07b81e511363d2a41ec5110a0a20f432a489b8a76315c6268ad1165a181444d483d8b7a20f244bc351010d20f6445860f0b3e2ba405e865326c20f4441e488b93ea27344de860519e120f623b883d18c23134007c691001d20f634a87cd13b6315a3e6c4a7232a598a3cdcb81172a1e1e9c296628ecb102c6a2470f8d7201142bc821f1d991b1e8de870310ca479487f8850864f1ae428786fb09625a1cb6381850a4a071c3b285791f9a0c9c3de88590a06087caff86c70d9e5c12338c6a927d5171e2d880c282170de408586cf0e761c3c7e8410b8b8e002428283850ce202cc08f867101661454b638185038e06fc670867902162ebc388c49317c1042e6f7810b071a1c4434893812df621ac43287df21fe448426593d101fa1e1c3cd471197b2124c603410b82162e4233ccc0909262f6a338c53704ea0a2c876972703fe0e3489f848f1651171e64583790b8d17ae1c887228b8f1634941800904ea171c6158b69227e2c522e3c0090af62df42d5cc55227e2ca22bdc00905160e4c247c53d06c10a2e5c9838b17260dfc14544598baa45f21b0c6ff061f21dc79b428b913a2b6a0ffc1ff172509d66348c291722314cb9184a72b0a145c2ed85d3230a2cea107c5bd0b8a167c574922f2f0a25620ffc53d16f9069629e8a6e823f28fc2498a4e82172d342498b5d01662df429e932c816719e488c40a58b7a5324574400f894e131c3fe87df23ca21acb3189c11801002600488a7001e002414a85f10bc200341e8978f016615742af86410a1e496405286dd0216358c6ea97b32e2a28aca54829b09e235046448cd708c60cc457c410b8366441c29b40b38c821cec052c00d07a219ec2ae855f0ce61904287851100d2496418797d52e2900261c28008814716ac238406980a2222a004c00f001202cca7680b3014601a4aa286410e76002408f9117001e03bc028844f0c825084a7782db0196369c14e837f004e116405295bd0215047e051911701661904007800901de113ca7782db01960a741bf822b005611648bb95c70217123c0e540b3814601a4aa2800f0012113c320873b08ee0a6c2e3845f1ede153c7e440698012028c007864101661cec3938069053a48aa034c64101460024059873b0d7a1be439386cf001e113c03494331d2212340f1829b110a14dc1b09499039502ce94680b280d31a7c39d87270df231da004c0a3001e19040348009036606941928d092e790026051810b0c82342488b800f00d20dfc14d80ef05b609c413782630496508414a8fc100a21ae403986710cea4acc2818d0503b645dc75f853708be359c6f780091ef23b02004c11f001217aa085c00f0c82028c03480ef05b609c414a81e703be445c1bf828b053a1ae48018ed1013a14dc75f95bd0216140c68e8482813b1134bc740698146122427880691d1a06940f8406981461224205805703fe06bc0d981ab034a06040bf80331992028c244841109de13ac27884770c8213446c68e5d1cf21b3c39d86dd0db21c9c34286f9197231dc106820f0412372404e849b1b8a01a42178aab0a9e373c93441ff814609d40df81bb001e028c13a80f5036e122402b8deb04d213c400881f3070e104427582cd0c82134445b86cf0e763abc342857b05ba0edc3e687cb242e444c3a38c8103fd114e22980ce85ab17042f68dac81670de41d240a38166028c66d40b3a65602cc05182d4889f05bc90e42d5801e19047e0921d053a4c2c14d837f06f21ae42fa85ed089e11b4ae3869d1696221475f40b38166071c1bc8641001e0a5436c90030146144439d86bd0df21b3c16a873126c25cbc76842d581460e7a059c531038e07140d981bf0146117c007911d043602ca08fced91b9e153c72640b389a20b543b684f11f7e3d9c7a28e4d023e3bda051c0b301461c423bac49b09322e92051c00f01de014432082952842033c6d3829d06fe0de401580270302) (ReplayFast.packedGroup 6 0x7fc6d880870496083c03097c11b7a48a46a08d2b1baa358c66b804d029e46c2107c5e9064204f4b248d5483ff37442a192fa82171ae400786872e6e003433985110a1e02cc08580691c823284644953d1ba1042e00794b5002d02ce287800f29720d9200bc379001e005c2f885c0802f143c00794b90aba157c004837f03fe005c92c80b3021507fe00487c514b9042e14a855d0abe064439d87cf2faa1aa43138b85183a52dc62e40178a1e003ca5c85e90d0e1ae4004810b23da1b74b9b94df002e4b9c0dd81b71c45005e00b84668217157c0c8873b0f9e09d435486271bc25c9ca5b81fe81ab486c81640a59abe1232007c37901aa003c39b946c801f0e14007800914ba0dfc3e2400f801e035414a829d0df21ae4004837f041e1b643cc80b3096216342e096c7030a565c2f681bf280607a42788597014a042c145cb69048b30749058b1482174e0443291210f3648ea059c6ff01664e24085420fa51a4c34b5d80b30786029206ac38501a90796122850503ca0a2c03a820e85174e0443587df0d22289c25386710d8e131c307809d1441079652f8a2f14e219c4307845881ab0a2c00785110a1e123c0f280d5089e14bc4c08075132903562878511001e0a2c24781e505ae0b6422787b90a5e24fc1c680d5270201d443289b521fe336206ac9b9200a03544a896cd12e102761e8809c891f50f422741e58a1e1444007828b06fe113c29789f503ca230a227c2d705b2021a145c38500121cec1458a5d001e1cec145844f00120e9453f857b270228b41c9886521fe448424793d08af70024540428b80120a2c6158c2916d201d460b838d2d8e06fc1d0857a85170e841458393218206fc2bd428b85160e840048b932d8e06fc1c5857ba186123e2a78faa851700241458c5518a62df4348969f16510a2e004828b0af631a45c89723071a430a145c009001e14141c38873091e0a2a439c38718d22e448028bd9053a1162418c8132d4d003e1bc800e88e329bc29d8a4e85ab0e74b42400f870a003a10fcb09156a20c4601400f801e002410f82d508e221cc52e42d585aa003a439c6350e6e56b23e2ca7f270221948908a2d2a1a280a10fc00f001247c410f86ff98520f0e8f88b69071622741bf8abe843f11c4258800f0df21ae428796c7030a17040e396bf1f9a1b3c36c83c3043e57fa238c00f23e20024238928d0db24e241bf810ba5120294348938110d62194890810b094e1bfc3cdd50d24e62a2a37fcaeb2c3e1a82238d1f106fe02ce059938110ca4794890810b2cc62d74a868ab482172df4a868acc81672e446298c0715b254343e29662814b2e4456c8b3b18c60d141ca400f821602948d58471014a003c37f9457016629142498a348dff029437f800f08e229845118a5f148a0e342a191e110ee23e41bf89fe8dff44940594471814a042c8d580a508e202cc37f800f06f21e6c9c0886521fe4484439977b1442124c50f48738a86288444d8a328f3729042498a508dff003c05284711486124c0598a5288e30294085860f08a214c4a2a81af08e10296007810b014a21cc37f837d14ae14f452f86c7148a484c20c8a5b0f3628d237fc0a506fa042c00780a510e61bfc538938110ca43fc4578a49116f484c66c8a6c915f150c48546ff8216003c05288730a7a22bc37f9213083222dcbb0932d0d5228f245bca7d064e290237fc53d0dfe2942457d66310260e4c789487394c20df445740a5801e22dc0528385048b295c511807514bd029645b810b001e0e14052820f841e29c45248a272702484c1c6886510e629b2107c62d0a8629c41228a26814b029410786718a7a129c3388075265a287a338ca2f193e2902107c505083219c2052c0a50c1e083a45bc00f14c20e1445b48e98a6a121245bc00f021622be4578a730a0a129c5418691270221ac3ef84c707a2294c2bc841914f2345c52148af94e6598c409886f27022a0a405c70523521c0a3a2c6ad12811c3e3589600801f0de400744978de21aa49719200864f189c4e1400f870a042c0078327092e1c3c3a2880b00ea2f7c20c8ba9113718244564075adf60e3429e8f372b0a21dc28b874700e9202e5b18b530a7a484c20c86a116861e6e8cf92008e8b14145b58c1917c60e3429e84191e2614dc3a2470f8a8618b438786c716c60e3443491e10cb219949be88768e1f150c5b58c192b0a4814331866b27d5125e1bf8c2d16da2b0c0f2c6932c9d003e0858327001d029606a85b303c9003e085800f014a141424b85370e1e1e6c348938110d621943ef90ff10160e34b7d91c9098e0f442bc888b24262e6c1ec8bf291172f0c1ec8c4690172d5c9098cd90d411e6e29b870f17f2184431b86510db249aa387c53d0e1e1bfe37f887707263cda387c53d0a0a1c3c1c68f130e8b1d242a990ed20aa1b741d890768e1f2d3c69c9004892f141430784190ce22fe45ab9381071a219487f91c9092e2fd2338c60f0a7a11645af93150d521a8424bc6330b66194222cc53d094e0e34ac28f131e6e145c40188770bb6110488983592f1e197c91f4419a54a1b6407b40a5801e18b42a180a5041e124c5e38b47048b1a449c0838d08b1083e2a1966309261b1cac28b4e814b003c08585050c1e02942de857907a207942a1862d2cfe0914628820f240219ac32f96c2814b042c00780a50a0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c43986411cee1cea2f8cd13099e1b7418092e6899f3764180c1c5192200341e8867b0be21a1c2f086730602133c37143019922344c36c865303660c02329c5e90aba17842af88eb04da194cbd743019922344c36c8dcd0abe15840078b8d020e003468d8d2f198a33bc6b58257060254226e6cc911a261b64a564c918366344c36f86810dba157c2b0800f171a090c0e397d1295248d4006803d1a3633146778c9102a648c2083d4a9020d347e0e18d1e8d0300341e8867b0d0e1a042ae867304d60c4c72949a1801a157449b897907b226826acc3152de122560f488949a3f535c6bf4cf784de462a12ac37f2981093e213800c824b00341e88dcd297e3564662815701d2049412a824f1a3d333611182891bd1331e6668cf7029e331a666c14d02b23332780c38d2f553bfe1c9838b16a13bf62a890bc9df74eb40914ef798fe0aa464a9199045d3bd6014801f004e0a0c6f44ef18c8e3c524c3c677130e5492776c2672e413b667ef90309daf157c37d8457275539de004800684e71ae427d866f09fa015c8ff8272856f0adc73b4ed3969a0e645ed4ed184a6004a196c32d1e3a3c941988ffa9ceb36dca4d42c78c5e0b1a124c24922e916de80e8f4f1cea3fe480d42498b6e0922197c25f1dd90cb678e832f065a3c2a75dcebb02b23ea275dcf8f02aa3aea735c5511f2d1ed607b860f0f6a45c215bc2b71cd53b3e7fd902905723a0a72ecf990a9a39724b9c60f18e611ba45ec8bd12e50a9e7d3854d1f450a4e14982a70bf53b2e0198d7b2aad362e27d80571b153b262a6904c8cdf19bc33a84fc9d8f11fc9e64ec18b2608ac64b4eada4760e3433c44ef89de491274cc47b08fe3a6265ac54d1f0125ce4b98cb502a23ab275ec42d1d79114eb3a845308dd3af6213842f21993ade75b9051049e403a75bc25304ba3fa2759c2971d653ad6288850f010d3acebc582109d6316c40574eaf87c64d82735c2bd1cd53a564538e949d4714ec7ce4ea189f649f427e843728b53a56140861b18fe32542fd4e8da13a136c7964e77a93a39da03dc07d00f53a1e0b0944e9cff2f142498bf69a1341dc2a6907489af0e3c59444d389a6135a397cd090e5d39e616995e28f631ac431587b09cdb0e848614e63a226458a40cd30110312e667318b9909362fb2731c49927490cee173833a9cbb15447ce4e55a3421c72724c39901aa5ca2716c4932e390f9634e85bf07c9135626a84dd1e5138ae5c092731659389e3ff8caa93a7155c31589d296731abc3598b389c43155c16f823b068a0e3ca9c47b184760e3c16f83450f6138763598c829b6706646d08db29c330e4457044978aae125a336c38d0cd9385e13d93ee9c2b5e2c13895f29c0f34e492647518d3e381a2dcd55d0911101e31d84070b7254b20f7c1ef0ea207b2709c27b0716389a703c8970dc938160b1944e9bfb1abc330c4a51bf5177690d86610bb937ee37a82e10d3244ca6fcc7c1107937ce2cf80ae878b579c999802b00620f1442e4defa12e424c26c8f26818716c406192f89bcf44841c596412db111e61c687a304f60b4cb8b8479205d3796116857c9bc71a443478b649097212cae24de1ae6a446c6a24dcf868a55c26dfc3d1015d36e622487429b6318ecae04d8d8cfe1b926b9c8c30af20f8c0194d6790f221dcb518d029aab0b9c9f691fc81874bdc061490b8d32242a6a4c34505be0e3cae74d3b8d660b9c42a4d1d84265e844354d1186f64eda686c82b03d1341616982c683271a1c33d819288e71144239420d841a452a0c9c6890326591a484c909068a50aa67cc5e50bda1932678d1bf2141335e34f9161199319fc3714cc1a37e43b265ec6750cfa1b8a65cd38d2e3d32d645e89731d71329e7a880d71ccd32866408c9fa702297264ec00d07a241f2645c25b04ba418208fccdb023d30066458d731801322e6b98fb698e717942f6865098df05440ab8eb098db419c7c68fa3076240e236ac7170e751b2636a86c90d19313663f83da987f179c2f78650980315347df48879f2e221c7c541418d8a1b440b1814082135824084949082fb05f4a4093cc97f742141d6905c8b4b1bec22b85a506c904ce197813297eb4fc47434bf385ba45822bfc6170afd2d4e74193f11c5d0fb61f783ed010a540255ed0cb21ce15ac7ee4a6d995249ea3bac0c3045d1b3636686c10d191c6e58e871a8cf31dd433c4a3d8d261a445614a338aa238524e1cc3f1f7526fe5908507162d269e58e871e92a31a4434786931579250685c85511f492436b0993b292170b84b4048f58c465b7a461c2250089225e1a988968f33230c2a7879891873ed42a68fb8915f2ba4370489b84ba4f12439c25923611f160c285288f3709fc01947998aa2438237fc25d22e519c637d91ee8ba33f04967458da37a195a2bdc5070fb5123e95a88131e25119e84d85511f3511663558240885722744b043c396be124c5a743658c22473a1a7c5e50bda194a190c25d04aa093c7e241e3a732078a14ec90d069e3e3a13ac53d094e1742107d0dd21e2161480a41ff884a10ac86241e5887a1942085c421084e4312059c43908d9005e006842b083e36fa007c017114e003a00bc00f0be217041bc8017001e02cc085873703ca0642059c01723e2003c0c88017001a00f428785f10d0e144435c80092e6e042c36c86dd0166) (ReplayFast.packedGroup 6 0x2bd45c1862f23a62eec88088790c220b343d396312b1524d65538937168a24d45dc8bbe926f24dc42b8bb515ea24d41c78bbf0e462e9a40cc4a70a7a2062499c9330d6a24d406c8b9928fa28da49ac7331a6124ce39b8d3081b32ef45a2827b126a24cc57a82e7240e1f0490d91210f461ffc43f87c91a822edc8e98bbf249e2eec4c48e651cf2384c948834902b203648154d4195ea482c5a24d31843647c45dd4bb995ea2e9c1cb913f177a1a6c5dc8aa70e4634c25dcd13f177a1a6c5dc8d31a18e2ed25dcd5d50d2a2edc9ac8de50b3e017c5dc4c7d844631f2697d2a10a2d34ae29c84ab23b2141cb0984ca9a4b39fc24d8499173533461778cd09a3f0534092479b85061e6a68dc6910d1e3072689c3f70199343e30885e69a0318443264cfd9abe5dfc0194cf7871a3862677d0bb215e130477341e183c24e42674cca7182d339676280491c253346111831e855f180c1574ccd8c76044a663c2770bde17e48ea902e8b4713ec0f38488867f0b4c11d85a3067e55541614ae5ab5e2b92662c69d0b62185c41f4ae395c62b8435096612b8932ee179939085d70bac3a14ca792fe25ec7628b62993b0dd44e34c91941e44fc5114c898d2627fa63ec6b91af617ea63ac14b0f152e3e3018607183913566f784d51d192d2e1698c0696731ae434f86e506121c72006c00d1de9273e0068ccc9377003477844ef801a13ba149c00d052526860068e8692d7003470245a5801a1692364c00d0d9105060068140920300347f746cd801a1b32146c00d051919c6006867086cb00341b248eb801a5242084c00d0211236e0068f1491b3003470748b3801a513a148c00d05210a3e006828e914f00348bc489f801a2362442c00d110921ce00689ce892b003424a4863801a236a3c9c00d2e051a1600686848e3b0034aff4145801a0512346c00d29451a260068b4a8d0f00346f44681801a471233dc00d253919ce00691da8cd30034a014653801a5032314c00d12d517ee00689ba8137003404d4115801a0452241c00d09050c6600683188637003418d44f5801a13d22f9c00d289917c600694508223003408845e9801a45aa2f3c00d22ad1786006915c8bab00342fd45b9801a1a322d6c5490e3a43ecbb24563a32e5d622b0c5e70bde1932052c63d01490f161e296c48abf4d6411686db0639116e015803108b621722aec5d50cd1143689f9770899f1844140810688d356442e84423aa0a1ff218acce716a90b2622b93e9091a404425b85ef05910c4e33b8d8c860310dc91142c99dae16e2124d16f04910aee03e8e14855f18bc70b42558c5e3922127c0ab194d090e06b8df68133189404c41e18c2218a20cbc6ab1671064e79191608323127c1644125807621ca05bc469016d041e37e90c881bf1a548a340cd8a8a4afa058c4230a1902661c5918080c31a548a24017975623545d6400d801a018403880170cf61a1cb9b9298801b0034030805700a6005c15d81bd193a1e4c4d0400d801a0f4463a806100a6015c15d80cd1341018604c80611b090266030801701621a240dc81bd193a0264083801700c2178433986dd27b61c4c0c985368163018433d867301be1b9466880b10bc2334400b85f30d1204948b094c1055504962f985e12661041e8b08d2481bf01846c2801702da19cc0de8c9d01be48740c981e081bf018404cc5e1002e17cc0de82ae80c30184007801702de19ec2f481bb037e06dc749913103fa388c5c78731237e3742030c017036e018404c8017037e00341e88c75052a15740dd8dc31baa322465d97b308c613045d5409980c219cc33d80990dca02c6058864b284102660308017108619cc36d80f50cf605b4457942080c317cc2f080610cf619cc37386810131018600b81b701be018434482550645037ea6085f30bc2026615681bb002d018612780170abe158c6e086db032e090c03082f9062a0c4ca50812480c3005c2f985e1299a508a00bc5f1020e1a2406f8653063e0a5c68983010db2026402a84cf00ae005c0238053032201442d68061035a3612030c00d007a0184663874f0eba1582329c0df0be2041c68983010db20264b78819180aa014c344855d11d60c8c91e889f1166218c6c8409981be361404c81070be2037c34481ad0386194c18f899904d206446b644cf899e097c1298d30899f35a41288d46832317c42f980df0d120dbca67830101be1cdc1d084cf0321194e04c80df038634922b0c00d18fa24046724099820e17c447580df247a344c18086d9001a0f442f985e10abe158ca718561039a074c04c94f31a563aec6a080611a0115862b081070be2037c47585f31045158645385370d1219cc343867b0ac615840c49646899f0e4c6b841079a261b746ec810701be347a083c0df0be21a243299149052e074c2f880df0d12194c8a48297193a037c2f086731a261b7438985f10d12194c8a48297020e133c7a9410781be01c408346538be2037ca748d7f1a261b7c36e85e90bc2193467b85f19a260c0406f86dd19f9133e29b80df287a041a180c0df1b29041e2b185610a6e06240e440df8abe1584689800f171a133c36c80170be21b7432981c1020e0a5418081ab001a343c6b18dc5191233a40ac846301bd194e180855f0ac2344c0078b8d0be2041c14a800d007a133c36e86d9114e343c6958ebb1baa)) (q (ReplayFast.packedGroup 6 0x107c7558e9707ce501cab0845f1cd215940228794877f227c02a80531ce639640a783bf0202396c0d58e88838b06e4752413783823a22009c1c51cd2004c1508e8880270be401181c51cd2227c02a80530fce39cc1288e59029e015c74d84f71bda00dc4528e51026e1e0c74482950aba038487a8013083e3aaca8d8e96914b0be4b7841c585fe394474481c51d49227e02b8e9b00a6396426e8ea88f2b015473980531cb201ac03787e7113e3944b7882f929ea1e543af8dbb11470b6c2ae489f85fe21fe9d78136877f09441988c84824b0efc01e804f04b2019c3e3963909360492411d44b279915762ae94251f111e3600785128c3305c42f0c24d0a2505a60b489a28abb40dc0df9056863713b418d43399cf63b1a0a3c61900520a041bc94410306061c30e887f0bc202fc6d28681113e0da48f483391996074c29a8441070e05d44118225028e1db43c68a0114ae29cc5248a7114d61a64316855c8f1b146c409886f1e262a0c9c08a60828f04fc0a38fc10e6e47b219cc3790c320a04a2081830c3a227c411822523d202fc19c81d30146020c90e43398f1a0de430c944103060a0441182051b4a21fc340817506d208941048535034e228c1c391e906f24e4419c8a451d46295a451c3790c3247a414088230412228a3c6c3790c320a0441182090f1a47a4451d39123e217423c6c1f3017e0de430c9441030647a4140887f1b4a1a0444f81d30a6a0da41c3817510460814112820927220b3419c8a5f141e27fc56b8a5886731e3450d8a51140a29c453b834505be14ec2aa8f211fee0ce472a478d859a47c445288a30f1a2862452ca011406382c4fe48a39b9e0d149328a74913f0de4a2082811046089405f81ad2a0e11b243fc3790c3247a41408823044a082413480bf26c2540c9c8863505b5186630c818785ea061c96b4619817e0de414093e30c32466441191e904d2187444f92d70cfe21fc3239274913f02fc1bc828127c618648cc818703163abc019487f8c323f0416d812d01ea524c0e483e31bbd215e356971a908318244a887008e2725644ce89bd10522732275c1171c9e13043ed410b82da4b3a075c4ed09d612cc25a84b10d06143c35c851100d2003c2688477090e17942fc844d0e26255429b905721b243447a0870d021603a4199803d0fc61fac3ae80eb0496019c0a5814f1de641ec1a895bc81d7144428780eb29fa392a40cd2230a4d001626080048b1318ac11d85888ff342a42a78fa08fcf39cc1988e588fa317cc928478d8c02284c5068a0f0a76463a3c4cefb10891d0602992848e2b4b6cb1645d7aa9a3b3428784fa8a8f0e2c93044e98e6644aa273c3a72219116636a973886fb1ae438e433f838a0c8a129c27b1e12196c32f89251bf108e629a9326846f12c4737910682f70e5c17385550d2a215443c919c812b186c11c809501b21504355817b0726467443c880710f61e8c311864106fa4bb42ed8237146a44b41f8811f0912030468242378c46036497684490896176c47a84ab0a821aac8ce8879100e0d5c129912d09d224ac4978af302020b4c87c82370e85094e31180d925da110402785e70c464bb42eb88f502ea1c54355919d10f21ebc2f7979d06de0b7419f863b04a62bcc5528cd51759094e31192ed0b9a1c5447a84ab0a821aac8ce887f0e9621e43d7887b0ffe1e8c28388191ace07dc24e8252867f2a8c6818b9684a7228c5438aad067e571211cc09522f603642a086ab02f60e4c8ce8879100e1ebc320837d175244b41f88d251472060c57b94410472094c2f7863b2f3a2f0c66a8aa884a724ec44f42398bbe1794243417b812a0df41c980d911920d5c4a58857178a1aac2a3871f10ee203443c88070956146438a8517175e112c88f91d9225a07dc080842102f612843f3878c812b025422c82532d8211641c188c9072603643558bc50a8e1c7c43b880d10f2201c25589451292146438a8517175e05e40bb85db0892447c89681f703ea108466e84a10ff20b3c3e8874121f208e41fd4253812a11641c980d90d56467443d87a30f12167c12996c126b22ea45d587150b422e5c5d68db104620262129c0d9094a167c3558393233a21dc4068879100e21ec3d1845905f21504283912d09ce5b049ac911f108207d45e0893d1076112412980988f1303641c9809508b20e0cb8796c10f11210643c88070a821aac8ec84a50fbe21dc37885550d2a214c173890c8f131c64355919d10f61ffc31195c50b9a17fc9768bc117524d6488f850707421b6c36c8bfa88b30e4c06c86ab08b23b0c557919d10f621dc3ff880d0d361e248638aa910761734ae2478988b203641c98ec3155e1a6c355919d10ee203443c880710f61e8c31188a3114a431c5528aa9158a20ec224911f03ea44b42ed8643058a094e12985850321116622c80d8812b0e4c06c862f11da1aac4998a91070623245a18b4d094a141c2a08b6705a621ec43c887710fa1e8c3ff8807101a1d248ec9183283214cc2a98b4703ee07d421088410a2e025408085db0b9a05ec16295c50f1231e2499c69b0d561504ba6887910ee201c40693270a8223b447886ab0de214cc5a18b47094a1a648ec937b04ea145c04a810105c636e206cca3712662efc06c8bb92b262d1206cc0d912662efa06cc93501b22a9c49a8bbd146e0de43499221070e) (q (ReplayFast.packedGroup 6 0x14e4594845707fe1b744b5961306fe3ca21ffd161051e0c8a123c691270221ac3ef93b3100e089eb0991d883cf1bbc5758b730d422da461d85a50a0e129411d86911c422a7435a913503ce1b74898939d048e0b6c7fb8fed0762219a0f3c69f047640341ff90e125464cf416e833e80c318f4113806105a6079a2a3cd810a9e39dc81942c9847e1044ad441e78c021bd4312827b0716079c380865b0cbe151c41e80c12bd21f020f3c27b0c4a1bd443688650f4644848179641018257a2030c22703ce001c10d872f070e1c94030869d0be211d41698e61118e0b244168dab15a90b2611381e7000e086c39783870e4a018434e85f108ea20b4164447585a60b0cb1e856c8593126c5ea406188ee01840f380070c7a0b4c1648c371896307c283853921c2413c2d18536859317c4169822704f60b9c23b80610c7a537c1c386b503ce1bd42ff84750f3e1e541648c3c8f2b11d435993d70f291e7e2f884750bfe0b4c113827b0c7a537c1c386b5059230923cac5ff0aaa0b4c31e94df070e1ad428386952c02214c3c7879f022640bc5ea80c1286517c623b806103ce001c31e8b212bb226fc59585390936413c57f85a39f82113463280bf0c3a376c760846e8593044c3e0927285770aec16d41e7aa8a0e1c31e91ed0d7a089c37c88c7059211340f3840b0b4618740eb85d505061e6c6cd85bb1cee1b3c9138885022a18742ea827706b244843e482d300060edc14696668b4718f4164844d0df2168a2ddc69f1b5216e22d1c61d04fe17520f3c63d0592113446395450d7a1be448381e703ae140a11fd6b1238e1044203823f1a2a04ec85a42c98c7a47b41649545070e089c2f885bb27121b642d145f1859255141c38227082216ee169827b09362bfc5e7862117a90b2646386f90c7a1af48f6852f0592089c2c481371cca1f9c56a42c98c7a1af437c88e7059216262268c65044208ac141827f1d6a366a297c41125f1075e30e85d50506075a206c2ef06fe5664111831f1c1a1b6c9c443ffab9e58f410c42c38d620b4c8f585892322173c42542278d6a1cbc2be863d08ee1be41138aed12320b4c030928916fe0b0c54f840d0d4211d45c39359266636ac2df83fe88eb55ec3fd896e881b2dac89a863d10662e1c20686dd0db64e246d8966d16ea4a8c2c985390a0e2af2206c63d10662e1c203837f16d61a7c31289190df22664297859f0b76442c40f8475238e2d3c206861d0f3617c2297c6b52712001c37342c395da0d141c382c30a5e113424d8b4e8a5f0b7c2ea82210c3a2e1c5a785550d2e486492586a126222dd2161caed05be0b4c13b827f0f621a84b58883316ea2e1c35984ab0aaa17fc34b81130f1d089e39783870afa089c16180070c7a1be42978b830f2a21b4ba58a948f2b0b4c31e86f90f4633fc6638709889a18742ea452f85a62a14a0f887109361d2c56f83b7089a07cc6c088db1cb90b0e300863d08ee1be426882d305862a14a0f801d10da126c3d187ff198e2b7c571844d0b42175430a8ae685870b4c312860117062a54348870927c221b42cf87a327121a8467f85a1198e11341108a98844f214430086b50e5e0e1c2be863d0f2a1a7c89a86b50df2003c36c86dd0a5e0b0c113802f004e17a41b842c3a6b2378a113d1350db24e24350852f0dba003c16986250d3e1ad41c3863d0df25bcc9f0886d0b421e8c6ab8c770182079c06482c31d9636a48db8227063d214630086b50e5e0e1c2be863d000e1e563ca870910da21c43ff874b0d3e0b4c948859f19d61b9c1a18353077207cc6c0879928420b6c68c8c651d2214da3cac62505a61e5424d8b428f2b23ec34f8c650f2a167c3738897080e0f9435085a116c91e5647d93e11b56378a2d2c19b0a722df22bec63d114101864f196790f2a278c030967910a2061437a838b2a1a1efc3d387e71852301c59d8699222e565c9ee8c410946084c70e85a50afa31723f3c2d30936398457f406193c659e40308795969e126c5c84061acf2018459d82c989362bfa030c2c9030a59e437a87e70d660b9c03089e708b621fa030d67905ce262424d834300c22e8a164c185195a278c5ba8c4117de0184590834305ce2622030c185222e59e40308c4109360362030c185113e582cacb868b067e084c25b84a3222e18f44f19679059224645b58b4f1722141c03080070f2a2e1a44fc1852c16565c345833f042612dc25191170c7a59e458b88e715fe2cec4df8061000e2ccc3cad45b105a089caae96490f290b260c296790dea565c25b84a3222e0b9c35992730f821e8c43f80071c26516c06082c890ff30a4283887e867f0cfc18f487f97b25804af38c5c90a32ac424d8ad88fcf128c25293e917c51f4634c91928b4b2e4456c8c631852155c6fe400d8c221bec00685a48f2b115c0c2885c89b7502c366441f8c1649d21dfc0f103f90c6e0078b38849f204443d8850838b1f442799342826f4ccc9ac843b0db251aa086c10d266d039608281432a860c6a009c0131d1206fc75240139d12004c7408e6701ca04dc6ac8e5081cb3d44072829b0ab904de0298e59029a00e40098e8100ae3a6c02a8e7300a63964036806f06aa0be400593f30eee136c7688e9f0dbe3aaa009c05500a639643f3889f002604dc43f8e50826f04dc6f68037113e015c74d802500e2071412783bf084a) (ReplayFast.packedGroup 6 0x3e1200fc63d0d01004e00f801300d6011c463896c8027008402a801323be014402b8489072625da009c0550042190400f8057004a01440388013216e10840298ee900da117c01183e72161014e010801f00ae42dc0298f330842014400980dd07f2430a036c0dd09421fd43fb87670eba4f3425e8f5f035238f2011c4632182070c71e4021803e015c0288021091216bc8f889770a7a150432d4021a3e2008c010897700ab007c023c05100ae16ba011c01f0042014402b971f08ae32e42cf85bd2d9a44d43894021870e007c02b805500a224fc24485af21ba405401089690b0a21ec43b820f104e1d1c2de8965004627044b84023a50624a489c895c804348048f08968803f014402b848900da224c0288057091201b408b8971014e01bc11c88f71102011c010801f0046009476287372b6508e60108051073a060c897406f9102011c3a091f112da003c1b68ec511ed01b6053811700ae014c19484eb00da14fc11c855700de13ec4cf89ad2cf2278c4bc80d907ee23fa037c53f09d6011c8f885a3000e39dcacf836d1372220c762890280db029c1948545093201b402b805100e226dcacf851300de1f6a2a2c737014d13ae24c873711310fde348860925565b6443243298a76029c08b805700a20ca43ed849923e2279c36c89930d2233cc67a87cd0bfa36fc4e24329814e0ca402b80530a0a13ec24c873713550ca624c84ab09a21aecba3880f100e1cdc4e883f70d5e01bc27040a7822e029c19484eb0a9216342a284d100da015c02880710a2615ec4ce4549822e0ca427580a70a9226bc29d87410a0a26743488cf50f9a12644e683d111c9152608b832909d6029c2a480572f5a26ac4bc893f25fe1aa44d245498652045c05384eb0a92015c02a8741237a1b6435c859b2e6e128c88786ad0d522372275c0a7132a27d49bb86ad11cd0ca608b83291372029c02b8051132a13ac2be43298652045c053805700a215f44c08531092624c2194c117014e01b402b805100e21a442be84eb137a150c194899f0a2615ea194c05700aa1d0435c86d90dba5cdc2cd85d5094626d424b85f111a2402c194907289d70094038853107ce50f427585430a7e26ba275c07100da144c02b805100a61f6c2758507037206b444a45a58c2a5972053c05100ae12244b889770b4a25740288053014e257cb4e89eb12c607ccb958892814f015c49f943d12d2029c4b145a592e225dc4b6895d0d221694669853d0cb7257ca1e89628b4b1a4464386ad1199045e08b87390b4917c602a80510b0a11f473845d580ae014486d847d1d4d169602880570912169439989768b4b1ccc24c89ec8b4726acacf89b684731aec4d2959f1369045e02880570912045c39c896d0d36014402b84890472361a08bc73900ae009402880710d36150c2d1943d0d721d04b9b86d9001e128c98d83e7022e4aec2d288cf0e8a26022d2c5a512760f644d845a589261d1446545a380a2015c03680710a261f6c24c806f9356141c4c9406b8c8201ac03782d31145162e29d92048b131ac48a9457d9d322482133c1cf2822074a075c6bf0c7658949c4843d238e099c075970902ca021c36984872b5217d40a240eba71218ec36c867501d61222297d05f0a9e3e2a1ffc6490ba90d7632081e6848b47c40f3cb8b00c1031e2a78cb480c315f431e86f900c2079caa29127070e031c1228aeb162a2ca413d9381113a21b44328a8b22421a7c1ac82dd0d0a0d743048d1713a62cc44168b3686bb238c57e844d03ad091606381e7224e01842be835d048a1594145857d00c2079c31e9127018e0d7412289c110d6129c34792890d7a1be490589111a2e2d342268c65047e1a849aa82dd2692075c34f85b886bb2df42b68c16848b031c2be81e7224e4a2403082450c7a47b435e835d16d22e145a68691094e20b48e186a110d64e9c09b8a9c86bb15b42d1852f18390d26b1f8702848b18f4632844d018e15f40f39127251255141c386bd00c21be411f88c70b12346c5c28c1d18b20b9c13d84a70489031e2be863d03ce47b489392892a8a0e1c35e80610df22e444f38b3b1852314c13d82e7094e031c62e882d18c6155c358823b2e862b642c48136818f30a462984a7070e159434a80c7089a572429b8bd907b20d242a690ce869358042c886b10b3e5c1a063c24518c608fc20880c70921091631586b1047654a49aa83f10f425a5a0f3c0610afa079c416824517222cec6208c2918ba1bd417386b3094a155434a88550f7e49ca122c1e7105a01842be824515d62dcc5b48b850d6616942839773264a21ac5a68807089a460c1f88a2a848b079c4168061048a0d2458f920b18690d2639781e7105a018468d8407070e231c31e86f9094a0d2459885070c0a4c9444e96f9082a2bf454582dd02321134632889707fd0d262528d1b1f85079e030857d03ce2e444f289e1167631046318c291876129411d862b0aae0b9c37a9273072a20bc3e087bf06920d2c168921710aa47ac2c5869507ea4f120f3c72f070e01842be81e70b460d7458f856dac7e4e021aec691070e18f437c84a51f862cdc9c086af113a219412391210a720d7459481752ba21c942b645a3962a308c9059273072a30743e08345242e5b9455f456d8d2212947e18b370a0e4e04357889d10ea21ac54582dd0fbe1a7c9d98119048e)))) (q (q (ReplayFast.packedGroup 6 0x4d522e3c62b08b214d41a082fb070a3b54339861b0c26036435c84231e263cdc409887925d61ebc09b823f155e1f3c66a8afc88470e1c1c6922116990bee62f8bcd200a0e1c1c69221170902be1a0857f08b214d41c284d10fb64424409887d015e5de462f40af9daa4424409887d0a0e186c21180af2ef22b6a057d109101e141c379869925924ecc1e881190b8e02bc3e786d90db60bec3e843418afe18ac33983850822315437887f70682312489b870f185e141c25286ab0e3e21e43ef8423159a1a64bb183d10b8e2ca471087ce8847157c999811923ed0d06315867318aa1fdc22c8535178a10442bf849317ee0d0461786ab08464b123fbc387071a48845be470f8c5619cc22c85351a4a0d063398c55068210422bfc4590c5619cc280857f2e4e14f42a18bf706831ae45e585350ce60e1430d8ed5047e1f3c66c887b10f2209c90b87af16521c3c140827f16fa029c17383408e1f1aa45e58bc516520e4438787f704264de46248137044a161c56680a72bee4e4a3fbcbcb05620aac05d81c30fee335456647f7ab3233b43fac725018d1c3e59482312282456c0ce82b1159a070c647423fa38e4e2411f92a31dda02ec158457f8c5619cc28084590a6a0e1430d86f718aa30ac5ed86f3088a14ec2538c090d363b542a68bcb0d722f6c615870f0be62cf42bf8f0f198a04dc3e78adb0e271ac434c8e208aff27542bf80328e1f2f2c35c8bdb1856175c2bf80c70e261b6436e80eb030e266405787cf151e2cf43878c5e8aff09fc2bf8c5f0d2a0f6495396688a03140462a853918851f6e04a8bda8ce714cc22cc3850c361162315c62b14de191634d90c68c5729741c2869b0fce4c6c51f8a810c270e4c80245b18bd204b223cc5ef0e4e45a21bdc62b17660dec311847923a22bca23cc673176218ac5d9837b05a6190443d87ff0b622eacac1878519562eb42cf849908f116c643c87af002e2d0c3528aa50c562ecc5798cd5175a093e35b8cc4802f18ac5d9839306f60b4c3398bb10c46190400b86130c8a560c1278bab0b622eb41618af28ce70dec3398aa5283e21c43a5886521fe18ac5d982d307265de42a783b68ce728d43158bb30fea564c5a1462b86f6086c399837b146a24ac4978bb11d8a59945a14383830a08da1bdc37b23e22eba1bdc67317660dec5d6862b0d520e4c5d8919b10ee1d1c1c187db15491fbe1ba96168fb71fd45a186a513822eaa1c1d34f17610dee5d78bb30ce62eb435488c906f60e0c552437b919209041bd8b428ce719cc5d747cd8d3e0bb4043979c8ce719cc8f88bb28ce738fc5d8893f0f9a2d0c57983910d5a55342bc8bab0c0a1a3c42b84110ce62e5c316957e8f9b38fc3fb4613908e43fcad78af2849f1a6c86384110a7a0e148538017871a167c1278bad0d52005c5d785a1233a2eac4048876802f093c3e680171d862ec200bc38d002d093e3098bab049e2ebc71f87da849f184c5d585ff049e22b45d8424f8c262eac2ff85550b3e093a23cc7ef0129093e34d8095218e4e242088b9708f2093a309c6b70b3e1a743fd8bb10c2620fa404d1132a1a4d6455247fb8f9a22ac5d747f797621fd645686010c0a2eac3e68bae8fdf4e245cb47db9762181445647cd8d3a1f345d686b712391f361c691c910ee1f6c5d888f90f991f6e43b9113195e543455247cdaa922a922c3c3f12a9a37cc2c344118fde1f342088c1a8f9b1fd460b87ef0f9a1f6c55d8c1916c6477c927838718261814abe47f58fde1f346538c188fb70dfc3ed47ef870a1f6e3fb87db0fde30623edc7f50f9a2d8c58887db1836339c8d28c132a922aea3fbc7f7182e1f345b1897b12fe3b143fd8c188fef1fdc60d88c908211fee29a849b17511fde3f387db18311fd63e68ce88fcf1ccc76a47db8f9a2d8c4bd897f23e23b1460b47cd94ae0a0437e8b112cca5e740c19221028e061c1bc8c1b15760e1c5d494410d5a18bc3ed8c190c361f3443c87af19aa305408b849317bd1f6e34986092afd1046208886521fe1f368e98b108823306420889c118260fe49a78aba882330649cb8ba881d7104407547b18c5e3ff23d0c2e104a90e9e1d38d108b7717a4b2b4013802616ea0ebc01303ad0036009800c828f004c0a34237802608da3cdc0130f351e7e0098cfc8f2b004c63e41e180260782267c013099d116e009845a814b004c052475180261d421e2c01307891d060098ff48e5f004c4e7472580263ad2389c0131d951b4e0098db28d7f004c6b946bb802622ba343c013112d113e009844e86e3004c1b84681802639020c9c0130325196e0098f6a816f004c05b41078026041a2fec01310110046009801080e7004c03945f180262ba22eac0131cdd168e0098e568b37004c700458d802637aa2bdc0130d0d0a1e00982868a93004c6ee45458026372a284c0131b8d13ae00988b8897b004c6da44a1802636ba1fcc0131b550fde0098da886db004c6d342b380260aca0c4c01303110ca60098da28473004c6d0420f802647e208bc0131b3d031e0098d9a814f004c6bd4087802635da038c0131ac101be009884280db004c6af406b8026357202bc01310b9015600991648067004c01940538026021a028c54f0aa242ea023c0130c6a22e2011c0231716286a012c50903ea154a011c63d0936282c444888d1d8a1a045044021818e) (ReplayFast.packedGroup 6 0x5ee34a85ff0de21ab413a8b472f4a21ec413856f0ae6167c2d0888b09324e245cd414586f619fc57c8bc10d5a4ddc5ce8a3b1796128426440958b46143cb1684371db901e6049849b012602ec30d838100f20254112822d2a4a088c1c2807d2d824fec37b814511d6128c05384b3096a02d419486db06a60dec0bd86ad0d522b7c57b8afb071a4e24789883115e105ee378837b04522bdc5a3817b178108a605a86410a7a47cc43b880d077205d40e4921d2842168a112c28125a6062c3ca41458dee02ec9fd861b070213a40498079044608b4a92809511d6029c5218641179619e2060c411256a304204ac1450c36024c05d93fb070213a41c2864100f208b406086dd2a4a088c03e869f05f21bdc24d849f093a025436d86c506a6453c4a9895717a222cc1128c8f17ae168479e900f1dde002c0a58235266908968c68db083df1a5495784c6828b024c05d93fb09d2126c1bd80950a0e2efa060c0bb09d24fec0498641046619e203cc0bb0c360e0436e83850abe4524177868b0cfe0b7403c80c109d208f403e917501765b049fd869f0126190424d837b028a19e48a78b51238e11d45eb41458932126c0f78b41028a2d220f7c49b0c8207bc6928af7238e11d45e141ef8932126c0f786952e2a28ec5e580c683df129c29e95d5092e2bc4a3b8afa828b471c3c286a0818313a405d8079070a452403e959506a6186c33f96c10d3e024c32086f7018250848c5806f1a32006c0e481ef0d11030605d8385229213a403c82ef00fa45d430d83810db61b7433f93fb0d3e024ca228599093608f4320809517ae453c23a8b5080fb02ec1c2822900fa0d4418e407d80fa02ec9fd861b0d46024c320808504520e1404084e90d3e070c0dc8129056257bc15491150f3609c418f94612b2a4d64373868b07de144c1e789d511625a5408f40bb870a1f9c1c2861b0e2e051405a82e30182051c0c3917b012619041c281b125ae5104688867f00660e1c05d9421231611a4115827107de58b49ce89d51cea126c1bd97151f261e1457d8723178502ee06081450362024c0c380b5070a4b5c1d380bb05c6051c30d91b304665104019868b0cfe1904268822507da54944ea80cf049e36dc4c2424f8c8218fc2f383c909360b4c2db97151f261e141a28afa844b08ac66287250fea18fc8cc83c909f1051617180c1028e0a040c3917b012619041c2861b0dee3a5415882cd28423f04134812d00a603d40e4818303161a6c76a82fb044a05149c885d1049e19fc21180950c060d02211c69b04d2362c36c85d72ab50ee69bd851b088a0dea1a0c62314c644c438d962d10f6167c71342fb870a030437b8e950502186c158826928164e42171c0c125c203049c882e30182051c1a083ed0126190422c870b030e0e1437b867f05e6502ca92826904da3a5437380b5273a0bec01943418126190406084590e160b8c0a38281030e0e1430d958b1a960ac433f82f3016a00cca1085d123160fbc13886e7273a0bee4ea867885c70b8c37980c1028e093c09b837b16022acc5eb84a70e250b8e0608093028e45ec24d8bc8855f17a408a81c8818304dc06080930c820abc27484590a6a2accab9834516010abe09b80c1070a1f9c049864108b214d45a841378936024a060c093070a191434d931b026e0b8c06082af071a0dec172c4a705c903061c2861b0d364c6c04986230bb617342228447012a1c841c6887b10ee1e8c90b87ff2226458c55189fb1c26571411f80c115562ab42c3848885cb14f48888f1285c70e1434d931b0126188c24d827b230a2bda09bc3850d364c6c3228093026e126c5a34137870a1a6c98d8093026e126c1bd4137826e0e1434d931b0126126c50f41378a7a0b141c2861b0d364c6c0498623026e1a8411f9236858b0e1434d931b012608ce24d8094826f129c2ab86a9240246d443c887711da23c45488d03101a0b8c172937b1536145a083cc6d0aa2221a049cec3012502be0c18281020d024e1c287e70c560e1430d84590a6a15fc1a080af06f630ac09b8f131e6e204c43c887724ce1ebc88993450cce024c2e78b8f0d7208cc5b49163157e37949ac87cf162a09e62cf805e846730acac98cc5162a2afc66a87ce826f0e1c1c6922116d1024e2228c2b0de6499c28d84ad095e1c44049823f1845024e6158991131a4804313887b1072024c13d82790e8502be1a0857f08b214d43158673070a186c25380af0d2a04dc17d966322124dec28b92eb129225145ed842302ea176c22085d31e263cdc3a4880310f61e8c1dc84c70996154c1eb815301ce4c4466e87cf059e08cc16243b997962f6c34a85050d7208fc06387cf2882125c5a682e715f90bee09b80af068215fc22c85350c560e1440982fb17b6108c78942fb902a1d2c40887f10c36111441492df07b2181c91692a70b3e14149cd821305020a0c13f80ab0aa21a6c35c82a90dce031c16683431d5a0ee209bc0af068215fc22c8535070a186c3ed844522124b7c91688110a0e00ec9538c43135209dc64d40af868215fc22c8535026e134405791890fb504de2e38c4306821ae431584590a6a0bec66281370f9d1c3ea868ada826f155c31584590a6a0d0437984a7070a0bec35c857f17b64424407870f17263b5459e82e70d62340c09b8ada8e1f564c9c88b3d198a2b6c16e87cf0d32)) (q (ReplayFast.packedGroup 6 0x1a5c1a28ca3263a21b4435886510e21fc43d391e50e960c0ca5780ff0426085c232842f01c602ac61586432e760eea055c0ab0502184438340ad815a124c05d80a9094e02b434b83d9003a037c09484cd0236259c0158607088a023c2cf85550de605e41018c0b02ee2cfc31d938905be1adc2cb8c4507e251ec70e86b310421fb4407878f26f24e6cae683c1042a02343a142039a2e02b20bcc0a90d2e02b400e80df0252259c0158c6713ba045a05dc4a7015a02a434b83d9003a037c09484cd06f20a0401584450aaa1bcc2d080bb02f2209c95393790c220bf46348d0310d64c720bcc6970aca1554436878f10820b7c59f40bb803a168406f8379005602b491c86b101762c3459e95cd02ea133a094c379050200ac1ec8607088a129c2cf86970aaa1bcc40087fd0fbe209c3f892a723ca21ac9bc939b0bbe1844ae68213015605d415492d728820b7433f875922de166409485a10d622cf2094d1c318cd037e05680a90056023c5ca801d1236247c08b40bb8aca204c4378840815b007405480ad0ad6159c0158bdd0d2e1c0443587a727ba2c02056c08f16a20074054869701761f7c43580ad0c0a051205dc69700562f74302830500562f743028379094e1a5c26684c705021bf42cf85550a2a0bf4380886b1a061a9c06f8441088e2e941b28bdb0b422f5c31d85972a9a02ea06fc02b17ba1814380886523ca21ac1bc84a70aca155437985150a2e134c5df8f0f017714dc847408f803a02a434b80df0ad204a4432808f015b00ac3808bdc811f04a443287fd0fda007406f856b0152085c2b4803b05c21a5c2b2884103de129c9cd80bb098e038c21881770e9e1d74a7580ad011e55620bbc02b13e504a6b2580a881bf09ec06f40ff81fe03f428e40df8aca037c253837b025221940bb412981be129c1bd8607088a265c4cd84af095a02a417086970aaa1bcc890874d03de1eec380835f10d605e43d38cb7060e055409087710e7a0b043ab40df81520b8434b85550de604a406f875882531594410886502524de40bbc84103dd04a64eb814481bf02a4170912101be04a41ac40df8d4e00742aa86f3088a181c3a6858302ee037c0f7c02b185905de30386f30aaa11143a6861f01524794170801d0b3e1a5c2b288410a3a2094436886b02ee05e441387a726f215cc18383031336309c1e98155024216643b8823104061cf2094c3571dfd045e1ec8607088a1a5c380917f10da21ac41387f10fbe4de423280bb042e023421780e324b9007609480a9022e00ac00e8bdc8253126c08bc0a90d2e045c1bd8607005630b41bd870110ca4484615812914c104de1bc958c82531844a868b6d06f202bc2498be4822f045c5ed81370a0a141c0948bbe828b00ac5ee412981521ae409486970a2a290c0158bdd0a6e18143808cf310da21945d2882723ca18dc5e5856f220a42846e980c70426110446d829304fe5b4a09bc11717b604a44a98957094e02a434b802b17ba1814a3f89c12e8a276c906886b042e0f5c3ef84cb01ce047466e4129815200ac5ee853b174a14e45df84a70d2e1bcc4e0886b24262f5c9d38b00822f129c414854d0b2102ee25383d913e2055c26340a9958602ec55984931572129c2c880a90b3e345c56d8add0c1a18dc39c864c817715342b28ac30a0e2b2435c8f0f15660f6428a90cf093614dc56d873921a502e60f881eb01da033a054c49b1565029e3a880830d75024e146973480fb02e41944079a4ce2c92015c61b070a02ec3518079038601b40d69591025204ac03e84e927f6024c32080a7045a045c3cd80330652051431182c5026e1ae411e94210056346405484412e2a15542ff92372e2e21ecbd291e302f7150c5784117822e051605d80a7045a186c1c286a300f2070c03681ad2b2213a4b6093fb012619040a2802b0cf1051635c86b70289045e03c80bb014e0c4434f86f7058a12cc35c85b8814f02ec03c86f7070a186c1c086a303860aa405381b927f6024c320806d0056006c33481ad09d256540f6811e814f19fc33e88eb28c101b613f95dc805702ec30d86a300f206b4ac88129038604ac03e84e92d824fec04983850dee045c036802b014e17bc0bd81ef058a05120f7c02b13aa102c1f7966b00fe031c4be417ba6b208b499985bf0552553468c8740828b126c1bd8c3306f62c045e88bc916a22f5c34a82e70de6168410c40a78176186c3518079035a56440e184e92d824fec04983850dee0ac4109822d1202029c162849b16022d44173817a80db1bdc30d80bb00f204a403686a3035a070c03e838500660ca45e5868d1a9d045e0c8879b022d01e605d93fb012605141198078832318ec9794079812602ec9fd96c109d20e1403c831d042608b48b082dd028a126c0bdc37b177e2c044a9895717a22f2461985070d6615542ff86950de614e40f795b10eb20f54402881b104244b4012856f0b42169c0c8414581760e1403c831d0446024c32084e927f604dc0a28b0102f61ac45eb96b10cf105ee05d93fb026e0decb6084e9028a2f2425386f3070a01e418e822d17a21a5404985ff0aaa458416e822304261d643c88821102615bcb3185a1174a5ac45eb414581764fec09b837b2d82186c1c2809300f2266464e9161063a08b411181450d2a0b74109817b15ee14f4253849714162bec11f849915e1) (q (ReplayFast.packedGroup 6 0x6f467d80e71b261b646c7825f205501362ac85550076109c1ee846318f6360c02681bd19f5013607f80e70ab2155401d842707ba118c63d803d002a333c02580590aae40ac12e825902ba3532024c6b90a25010e2318c7b0386360a01dc427007633ec073803d0f8e010c6be8015199e012c02c8067009202446a64049802a333c02580590f8e00f4033824b008635f40558cb302d61f543f08049193203bc3dc804c8093010c6be80ab196605ac3ec875f0faa1f8401e80ad1af2012407980a8815b15642ab80f8815700f43e3803b19f6010c6be87d50efa1f8400a8ccf009601642ad85590aae03ec39e80ad00ce02ac0488c991a9a022c63d80f301a2356c1b684351af203e623e83fa81a3095c1288d231c2234ca056c03b01ce33ea055c015199e211426894fb0ef6012c02c8067012235340558d6f064a338c3db82f9068e18646ad40ab81de005466794fb01f604cc19b8d5b1a66350c9518d8f04b2348a048c25b04ba0432021c03b19f61f1c3bd8015199e010c65980fb098255da021c7d5007633ec0218ce3035a360a021c77d002a333c4ef8d8880771f5401e8043012235f4260803b196502463ec875f012203b40788c990153545463d409182de109c3ea87e1007a00546678049009b35e42c08d8880931f1c3ee8015199e012c02c85570aaa10d43dc824b00ce03740748c991a9a410c4e58d8e80871f1c3bd8015199e010c2ba8cb280871f5401e803b802a333c025855b0ab206d40d08c7b19c60234080873c802b005465980ab02a500560a9806319c600ec6ba803d0ab6156407e804303b6326402480910e7a1cfc3ea8769023635f400a9299086a163c6bc4015807635d42ac803d02a6018c67180fd0086076c64c80490ab6024439e87d5023635f400a87eb0aae134427883a91af1010e0a9806319c603f401d8d7500b2155c9d884d100861f8c1d48d7909e235f426090530235010e0a9806319c603f401d8d75007a156c2ac87d3023635f42788d79009e360c39f808d037a31ea01dc1530086338c026935b196600ec6a68c6b27624cdc017802d004e043c0568d8f015203e46ad83710f2e546c3bb80d0815b01349d8935b196600e401d8d4d01d209740568d7d025315346c440f9804e00b40178cb318d602a46ad837104b60524a8d8d2281a3542469140a9896a1b22021c04d00c653fc021404d82a600ec6a681dd03b635bc15e8c988087056c67d403b809a33ec0ad804d19f6010c6ad8c6b02ca10e401d8d8f04e2410c1078c9901e631ec0548111028502a62ac84d109e236246bc8d650ede0caa01dc16501ce01642ad855904be10bc01d8d2304d2014c68c80f3193231ec02480372876022c056873d01f2050a01dc25f007602b4690815f19c632cc5f38148809b010c6ad804d1afa10e4008807101ca363c19782691a66348c054934303ba076c0a68d6e815300ec2ab8555015202b44e587e8809b03d40b080431ab6016421680d11b7a014c699824b04e209a40268d8f1a4604a401d88170fae019c46080dd18f634dc64c40d18ab210ec2198d8f1af204a441a87e12a6a3622021cc6b0ab2155c0b1826f02b2010c64b84391af2056c67d806319c6125406881db1931057614b8d2282b715446be415981ea054e67d854f1b11053615f8c98823710a408d41498ab6155417f821c8253155c2aa825f086216a208dc5590aaa13041ef410d9ab603fe36f8d8e81cb098c03840ad89e235e4027805901521094aaf40a98ab2155c26884f11af210941fe406588720044a8d826d0062081c2fe8ef92a3d016602c8cfb029a333c0a98cb302b2356c0ad8d7d029231ac072405980b2018c667814b034232ca031c1d50219016602e80650ab2338c02c8d5b02ba05540a78d7d1966333c9ad815f1b12076c26884f1193235e402dc4811045016667180ab1966052c66781571afa03f402d80590ab615640568c7b01e2018c41a873d012232640ed80a880c71b7c6c7806500c6155c2aa85a8815b338c0558cb302ae35f436f8d8f01fa016c02c806500c6156c2ac85570aaa023439f88370b5102ae0dc8d828153032c0139250813b14fc22384ab1a5d024e0558c20811f0d340fa83b4803b00740a38565003a023c0568637089a02743b2800101fe571c0498418813b046c2b2801d0156023c05688e924a604a430784a70a2a02a45ca8b7724f61814380918f10d6105443381750fbe04640f9809d017e0722054c4a70aaa02a4622838b1bf61acc59f41298aca494c28a8add15422b244b086052e7e09ec1c59799048d046e2b2801d011e02b428280ff8c6e1134307848d1a8a00042418593115247ecbc780df837a3972056c08f003a23a4055856524a6007405680df1286302a06fc01d015602b44e080ab094e00742c5881524362b740a3950d172902b6253886523ca02b489080bb028e54345b040bbae5a2192056c58b1571023e056801d0056023c0a38b92811f051c5ca808f015a00740a38dcf15dd023e056808f154102b62b280ab24a602b43028701104a2194890879d0e1d027604e9762815b00ac63485ff15ba0b8405584a70aca155424c8c0b071609ec41e82d31bf656243e086a7199a4b92055c1ef011e2db456180a98d2e1814170838b2df1023e0a3801d815a0dec0478b6d003a02a458c82df005630b430384451336) (ReplayFast.packedGroup 6 0xd4c09589c6826b0f2c1e3843e826717c432a4117889e56b207dc86b10f24c0a07cc7fd0fbe43fc435930281e337fc2a68e02819711fc23d8e8a8147187405140b58902420a002c005022e02d40ef81bd01964a8c74240cb82660a041b78005037a02d40158117073a077c09b873b0aba19fc07c8ea50572404a05ac00501e2450c07d958b0c2e04dc099944105020dbc17a8005016a00cc8f486770cfe03c4b3786e701e207f4a4f80cb023d03ee07d81332b220a041b78129000a510417a80b5006647a433b867f0d1604d4040816f28161b9c2de8577079e115408f4135877e001207dc1332b220a041b78129000a0a94a2082f5016a00cc0de81170dfa0f241488d3501f61c9c36a412982da268a07dc28102660dbc0028313025203ea099c1a30009045e08b8004825309b4159411783464eda056c18f050d001614080ad2d9e001439d801880c709b437e85fb09b5001635a8c7f000a32541408ef92d9e04a41ce806305020aa4a3a8c7f015a3be4094813306de001488a8117026a074a08bc31725e1018e649848d023d001663f872905020aa4a3a80ad1df25b3c094813306de4a8c37e80632b821b6413688610d9a034c08b81a1028638c40028d0882873b2482a400584b63b7c002909a822f51d463f80ad05023be415492a302521ca4099836f00c6570436c86fd0d9a1e64069c5210a6d018e63f8281055251d464a8ef92d9e04a4099836f073a018c11186fd0d3e04542fd818b00660f2c08b8a2b01a5045e248811e80c731fc3948281055251d464a80ad1df25b3c094813306de0e7495186fd0286018c0d0898f2f9a063c0d38dc9091a3bdc01883ed1bea045c750841b0161045e71286d90d9e13bc2be8ed917c22e846038ab517fa2fdc08b821e828731fc14082a928ea02b477c812902661ca4140836f026a1bf40e980650f3104d60c7853682670e741b382f505da502c04097cd2ca504a6b569322824b183c229405180a20a9a091c12317ee14e45f641238a7e14ec6174121980e2ff49058b08823706fc00c4111a5a64b3a058cedf21363cac84a97190161043e30882b0821b113cb2f4105847a39b2080ccbd0a5903fe022879313b10016002908e81f719dc66440a78d3e029a057c379015d03e633b820c81d71bd469d40e5871e0b0a002c1570009038e35c85d681bb0d5c70340718d5a01c2011c2450045035e34181d681a3582c40c40cb80620642056c6fd1d2902ae2758146815303aca3b409181e63aca038c3971aa9019e379827480cb1b3c439405b98c2007462b40598c1e11aa027c01d14f1013618986770cfe0044371402f8a7a5e1a00cc04d001700bc797804f1dc203ec0a5800b024242a40178f2f00b2153c7d0805b009e3b843b887770efa211426e853f0a82426421a8065003227f489a8a0680b300bc79790a900b23d64005804f1dc203ec0a5854f1f4204849fe87790ee21ddc26e87670efa426421a806520c604cc198908d2002077c07283391d11016e0178f2f2152002c0278ee105f2048c3c487710eee134426e877d213253ec21a806520c6335c198805a80b342a42a780591f41002e0178f2f009e3b840338085083a10e421a843d2122426425f84c5214a024442294fb09be01c48559099212200bc797804f1dc2052c6cb801500164004a3181251fad002e0a5803918f21dcc092933f00150246855802f1e5e013c770814b00721dfc3c1877300e23b441bb90011fae081400582f90ee901c607380e301563e82033c02f1e5e013c77080fb02961fe494c84d1026a1e0c032801927e501960178f2f009e3b840a58039009601bc36f855d215603a421786fe80330be40178f2f009e3b840a580390096418c395803b0aba03a412d9173003210bc84880652155016e8a89000809f01c43fc402f8ff200bc026d09f0a9a42a2017c0631eb20134278909909a242a4210802f03b63a2406e858f1ff2016c3b49091077a1d7485281bd1c6a3544af8402fa1520134278909908f61084031804f09da13cc2688d9924a207149ad802f004e043c7708091199615740748f5521220ccc3f580391b32044436b8c8b20c605540334091a152426423d908d2d0a0dac054848901da0242055c1bd1c6902a673e8a53072e2882048c0cb091101360b0804d0285022e9ce858c809b4d0c2308f59011638d40828ee102c236640ed84f71d12035c04893cd0ed6013483186d70d962682048d0a908ee12044589098809b00e41a18155009a1d4c20e8512809b418c128825b04ae400481b804d1fad022e0de90a480e306e48524059834e4292026c26928f1010e3279404807709a4038401582a600ec6ba81291afa10e400a8ccf009601642ad855902de01346718101011631ec01b80e3011a1cfc39e875b00863264076805304961d3c2109547282a35e2021c015199e0404021408b837a360a026c03b1aea04a46be8439009a134494c404d802a333c01d8d75034232cc07d80390096156c2ac88450efe1cfc0d3804d1af2164caa68615034631ecaf2808b1c3e3262026c5590aae0652021c0dd007635d400a8ccf009601642ad85590e7e010c3bf847708fa04d46bc84d125ed010e2ad8559258500ee2ac8555007601346be842902360f740218cb2809b00ec01e8015199e012c02c85590aae155421383dd08c6360c63d804d1ab6))))) (q (q (q (ReplayFast.packedGroup 6 0xac634425b80562e4212cc02b17f1095e0158c5684a300ac629424f8056318a125c02b13c9091e0158a8c847f00ac56e423780562812110c02b158d08460158ace841300ac56a4205805614da0c6c02b1745062e0158bd882f300ac520416380562f1a0a6c02b15fd05060158ab0825300ac5a7412180562f5208ac02b129903c60158c4a81c300ac53b40df80562ffa067c02b162d02c60158c28815b00ac612409d8056303a044c02b158101ee0158b6a80c300ac5f140038006037c0c286fb0d8a1b4436d85bb00c223ac03d80890a560934639806f1d7d022600186db0da21b1406f80610df623ac03d8737037e18440c293e90df614942f68c730cd23d0a03dc185049a17442928527015a17942fc81c7130e0ab2030c02b01be12e425b879b00f619c4030873a80f71b6c04e807b2cda0934911407b8006037cb3c80b1013a1cdc362851f038e06fc25b84b90f3612c436886fb0dba16ec0c286db1a5204a402896e70e4e01ec126933d0ba222f40f48dd704420a3c067930f004237c419080891d7a0384078802b1d7a00846f8832119c20b4c91d814d1732048408a875482531bec0c2838712d607aa04ec02b000602c428f81c7037e12dc25c879b09621b7437d86db06861cec30889bb02c6194410986331a520e840288393005602745b68ac302f230b204ec38b0139045601085070a7e3adc0708e44813b1a845bb809d16c102c625b800309721e6c34586d10d8a1bec2dd80df030a166cb0580b103960a84108826529aa3432058c0df0b3612dc25c879b0d1605b405840e181c2497206fc02b0df6037c47582dd00fe04a47758115028221949c08a2f1506286c0b4c6ad27d5050687f91212e5228c48e98a08822b00ac5118a0f13fe297c8d28a60815b02b437d817307ce54ac08a932082531b44362807f015a000c12686db02520fac0b983e7054214c42d2412980fe1b1439b94130281037e09480df02da1b743cc416393765b4a094c0df02da01fc36286dd0251037e001807f0d8a1b7406f81bf025314c4094873702830e7ca87811e82530e9411b40df896e12e43cd868b097a02c64d1953f04210276283890e80ff0de4001c6db00fe000c04e80b102da037c90e83bf0551037e126818501a3166c29380d10a521a2cb3685f902c502c604e86dd08cd027603f86dd1cba09340de809c815b1bec25b8f04800700ac001873a813b01bc154407f8056000c39d86c50df61b4404e8115015a01fc290952b11d501fe36286fb0da2027408a927f0da21b7404e81850df61b1436d959d097a407c10495f30e3a05047f384672286231403f9503082e104c058409d81be582c294916d0db61b142f68527013a08142cc90f3097249fc22e868b2b4609ac36e882b025213547f383ed2e322952094c26b105601ec0948d0681bf1b7406f812902d207220a8c1bd189903a6a6a81c88007000c0c7828700071cdc37d86c50da21b7436d81510bd204542f9824d000601bc11f4003897200b4126864118e6000c29583a1047a422c8428f251db610b4074825d18de012c01c93c50aca52c4840853107dd0546125824d0e6e1bec36286d10dba1b6c1d0823d211642142168247205203a412e818b05ee23ac38e896b1e4a012c0a883db0c8218dc31987b324463fec8418585031a491a0c5c02900f618441ed8671055618cc06791410315092e36d8c3f048f093403787370dba08fe1d0823d047339ac84242379dd6014204ec3cd0972027211ac02b14fd08ce0158a7114e6289c89f8a12845b00ac541422b964614e45964229868a500490340219b020082112c01d15a5026e04d801282bb221c0ae83ad076240a210fc63d0e11087628f85d4843323ac8b0421582ca22ca075c4a50d2a03aa107c38b071e2b82065c0cb1d1d08369839304840f5b240c78238804f00b4013811500ad080e3578d1283fb0dfc00c41f593aa00ca0ebd36f0035071671d854d1c6d068e771854d1dcd06562a8854f1d39064635c823683170adc767417987165bd20b1d33d04210576443905b075e405a0aac69f061216e20a9cb810a762d8204ec45d006501e60a98b3100f22ccc04e8b1b02aa2cd431a873523d9055650a80791666027458d9725164a054c598853d0e7238fc9418b2f15f20c9c589407982aa01e20add593028d05560a991f1166102760aa8b33013a01e603c8b34813b2c4c0aa8b330d2228541228b0709262be4b3c809d164905560a98b311c7e2cbc3578557090a1ce430683810a6614d4a428b1315122c9457c8ae70d320b8487b415382a62cd410d81550e662cca0acc23925ad05560a98b3511a6235c50a8ec52cca2b9a0a9cb1300562ccc0a988652e95054e87f8a150726188cbac91c923362cbc3558b1b02a62c94bb282c9160d054e8378543160d01e603c8ae702a60564592818f08ae055488b8b1b1626150435588df01f62cc440397832259056629e8a1502b20e1c1b08b1282b301e49108ae682a72c1c0a986c71649054e583807915ce063c0aa815326fe2be20a9c54325565bac4328b1b21fe47841c38549142901e60a98af902aa01e20a9ca152cf201d45924079942a4aac43290ff23ca124c5838153164a01e432b853d09462c6c90080a9165d05563488b1282a70614955886521fe124c5839117163615043d8414d997e153c2a68eb88293) (ReplayFast.packedGroup 6 0x5d2c43280a923820dba055c0fb06ee0e641cb80ab028d0e6666d80f8815703e41cb84790156336a1bbc2fb01f20e5c1ba8a0d1b9e27f207dc381072d03e617d8a4f01f202a48f88a5281f3293c5238a45094a141c8f88a530d5647041bb82fb01f6201c27083f101f25d8c1e88579127e292c2da8a4c86ef0ddc17d43979442224444782fb072e294c76291f1149d0e5e510838d05f629140549381148e470443286ab2a090dde3488a4486df43fcbbc40a986de08cc43290ff015246e4bbc40a986de02a438c8377070b0c941c0c37900310dde119886521fe22dc119886521fe14f4900881d2426285a1b7c0a90466219487f886b0f5e0d5c38c836f222e4dd4a2b83770722522c40e88b52e22066c5268c8d13f90dde506849314150dbe0c780a884674e044e08a59269e3284aa489fe815302a443b874727023242054c0a90e323bac79b823281530e4c8e497110152095c51040a9896202a42868a1686d714f40eb807510ee5eaa187c1d7061d09ce076827286c31a7408786e50b7a0c9218cc37500310c5e40a887110150b660c7937485470b645ad429f8502564435281b1035a081477c89c701561874a1086870bda44a4a494283831e139a0a9c5632e9500be017815281af12d403580d683a7074c46c81c881d71554075427f9d624bdc97c407d8c3a4c5c03e803284af18bc12b886910ca5542129d27304a60d243e18813235109e629e8541057d095e13d83990c5e483a0ebc80d0e8e202a0dac1d718fd04a656f8257169206d45a8812923a654bc43b4257836a2d44094827915221a4c1c8956f169a011410993dd0f4a1e9c87f886b04ad09e66f281b516a21a8413c935884af1c042e491d0839f1a441bd41b5943e47c45a681e72449059e07a9434821f1b9c00186e08167104412b938110ca448471580b32c5e2b42059c10f06f202cc0b3825705f2043c0a38bc90c121a4c380886b10e21e9c3a58b2d03530d149ee83b304260b3409b4167821e0e1c9108a72821f2e04a8682570d2655a2048c2df2c4d00ae007802b21c9022e69f8f34802344c40089299011602448ef942081230684b3780110122057c0f8409181164a6421a81b91ed206d40db966f03b6024419286470c92043c67886fb0cd1043e32486cf0d865e042fa95ef00ca17a43974091a53210d423692cd01b223cc876408ba532059c0dc8f69036a11b40db801103e6022c07e80910dba04cc96680d906f62f6c4f5818a81fb1904059c3250031024604883250755024621e8c4c8117477c00386b52a1e06e40d09209016500460db80fd2b2a022c048801102ce06d47b482d70352043c2bc83e8835317dc032856081fb47c4048408b812247c4b3781df011659bc0dc809119e21d8c2f285ed03ca4a62048c167036a06e4b3780910ec612f42f2802d00da04b2048c1b92cde0244192800703ce02ce09190a0812306e40da966f03be3da4a148091000e079c98682a308da048c723857d174102460b381b503723da49ce80530f72163421e80b30b5e46fc9668b9f1741015e37e8183042a07a2015c54d21d9009e07e92772c21006e2fd82ed010e5954015400380ae000c1a886fb0d8a1b4436e86db06d61cdc048821d004e586c1bf81a912d6006c345852104fe1c9c0e78283062e0a440e4428386fe5bdc8a4427f83d60d820e7d4cf053d006e36280030df60dac02b8737012208741bf961b063214b4ac081b1003506a61be836f11c102461a883532c360dfc25e8283288609fc1119149035202440e741a9830a06a400dc39f0036537a1b5c6dd0006015c1b5436f87061c521b5d61b047a5654028428d8c8e0a321b2c5ef051a30fa1b0c19f00a10a2e1cf950e850712f4a2182232836452448a852881a30a2c058402980520a0a02bc6c50006015c068821d0bda0d4c36d921d0fde31cc6d6832480af000c02b836106a60d44a218529044627a21b0c003006200a40dc81bf0507088c32d405781a2000c1a984bd077e23140d38d4f00ad034606885f9050609fc0c2805682a32d5417e80d3a27e2c0a068c0d30f8a1b1400186fb01a6166cace802900261b6c2f2852302a21cdc11180d128420dfc98b415180061b14069959d0df6166c01480130a46115c368835306a2510c38e896b0172586c1d040d38d8a000c1a8821d02a2034cac041518df603d40a883250c8e0ffa0a8c73705b5034e36d81bf02a21b6c00181bf0d1606e48a485210dba0c940f392a32be634a4069843f2cf20f12069c3510b4501fe377935c800701fc001402b8056034a02dc02b00b50d7e0158b4a869b00acb864347805638b206ec02b01b90d0601583c2867300acb91433780564a22199c02b0dd50cc60159286865f00ac7d6432b8056489a194c02b1a710c9e0159238864b00ac39d43218056278218fc02b18c10c4601589ee861300ac576430780562caa182c02b16410c0e0158a6685ff00ac5af42fd80562fba17dc02b14a10bde0158ab685eb00ac50d42e380562a7a164c02b122d0b160158912858700ac53842c180562dfa15fc02b18610af60158c50857300ac56c42b78056297a159c02b16150ac60158b3e855b00ac51742a7805629f2152c02b18090a860158c3c852700ac622428f80562e52143c02b18cd09d60158c4084db00ac59d426580563172131c02b180d097e0158c0a84bb)) (q (ReplayFast.packedGroup 6 0x5260a49665002a320424c887101561d2c01185471cf1052638c9665045904c69b2839d002a04c4169855d02924a341bb414988d20054003831325ad04c69b283630031048e1029520823f58bc0a340f985c208a2031c6c100c502be30880ae81a30dd40a440c58df2087a061c391121102c614c872e802f0b9c07c4015823e030c00a80b1002e079c5f0853b2cca2da418b921b24e62c52061c017002a02c4615853d162a075c43b91d2808306040628d52802f034400a8c0d016204c400b83570336048c00a811f13c60664615881d10ee1d1c4e08c1d00820bec9f44041802a2f8406881230f52030c6114017823e05640988123002a2da41738015071202c4377804103ce59e45f08017088609ec41e86310c1217720acc123002a02c45b48abf07122272068c0150822048c068832500320de400a8c2b01622da48d2815881a3047c0588015131a26440f389e317c203445b4920b24e61f0490b882d184620bc2c491eb072a0b3c16883f306964f120acc31b157d04c600a84108247005458a411f802a297200fc1850321005600f80b10d2200541a48a18817720f4a868665044d007e00a80b1003e02ec2d580bb002a02c4348870310ca448419280b1003201d4a8681308177079c00f80b1270221948f280bb03162ca205dc0b10ada005200fc0b1002a007c0f386912cf20d240588b0907322bf200fc01f00830c940fe401f81621a443818015003e2194890870e803f095c0584015803e05d400a804102b228b2020c015023e010200ac04101621a4400a8a2d16fa079c38180bb16b900560209665003e05d4058869114de3284253886b10ca47942c580ab06f20054a2081232b22280a091ca1901621bbc9d3947b14f65ac4532404181621a4419287030032219487f804106f2048a0c5c4a70b162c22091cb7d172614f4091404181621a44381886521fe066c1c28122803f02c4348801f0336010419287030032219487f837902475de45c940418082007c08fc1e713c659e491d4041aede007e05886910246129c020801f036a129c05886910e0621948f2937b0b16047c19285010056006208fc0b10d221bbc0f3839d1c12300c5848d49071e2ad41b99086803f02c4091917f145a007c51f4041824602c4102818b145a007e650886523ca4dec08f801f0081062e09184a701621a440c581b58e0621948f2937b0b1614f45ae81e71725048e5378b7d0246062e0ad8204824729bc09181831ec5048e05886910e06219487f886d242e062c0918c5523a62ca2091ca6f03ce0e740918e09001e313c59484d70b1225047ad83f12e15062e5378019064a0e7426b908682630dfc56d40ebaea62192066c509028d02c611a80b104b6062c12880cd03ce098c136813124e50336058825b01d6097419280190f420dfc15c40b1846a02c4b3283248163033413681830316094416a825d0722564415c8723016103ae0c5825101d614ec13140eb81d6097419c818b846a033425896872b2e062c2498262819b033413641318f86204cb3180b081d7079c11a40cd819a08d4075966504b903ae066823504ea03ac128839b091e056c0c540eb819a08d406dc3790da5033613a80cd04ba096c0da887b10f2485c40385410d660c8412580b123b244b4075813107e2099497c824f04765df48f583f510b6036c44d41b584ba150487e825a819b09d40668507016103360da823503ce098c12d827504a2111c35980b11076080c066880f049e0fc407592f904c906d611a81e704c659e41a3411f833611c2065d545036a032c055811f0306083a08fd0890a9e3e5a065c6bd2a8a1cc41b696851cba1b74704852f019649248b8811f017e4d82065c0cb075a178c7ce436da9aa03ba0dac3a706da477c0f381ed29aa5acc077c1b501de31fa1d3c36d23be079c0f681eb29aa057c0e4436da3be537c426836d145a09ec31e80ab0c3e382453d85570e3208b41d3838b10da4224496847126fe28fa1d3c719045a18d464f436d86da537a1d2c6dd1cb90db631e837686a3164c8af846e806303bca1a4029806200a2198ce092a8a1af4b4642f3866202cc02d8093094e00741128951166a352462d42a185260a84ac9822085430c1435696af10f21ebc66a82a1030618cc96b83792cca0784687867f05e61674ac3917485b7126c0d2c499031903d634e805a8083069454040119c364732005c0111c4a1b7400540118dba0044005c00f0015004600880f5074e010436e86df06a244c49ce9221001606fc16d90c11c523b4a07ac6dd253210e41d4800a80831b7436f865501ea0db402085df07490ea60dd81bf25990e5e1c58393051d010636f86dd0caa03d41b6921100220e9c02091bf040a43b2020c6df0dba33e40c28019037e14a2008d32b02de4e741aa929908724e741cb83a70d961b5c00886dd06a20be405f861d06fe0104b3a8c8f042a46fc65243978d961b7c0b79131273a4a643dc8439072e165a1d3c6dd26ca0d4636e800b001e44c436e800b001e06ec649816f037e178436e83510d0e1ee421c85af1cbd0e966809420845b0dbc11643998c12379c4e443979e8e4d821bbc49901550dbe1b791f1046a0a2e24c828b01550dbe8f88235093202ac24d801f02f10a2e35a828a85f71a2cb6440fb998602aa07cc6b30f1d02ae07c80ab14a503e617d80f9148a) (q (ReplayFast.packedGroup 6 0x26cc49c40cdab26006a055d665003502a60c28204810f07ac00d404f86ba006a023c1830035008e0948923124e3b1200dc0230152006c02780471449013e02780cd0505006e054804f019a006c0bc80ab010e008c5188a6114d24e04283886b0fbe5d8c1e8818f04da29e4992937f148502a60668087015228740668087015202ac530938110e21d2c43587a70036281c0118a3102f20e3c0d4404f819a006c0bc80ab010e08cc43587a701a2281c027804504264f7450e40d1810e08cc43290ff019a02a45319778809f033400d804f01650336055830e818b06743d68747269d02ae05580a5049e00641bc80ab810e180400d802313f21a4c1458a310c46256c066401b8046006c06880ab093604a2055c0870046006c0728a29138221b43ff80d10c025714011801b01ca28a40758a310d6a03442cf85a10d4218e4ae080fb19d65c8424c80c5015503ee0688023003603ac518800709325c02072c02300362824afa8023003603946f286a081cb039406840eb8046006c07d8a250d561c64068808714461a44775969881a3008c00d830f1462021c02380cd81522892023c0eb010e008c9c08a228037006c052824f0631006e1ba80190036011c850854f1f35011e068921d2b220dcc0d09371193a1b6c1dd401b82d2586c0438169019a011c34f8375003208cc0548a61049e1ae42a288650166129c0ba801b23ca1db428c404785da1a7c02388a7040905a60668169073e537caa2837703f905a60118087015228c2066c169019a0be40118087035a289451381d7103600941198a2310d6219434887df23ca4ecca5d883b004f112c01341ad86ea0064102804726ea06b40d383a5193905a62988168819b05a4011853114c65e6c023c0cd008d05a61028023010e586c5128129144608cc348850710d64c943ef8a292ce25d8a07dc0a9010d008e1168023010e27dc07d8a1d11de02a450840fb804627dc04380fb2c9a507a07dc357046a1cb2011c16906ae021c17c869f045a283c11b86f90e0621ac43287df100e47941208a1301f62844ba380ab0c7a008c0f192d5256a4ecc69581f3141604641bf86a7017e074a07dc22d141e090450984a7010e05a411b870310ca47941ab858b01f509060438169045a08dc381886522421a7c1208a11114e0b7441e4241810e05a4116870310d61f7c507976307a24ccc03c92c52826282a11bc22d143a095c043422d810e05a41a44179810e1a446444169810e05e40b4865f0cb20d5c7759553115905e604386910d261a3c5078a5913fe0d1c6f28e6514b505a6043869114c1051e354824081c308c4131408785ea05a40a380e10aaa0a8415b8695010e0c0c1168179094a0ce416c8236845b129437e822d07221ab437881b505ce21ec43c9217100e21542838541230613941f8833506c60a9c2a5884f0156167c101844d01ee19ec2454087856e0a840b486fd05ea0ab434f82ed06de0b9c43b880d0d720df404382c305ae598c055436f82f205a415682b705ea0b66116839106de401416c82c2855b0adc0a380e102d20bd411b83390946129c161932905590ce611686ad0de234b443b82e6855b5adc156817885cf474c1164147854205a4352861705021bf41b78147030e32ec0bc8339055b124c05542a186de03f41bc816985ea0ab41738169045901c61188070814b190405240cd8c820332077c64101dd00c6320803082cf19040b340cb8c82032a00ac2a100290a36146801486cb0d9400a401b8036005202cc05900290a8e1518014835306a400a43d5a7920052092c12500290f4e66f8014826704cc00a410d821a005208bc11700290f3e2b0801481ff03fc00a4137826e0052053c0a7002902be0578014879b276400a4047808e005215dc64105750036006801487975e0400a41e183c200521afc64106bd0f263208468816302c400a43c78f6a0052124c24900290f164b980148787378400a43c18d7e00521dfc47300290ef66268014877730fc00a43b9918600521a7c34f00290ec635d8014875f1d9400a43ad883e00520f2c1e500290eaeaa480148753113c00a43a78832005207bc0f700290b2e1658014873b2dc400a439b9a8a00521ccc94f00290e163f28014808b011400a43739a7a00521b6ccf900290da6204801486cf17c400a4363927e00521a5d1f500290d1e9278014867315ec00a4325abd60052190d73500290c6eb3b8014862f563400a430fa3e2005216bc65300290b56314801485a30f8400a42cfa906005215cd23300290a7e3208fc08533484c00a4275a5020052136c57900290996908801484c71ef400a425da4e2005212dc6ed002909462de8014849f1904192424b8b66005211ac737002908a63258014844f192400a421f8c8e0052101c637002907f631a801483cf18cc00a41e38c2200520dac60f0029066e30580148333171400a41918b8600520c5c2d70029060632680148293195400a413f8a7a0c3a098ca331c85033606686b506f2051c05f91e90bf60fe4a10829f0145029600a81491f8259941bc8187027e029498c83690ba245bc196802306ed02960a49665014a53b4098934b06f2005437e83671cba0ddc00386cf03c502960a48fc12cca061c9a58379002a1ad437e959125ae51040c080a506ed060633b94ef0b6207220a4c01505a605220acd10309e9) (ReplayFast.packedGroup 6 0xaca004c017013200240df80fc8013024422680bf0c3a01f40208017049e0084003846f07a202941bf80770012300203bc38d04f2028cbac850710f221dc3ef8807222649cc05d8076814b005c07e40a384f21e841104099ace6024203ed6790121011e99580228083005c12782d30aba50b414f80410306564c9c88379030e0f2409686770cfe0c4c02686810391010600b824f05a6001c010828f072e010417280ed0581010607682c1088e176c222853d00464e1c05f887b0f460b1c1218e4c802f001c052835d002e126417f40178932008400380a5008e59e41ae8259094e02fc30e86b5066e0d7c13d838b01321a7c1fc837f00da0acc06f86210aaa17fc34a82a50c72044caba801705fa035c342840f05e20fdc03e8041057502661ae82f71cc20aca03ac5d30bb60b841c680d506b100860038021011201d403d82d31cc2033a03ac15b01210086003849900c20d7407a4007893203b401080750146001c07e80ed004202cc30096f310da21943d190ff0726349c8e58379013e032c8e3823101322b92065c8ad1951028e0768007004202cc03a96f310ca43fcad78b04813f22b435040758d22104201cc18306f2061cac995bd039900860038601049e03f4010870510da1ffc06d82d325220dfc2ae859f052a00e4032c393027d00e600e9003171100860108038807b168c60040398c0201d400388fd0c021c1443687a3117e3392010c0f5000f1264169849b00460294003861d017e39dc1ae860104361c14438874b00420a54a1686250b2a167ca0480a3037e00e4393820f00a100e637c8669041e0edc2a78551032a4fc47224021828606fc010400785a61264003835d014a180472e81f30e0a21c43a5820f076d001e30080ed00321c14438874b000e1be401c80650d9e1b6435a849b00460d740528499007a0b3405f820f076e07cc2a780cb03920abc719809f17e900f6300870510e21d2c7d98ed90a9e217c0de82d3076e0e1c63f94de807302441fc86010e0a21b43ff86b506ba029401c92910b3e00f4350949509322d6201ec37f017e187403683f90d3e1be431c85972be6164c454846f1df2456c035942d0b460aba01cc3f90c021c14432912110d61f7c43687a319ca20f401c803d104a19ac32f84cd130503d61bf80fc81db4cac04840db814a093c1c040d98d3e03d2068c90b22a9011e023801a8123126c011c01b01b6008c0a2830f01b6008c0a2804786ba0b6a011c0d102520de401180db01222acc349804701a204a407e934f2f4e0e1c0768b0081230344094961b008f008c06d96370046036c580802301b60504438874b10ca479443587af0f4e2f2409080d9008e2acc34983450122006c1d9814d174a162cb31866327fa4e4a0a6c0d102520b4c057404781a204a402385448243008c06d8bc901a2254c4ab886523ca52f441d84490896048417482ea82431acc01180db179214e4685837a81a3008c06d837b2702219489092731601008e1878023014a04a40e796f310da1e8c1bd80d119c9036e00d80db040e053206dc14d2b26054c43b874701b6048438181210cba1a4c5438aa90e8a2a8a06dc719029a036c0f0415382a60e1c06d938723a647242a08afb01b20a640bd4153a442053206dc39306f6054c00d81210d22053429e80db024255bc57b415382a604820a6c12904ae04820a0d38106f5048609080cd024204a40a080350299050629e854102ad04860a08163029a0e44356969b10f21ebc9318cd5046204820b1c71901fa0534311837f02820b4c880412184c604820abc0d902c61ae40a7c3830035052e1d483bc824b0a241dd4037874208f401b41159602124c586410186da040207dd6e1003503be14b831c809f1a7c37d896b1e75008e995830f009e0c3c24d8499031a029401140ed868a21ac43887a70e964f741d98213059a0c5a075d5c92a1614aa072d5330602516a05cc74703ae4e04208408d83c60b3a02ac1c9222a0152025c3c7078900de00d8087006e06f4025800f03e20234b5980ef061d023601b808703f6012c28785a3037a06e4007800b02de13448448f571db63c9471780fd02964fcc04683671faa1e2c13482610a2a14ec29e832d040a03dc586404ba78219bc27d8037010e0df410281bf037a006c0f881f903f609cc0258b7b017210cc9b094df049e049205cd11500a5012e27d843706ce0cc41274037a17e0394043801b03e200dc076804b1eb607e41b380b901d6038c856811501f638e208acf3109a2045205cc0e5010e006c0f8803700963d6c79884d101f638e405c80e3215a0456046854d2a2642e43af800b0f0241a40a782b481f706ec84340b9803606d4b7f80b881d703dc1cd831b05960ebc14b8405220605ca025c24f218100de00d96b32cca5514a6a81fd2862038c7988e39007e012c01b92371d8a0692072c08701ca045479840e5803603ac904808701f603947ad40fb857e14ec12282fc81cb3cc407293fd1dca06dc84340e59e6203ec29d80e481f7006c79881f3210e4e040db88711dca1d2c9f98bd3048a2c0a075c0871e6203ac07d811589b2137485c90b3086a4a6207dc0fb0a7a0a4c843910d06fe10ac53640fb81660afc12b910d16dd03ae7ad851508b6582c07284d909ba42e4a9990b281cb421c0dd81b71c723b940468c748087055c02140d1822a)))) (q (q (ReplayFast.packedGroup 6 0x36c15492a304c6035411d8ffa80870dfc05f802307b2010c0258205037a000c077815c8097001c05f837f03c63674856950b2b9251a4b358219051a0d94b16830b0555010e0e190868053001c1bf81e304460bbc036802919a2251c0e186dd128100e600380cd06fe1a7c0f180392b32082c16797968073001c01f80db012a00e4124900901a900de22b80fa8067565c00d402d8d1e1a4c053401387e20d8a005c005007e08140058005034e001c009825d03b600da009c00703f207ec1b3800b08be00140d381bf037a004c01b81331962012c8448e83016a2d4a009c00b000e07e40fd8367037e06f404b800b0d7200cc0028007034e00dc6588001027a004c08581f903f60d9c00b962d28b600b40ac84f88067001c1b483990b4500b622f80050372069c0de813302a607140d1802d005e095c199402d9eba42ec67780428027001c0dc81a7037e06f467685a305a20da46478d532b3200ca005c007037e06f40fd81f906ce002c1de800700260e6c19083c3192e1adc1cc40138002001c0da8011043e19a2005c00703f207ec1b381bf037a0ef4003825d025a00440d381f103f207ec1b38001000a06e40df81bd0016052c003808507ca0b440c9912f005a08bc8ba81331dce3d748358fdb0402401a005c00b002601bc43181350975025e287814a812b0ca406e80d68027004c0d381bd00de001c0b6921d0da21b140018001021625ac2fd8097080e025204bc0070002089c10f8669007e07c204ac3c30409004e03780070da21b1404d8095000216e4126815509420c341ea83cb012e1004009409b80de0934037800702da4874113821f0d8a000427e84f902aa04240ea84030136074204ac0030129056e09690be812b04b4002803f026642fa008c09500223002026c04d147900de0268036822b013408a4157809a0d8200ac04d0029054e02682f2829b0134b1940b3809a02ca0a4c04d04550516026822482870134106402f809a00ba02dc04d00b5024e0268092803b013400e40c1809a03020a0c04d1e7504fe026819681bb013406e4137809a40d2099c04d047904b602691be8253013493d4121809a298a08fc04d2b29046e0268326822f01340bb4113809a0c7a088c04d062104360268b18820b01345bb4101809a2fc207ec04d159103d60268b0c81e701345b040ed809a0e8a074c04d1645039e02681ee81b7013415840d9809a0a4a06bc04d051d035602682868177013411f40af809a2a82055c04d171102a60268c38814f013456940a5809a316a051c04d158502660268c20812301345b64087809a2f9203ec04d182100460268011010e00148df807c810f004404880070a1e003c2888205017e0ea404c4011812a004400787f880230134003801b030a0254898801102020d9c0b2816b2e56021c3d580e8813331fc08b40958236024600d804d0122001cb9e81f903f604cc1b3809521da1ba48df806f0d72029c1264095ae7a001c0fc81fb0266024404a818b0e4902560268cc08123001c0c285290bca17b415c973d069e0db413885a280fb0134082407787a20f64a09802280e7128cbc291c30b3e21ac92d945a80d3001c006801a80c7078c101827504ca0d9c08640578c1225449b5403b800e006c01d800d830a003201dc03b000e080c0f181e52532006c0278205000a004402683a1053900ee01d801b009e0814002804d072e0a6c8438005007f01341d0403b8036013c0028007009a0e5c102803b2cd6008c1d0803e807709b4022825126b210e401d829504cd013e00383a7009e09b402283e51ed200ec02b405597960a5402a803280af001c022825d01920f0405f829500ab05fc0e4404f889a001c0da820307364d7c05f83508063000416a40118dba00c402a800b02e2001c00886df079e0524018811106da015c36583d3040a01341378355009e006a02ac1c7003100c600386df029209bc1b6805704b61b5c36581710016016401192cd01e60a5c3dc896b21de43447de8fe11e821c340738d1e8023015c00381710dbe05241b6826f009a01540d883d3226202a401187b9002200c202bc1712a95015600386df06da016401192cd035e0062026c007061d01260f1818080731adc8a582628063434c2318e4c800b02ac003811f00364e4401c8005015e564c0c1828106f20a8c018824d00aa53540f48d0d117609ac09b40318d16012409b80312c5a094403140498cfe19dc057828106f20a8c0f186fd0452087c0c586692c5a1c9402b400586f202bcac980050316042c04a91bf00830814850403980364e44ac9837900720014085804c8073001c00d80af0306078c9c8867f2b260eb49f294d50cee047c0f4828106f20a8c93c83b10063081401c4007800e006a010c4570b81005e34e8b7a80130ccc3d04007800e0024048802107f21a7c00b824f0932097c169855d053e50b4226861d0062012403980692926164c2444031802e093c020835701221264169855d071602fc22f803102ce3f241d08efc8043008400380410012005c12782d30aba0a7ca16823f01fa5624ab6878d0fe5008600380410012024400b8021049e4cac05982d30aba0a7ca16838b094e172c2ff831f07f208fc07e956d1bf61e341a186a701b21b92004c021008201f4003800909320ccc1c68259200a0b94011807505ee0fe406f86952baa) (ReplayFast.packedGroup 6 0x1d2c43587a70d22003c010802503060e3c01381a901f9009e003838f00524e0443587df0d221294bb186b307a209b401382dd25ad009e00387af00521bbc42a898b026e029caeb8262804b001c014938110d61f7c43286910dde009463884a52ec602bc70e83d104da02aa012d12101fa5434082402180520064348800f004203341a48104804300a463886b3019a001c0088029270221ac3ef86912ec60f4413693b30232129417c886f0e9221948f280ab258a262c01182dd004202cc094883b297a00940134021800e1bec001853108a20c8c1df95cb052100660868019000e00a4010868f07560262010c10d005203341a480908033001c014804d014600649ee8213008a024c059932b001a008c24980868033028c01487a710d64d3a007c0070052004400c80b30056006c01085050dba003c01e810d0086013404980a30e0634740224043800e00440148019016600ac00d80210a0a1b74007803d021a1ae43e680910756482c04c403d800e0a6401486ef0d224e04253886b0fbe131c26583d102322754136803d00f2029403f935517e6051201ec0070052007468b83710046032412e402b807200a400c80b3005614ec3c3810d0122094c014402b8052021c07a856d01e50066258801b2d0e565c011803900524e5c4329121092603d493980f2802f117c9cb849310ca005c87f8f01022a0e24079401790ca43fc4d38115010e040463880f28023004400d8007001a004400b802b00ca001c0158203002e001498384112702219487f91c900320d8c1c2954d073a008c10290d107b22de489f80788033143459340178022005c003802b0032003c10180b30036013c011913b007a0e74054403d938221948f28d170181005e003801700c500ae008800704060124003801b032206642d1803d005614140218122807b006c0158505000e06d4008834b04ca066401e402b8036014c008804b0086001c01480690a7a084418380050582030c031801903e604ec01581b3028101a600390e90a22018a029c0530096010c0148221057e0c142f5809c80bf1e84044405d8f42084202dc02905ca16b403a82f680ab00a417f82c10b5a01ea029c0290726001c021801100a6008c226820300521504355804b0e3e21e443b88072226015425584e107e2121a02ac0070422096c16b82770502458c1604053808600a401b848f009608441c082c10cda1042025c04b0022001c12d837f00c601541a9899901624a3a025c01b0022010c005802908ee012c02990c103b207740ef8f6521da3d0475285412e6601740be405380520e1c1c693530581012e29e90ec808701a4008404189265d8c34c82f6806f0e4c014402d800e00b436d819103321b64114837f0036168c08f8106805b001c01b802901660944016870310ca448400e8145000a54340554037800e010401b86db04960944114859f000a0dfc6688999009610449c0886d10ca209c87f80430a1a01e2025c37f1332334400280f1057a0b0431386a9071a466c43d88270822010e00391390d2a008c05f973100d60f4c10983d10ae1010600380370db61b64114837f0082580c08f81070016006a020c37f0a7a010201bc00704a2092c01b853d000a0dac02182090d4201d41c682e50159010e003824b0b3e094401b800506d6010c002836b00be0c22021c59f0a7a480443b91132a1a017c12340378726001401882bd0422051c1604031806e00c48e488d50b9e21dc5658e6316f100de6238605013d00c635486272afe23549dd4021800e005c01b82990d7200c402184fb080a012c1b38053004233ac071826d02a5010e0188043009707ec00d4043800e00c4658825d0d725d54a35826d002e00dc14c836700a633ac0a94031806e1e640038017040a0ebc010825106ce558405e83208043001c1cd8405002e0ea407b40178062005cb6b84572dc25adc010819f01da08e200bc0070062020c0218023009605b40b0805b00da094400b406d8b2644a427f405b800e0b2c0de8320809700c40218023000e06d435c8203073609740008139090602843cf8285007e04cc028404388be081402587988063020404180310046016c03685a3008501b6018805b040a1e6202dc00701061bec22b801b2b2e19d4345867d021e092c94d83ca80ab0d4c095837f063900c600380310102016c02a81b5010602fc1a8839a80ab001c101804504da0f341f1829717960ee41e0812700a9016e00381b504060c9412e80010d1a0f32018c0070102020c10185a3064a00c41e6404b810602042d1801a808700a40598121265a44ec03e4029800e012c06a8029075600e4021404b800e00a40f38832808702ec06d8345072a035a014c0290073081c0024029800e00e4014809501b602ec1a2811301ce016c00180770086046c06a83630b2600fc8324043800e00a405d80d7012a039c02d804301b21ae4089801d01b60d1434b82df022e044402584a900da03e48b1811d0f7e44843d387af0f924f7419d83b5042e08c40fb8263067a006c0c284b1025e4af420e88590a0501b613d80d680971bd46968c8301a21f2c3df808f22c609f41ad404381b6044c2aa86b30cc100e601480d701b602ec1a28007011a036c1ca80d48053001c01c811301ce036c06680d7012a00fc014804300960b348b78263105e0352025c00706fe)) (q (ReplayFast.packedGroup 5 0x3a001c00d0006002c011939710ca43fc304800f2ef20014065400d8016008c001800f001a0afc309809c801b002c0118003001e003489e8410801b003c00182790016081401185070926003412c803b21c1003689e800e8017003c1c9800700060054000801b025a06d4006815b000e004400580510dba3d2c10f866903da06cc844400d801a00fa00ac007036a02fcb3a844d040600041cd80ff0b2500360028003808e00343048003001e0e4c9da95d323a62c3a006c003013a0034b0d800f0a82000c03d8013806a033a006c207001e1504001805f00f5000e00380110006005425b8013004a006ca09800d0046001c00c8013002a12dc00b80110006003c072801d06c6124c58e802a80330bec00a4013800e005433e8675002e004400186fb04da00840ab83e5110a4a641dc8012802b006c0038015006600a40cd8017001e565cbb4827f004600644d388770e8e470c2498026802b001c019802904da0f4400b800f2652008caa68363163a006cacb969b10f221dc3ef87472386010400a40338726003a015c01900ae009a014c017001e081c00d95972ed2008c00e8493004e470c43290ff2ba62fa418a8b02804f0bfc17e866d05ed0076007849319ed005e003801100061bec015801705da053442486cd0249005e0158033001e005c2a18541065e034cbc44017800e1bec015869f002e1adc13185b900524bba00bc6fb0056007401380230d3e003c3788b1d002e1a5430383d9007a084c02185b905ba01140878505092658042528150808b001c008800f003a009c011802b163a1a5430383d9007a084c001822912e9010e01183d90022000c33f86c30d825184191833f1b8a06dc0e081ab02be14ac4e1813101d6022c87981ff1eda130c7b0403d8a1615cc04a9203069900ae0158007003a009ca8584b70cfa008c00880030bf2115c10e852325a603941b180192eb6005a015c007003a009ca8580230d3e0044001961b0056010c1b183cb007a006434a83d900e602548574043800e12dc33e801100061bec07280430496101ca2d9299042a485400d4043aaba2e34a2d403d800e0d8c1e58019002f124c00b80de8057586c01f4029800e06649ce8cea804f5224003853108a2004400184b700b2009648295c728b50086003825104da12dcaf8945a803b001c1d54019801e150c2a0832f16aa2fac1c58691230d004e25b84b9261e062429880b70395003e00d8007001e00a400c8691270221ac3ef8807004203a428384a527665d8c1e8826d00f24b14011801d05f2584c00996790291004e00384e509c6004c09f401d803a01dc0594021800e00a400c938110e2) (q (ReplayFast.packedGroup 4 0x14208938110ca43fcb889292800b0014004400b8006000400f8009001e01940a140098012001e000801100061034005801b000e0eac1bf86b91796031c36e966b133207d2005c007075602fc19085930735002600080030d72053c0078333012a01540098095001e000402a80092e2221dc40683332cc600d41834009800e003c12c82b300c2575434a83ab01bd0006007800d071a00340058001001e005419980170012016c04440098016000400a800d0012003a00bc00f0016000400a833300ba003200ac007001a0044005802d0002000c0078299002a08440a382bc802b001c007862f0a7a478c43d87a3002a0224802802301ee4efc12e4015801e14f43d0400d800e000400582c1001e00340008036801b14f417182c9058a000c789881300aa0a64350807b0d520b9434c937b0206019a005c0010036000c25896872dc2565c04a84410682003c195800b05ee150c12a400b801e1764005887b10ee444c1ac85cf2e2d002e003800f2e22472415982a5068a01c41314001801e095c007800b00ca00040178b570c5a02e443b97768003001c005800f00ca2a5c001820305321a840068023089a0e4c00080ff0061003600783930ec1002e003801b0006003c25896872b2e008c9cb886521fe124c5498ae1018a0384286400580ca) (ReplayFast.packedGroup 0 0x72001c00d800b0006000400f8009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34514 : (runProg 6 (evenMask 217) (s34514,get4 s34514 0) p34514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h40 h46 h48 h64 h78 h86 h87 h91 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34514 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R (R Z7596 u30 30) u64 64),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z4944 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1792,Z5742,Z1792,Z1792⟩,⟨(R u53 Z2755 53),(R Z6760 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3930,(R Z7733 u30 30),(R u68 Z171 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5053 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1995,Z5994,Z1995,Z1995⟩,⟨(R u121 Z2939 121),(R Z6991 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4390,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1304,(R Z5453 u91 91),Z1304,Z1304⟩,⟨(R Z2240 u111 111),Z6314,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7197,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4560 u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u86 Z1544 86),Z5565,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2613,(R Z6552 u30 30),Z2613,Z2613⟩,⟨Z3425,Z7429,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,(R Z7639 u46 46),(R u65 Z25 65)⟩,⟨(R Z890 u22 22),(R Z4968 u15 15),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z5778 u106 106),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u53 Z2807 53),Z6821,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4258,(R (R (R Z7763 u30 30) u46 46) u111 111),(R u65 Z213 65)⟩,⟨(R u86 Z1119 86),Z5339,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u40 Z2053 40),(R Z6086 u46 46),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z2977 121),(R (R Z7031 u46 46) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4420,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1337,(R Z5479 u91 91),Z1337,Z1337⟩,⟨Z2328,Z6358,Z2328,Z2328⟩,⟨(R Z3235 u64 64),(R Z7245 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4600,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z5659,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2667,(R Z6598 u64 64),Z2667,Z2667⟩,⟨Z3539,(R (R Z7452 u30 30) u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3806,Z7660,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5000 u15 15),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1871,Z5812,Z1871,Z1871⟩,⟨Z2859,Z6861,Z2859,Z2859⟩⟩,⟨⟨Z281,Z4310,(R (R Z7793 u46 46) u64 64),Z281⟩,⟨(R u23 Z1147 23),(R Z5380 u106 106),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z2151,(R Z6160 u111 111),Z2151,Z2151⟩,⟨(R u124 Z3083 124),(R Z7081 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z541,Z4493,Z541,Z541⟩,⟨Z1367,Z5521,Z1367,Z1367⟩,⟨(R u48 Z2407 48),(R Z6434 u46 46),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3321,(R (R Z7289 u46 46) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z695 78),Z4674,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1680,Z5681,Z1680,Z1680⟩,⟨(R u124 Z2707 124),(R Z6652 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3594,(R Z7488 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,(R Z7695 u30 30),(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R (R Z5020 u15 15) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u40 Z1928 40),Z5862,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2920 57),Z6937,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4355 u91 91),(R (R Z7843 u46 46) u111 111),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z5420 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z6236,Z2210,Z2210⟩,⟨(R u124 Z3099 124),(R (R Z7136 u30 30) u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4521,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,Z5541,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6502,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R Z7373 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z742,Z4713,Z742,Z742⟩,⟨Z1739,(R Z5713 u106 106),Z1739,Z1739⟩,⟨(R u117 Z2738 117),(R (R Z6706 u64 64) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3642,(R (R Z7563 u46 46) u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3726,(R Z7604 u64 64),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R (R Z4952 u15 15) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,Z5749,Z1799,Z1799⟩,⟨(R u53 Z2761 53),(R Z6778 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z175,(R (R Z4061 u15 15) u91 91),(R (R Z7738 u30 30) u111 111),Z175⟩,⟨(R u86 Z1103 86),(R Z5321 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6014 u46 46),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2943 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4402,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1315,(R Z5460 u91 91),Z1315,Z1315⟩,⟨(R u48 Z2249 48),Z6324,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7212 u111 111),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4569 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1554 32),Z5576,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2635,(R (R Z6557 u30 30) u111 111),Z2635,Z2635⟩,⟨Z3443,(R Z7433 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R Z7643 u30 30),(R u65 Z29 65)⟩,⟨(R u86 Z901 86),(R Z4973 u15 15),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1833 4),(R Z5784 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2818 53),Z6830,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z225,Z4270,(R (R (R Z7767 u30 30) u64 64) u111 111),Z225⟩,⟨(R u86 Z1123 86),Z5355,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u57 Z2093 57),(R Z6100 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3010 57),(R (R Z7035 u64 64) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4472,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1343,(R Z5484 u91 91),Z1343,Z1343⟩,⟨(R Z2345 u111 111),Z6382,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3258 u111 111),(R Z7252 u30 30),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u78 Z683 78),Z4607,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5664 u106 106),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R Z2690 u60 60),(R Z6614 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3569,Z7459,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3827,Z7671,(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5004 u15 15),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u53 Z1888 53),Z5824,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2900,(R Z6879 u46 46),Z2900,Z2900⟩⟩,⟨⟨Z322,(R Z4322 u91 91),Z7801,Z322⟩,⟨(R u23 Z1154 23),Z5389,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2158 u46 46),Z6176,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3087 124),(R Z7108 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z546,Z4499,Z546,Z546⟩,⟨(R u32 Z1399 32),Z5526,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2415,(R Z6446 u64 64),Z2415,Z2415⟩,⟨Z3337,Z7298,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z699 78),Z4690,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1698 65),Z5686,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),(R Z6680 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3614,(R Z7502 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3875,(R Z7701 u46 46),(R u68 Z159 68)⟩,⟨(R u68 Z1008 68),(R Z5028 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,Z5871,Z1968,Z1968⟩,⟨(R u57 Z2927 57),(R Z6958 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R Z4366 u91 91),(R (R Z7847 u64 64) u111 111),(R u40 (R u4 Z353 4) 40)⟩,⟨(R u57 Z1250 57),(R Z5426 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2215,(R Z6278 u46 46),Z2215,Z2215⟩,⟨(R u124 Z3103 124),(R Z7144 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4536,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,(R Z5547 u106 106),Z1495,Z1495⟩,⟨Z2573,Z6526,Z2573,Z2573⟩,⟨Z3384,Z7399,Z3384,Z3384⟩⟩,⟨⟨(R Z753 u111 111),Z4718,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1761,Z5719,Z1761,Z1761⟩,⟨(R u117 Z2742 117),Z6724,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3649,Z7573,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R (R Z7627 u46 46) u111 111),(R u1 Z14 1)⟩,⟨Z859,(R (R Z4957 u15 15) u91 91),Z859,Z859⟩,⟨Z1808,(R Z5760 u106 106),Z1808,Z1808⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6782,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4079 u15 15),(R (R Z7747 u30 30) u64 64),(R u1 Z186 1)⟩,⟨(R u86 Z1108 86),Z5328,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2029 u111 111),(R Z6026 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2952 57),(R Z7008 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4408,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5465 u91 91) u106 106),Z1322,Z1322⟩,⟨(R u124 Z2278 124),(R Z6336 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3205,Z7227,Z3205,Z3205⟩⟩,⟨⟨Z637,(R Z4575 u106 106),Z637,Z637⟩,⟨(R u32 Z1560 32),Z5582,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2649,(R Z6562 u30 30),Z2649,Z2649⟩,⟨Z3483,(R Z7441 u111 111),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R (R Z7648 u30 30) u46 46),(R u65 Z33 65)⟩,⟨Z917,(R Z4978 u15 15),Z917,Z917⟩,⟨(R u4 Z1838 4),Z5794,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R (R Z6844 u30 30) u46 46),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4291,(R Z7775 u64 64),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1127 86),Z5361,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 Z2121 121),Z6118,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3014 57),Z7044,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z503,(R Z4476 u106 106),Z503,Z503⟩,⟨Z1349,(R Z5495 u91 91),Z1349,Z1349⟩,⟨(R u78 Z2383 78),Z6406,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3263 u111 111),(R Z7261 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z687 78),Z4628,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1623 32),(R Z5670 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2694 124),(R Z6626 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3577,(R Z7467 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3833,Z7680,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R Z5010 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z5830,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2908 u104 104),(R Z6900 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z332 u87 87),(R Z4340 u91 91),(R (R Z7814 u46 46) u64 64),(R Z332 u87 87)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5396,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,⟨(R u124 Z3091 124),(R Z7117 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4508,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1435 124),Z5531,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z6455 u30 30),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3352,(R Z7333 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z703 78),Z4696,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1712,Z5697,Z1712,Z1712⟩,⟨(R u53 Z2726 53),(R (R Z6690 u46 46) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3620,(R Z7518 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,(R Z7714 u46 46),(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),(R Z5034 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1974 u104 104),Z5958,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2931 121),(R Z6968 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4375,(R (R Z7852 u64 64) u111 111),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R Z5443 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6294,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7168 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4548,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,Z5554,Z1499,Z1499⟩,⟨Z2584,(R Z6534 u30 30),Z2584,Z2584⟩,⟨Z3412,(R Z7410 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z757 u111 111),Z4730,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1765,Z5724,Z1765,Z1765⟩,⟨(R u117 Z2747 117),Z6734,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3675,(R Z7577 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z7634,(R u65 Z21 65)⟩,⟨(R Z885 u22 22),(R (R Z4962 u15 15) u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1816,(R Z5766 u106 106),Z1816,Z1816⟩,⟨(R u117 Z2787 117),(R Z6803 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4108 u15 15),(R (R Z7753 u30 30) u64 64),(R u65 Z206 65)⟩,⟨(R u86 Z1115 86),Z5334,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z6061 u30 30),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u57 Z2956 57),(R Z7018 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z440,Z4416,Z440,Z440⟩,⟨Z1329,(R (R Z5472 u91 91) u106 106),Z1329,Z1329⟩,⟨(R Z2318 u46 46),Z6344,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3211,(R Z7235 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z641,(R Z4586 u106 106),Z641,Z641⟩,⟨(R u23 Z1568 23),Z5654,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2661,(R (R Z6568 u30 30) u64 64),Z2661,Z2661⟩,⟨Z3495,(R Z7448 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,Z7655,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u23 Z930 23),(R Z4994 u15 15),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R u68 Z1859 68),Z5806,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2843 117),(R Z6852 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4298,(R Z7787 u46 46),(R u86 Z264 86)⟩,⟨(R u23 Z1135 23),Z5372,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u121 Z2128 121),Z6150,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7077,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z523,Z4481,Z523,Z523⟩,⟨Z1361,(R Z5502 u91 91),Z1361,Z1361⟩,⟨(R u48 Z2402 48),Z6416,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u124 Z3301 124),(R Z7274 u46 46),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4644,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5675,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u124 Z2700 124),(R Z6640 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3586,(R (R Z7483 u46 46) u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3840,(R (R Z7686 u64 64) u111 111),(R u4 Z145 4)⟩,⟨(R u4 Z986 4),(R (R Z5015 u15 15) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z5853,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2914 57),(R Z6916 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4349 u91 91),(R (R Z7829 u46 46) u64 64),(R u4 Z339 4)⟩,⟨(R u86 Z1224 86),Z5413,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2196,(R Z6222 u111 111),Z2196,Z2196⟩,⟨(R u124 Z3095 124),(R Z7127 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4512,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1469 u30 30),Z5536,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,(R (R Z7361 u30 30) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z734,Z4705,Z734,Z734⟩,⟨Z1729,Z5703,Z1729,Z1729⟩,⟨(R u53 Z2732 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3635,(R Z7535 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3883,(R Z7728 u46 46),(R u68 Z167 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z5046 u15 15),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R u40 Z1981 40),Z5978,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u121 Z2935 121),(R Z6978 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z387,(R Z4382 u106 106),Z387,Z387⟩,⟨Z1288,(R Z5448 u91 91),Z1288,Z1288⟩,⟨(R Z2236 u111 111),Z6308,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7176,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z619,(R Z4556 u106 106),Z619,Z619⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5560,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2607,(R Z6541 u30 30),Z2607,Z2607⟩,⟨Z3418,(R Z7422 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z785 78),(R Z4938 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1787,Z5730,Z1787,Z1787⟩,⟨(R u117 Z2751 117),(R Z6745 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3691,Z7586,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,Z7597,(R u1 Z7 1)⟩,⟨Z833,(R Z4948 u15 15),Z833,Z833⟩,⟨Z1793,Z5743,Z1793,Z1793⟩,⟨(R u53 Z2756 53),(R Z6761 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3942,(R Z7734 u30 30),(R u68 Z172 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5056 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2016,Z5998,Z2016,Z2016⟩,⟨(R u121 Z2940 121),(R Z6992 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4392,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1310 u30 30),(R Z5455 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2241 u111 111),Z6318,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7198 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4565 u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u78 Z1545 78),Z5572,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2618,(R (R Z6553 u30 30) u46 46),Z2618,Z2618⟩,⟨Z3427,(R Z7430 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R Z7640 u111 111),(R u65 Z26 65)⟩,⟨(R u86 Z895 86),(R (R Z4969 u15 15) u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1827 4),(R Z5779 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),(R Z6825 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4265,(R (R Z7764 u30 30) u46 46),(R u65 Z214 65)⟩,⟨(R u86 Z1120 86),Z5352,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2083,(R Z6088 u46 46),Z2083,Z2083⟩,⟨(R u121 Z2979 121),(R Z7032 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z464,Z4469,Z464,Z464⟩,⟨Z1338,(R Z5480 u91 91),Z1338,Z1338⟩,⟨Z2339,(R Z6361 u30 30),Z2339,Z2339⟩,⟨Z3237,Z7246,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z680 78),Z4601,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5661,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2673,(R Z6600 u64 64),Z2673,Z2673⟩,⟨Z3540,Z7456,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3809,Z7665,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z966 u87 87),(R Z5001 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1874 53),Z5813,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u40 Z2878 40),(R Z6874 u46 46),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R Z303 u15 15),Z4312,(R (R Z7795 u64 64) u111 111),(R Z303 u15 15)⟩,⟨(R u23 Z1150 23),(R Z5381 u106 106),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2152,Z6162,Z2152,Z2152⟩,⟨(R u124 Z3084 124),Z7087,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z543 u91 91),Z4494,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1394,(R Z5522 u106 106),Z1394,Z1394⟩,⟨(R u48 Z2409 48),(R Z6438 u111 111),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3323,(R Z7290 u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z696 78),Z4679,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1689 65),Z5682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2709 124),(R Z6674 u46 46),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3595,Z7492,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,(R (R Z7696 u30 30) u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),(R Z5021 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 Z1937 40),Z5864,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2921 57),Z6939,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4356 u91 91),(R Z7844 u46 46),(R u40 (R u4 Z347 4) 40)⟩,⟨(R u57 Z1244 57),(R Z5422 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2211,(R Z6253 u30 30),Z2211,Z2211⟩,⟨(R u124 Z3100 124),Z7140,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4524,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,(R Z5543 u106 106),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6518 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,(R (R Z7392 u46 46) u111 111),Z3378,Z3378⟩⟩,⟨⟨Z743,Z4714,Z743,Z743⟩,⟨Z1744,(R Z5715 u106 106),Z1744,Z1744⟩,⟨(R u117 Z2739 117),(R (R Z6708 u64 64) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3644,(R (R Z7565 u64 64) u111 111),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R Z7615 u111 111),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R Z4954 u15 15) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,Z5752,Z1802,Z1802⟩,⟨(R u117 Z2780 117),Z6779,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4062 u15 15) u91 91),(R Z7739 u30 30),(R u1 Z176 1)⟩,⟨(R u86 Z1104 86),(R Z5323 u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2026 u104 104),(R Z6016 u46 46),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2944 121),Z7002,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4404,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,(R Z5462 u91 91),Z1316,Z1316⟩,⟨(R u48 Z2255 48),Z6330,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3196,(R Z7217 u30 30),Z3196,Z3196⟩⟩,⟨⟨(R u78 Z633 78),(R Z4570 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5577,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2639,(R (R Z6558 u30 30) u111 111),Z2639,Z2639⟩,⟨Z3445,(R Z7434 u30 30),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,(R Z7644 u30 30),(R u65 Z30 65)⟩,⟨(R u86 Z903 86),(R Z4974 u15 15),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1834 4),(R Z5785 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6836 u111 111),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨Z228,(R Z4274 u106 106),(R (R Z7768 u30 30) u64 64),Z228⟩,⟨(R u86 Z1124 86),Z5357,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u57 Z2095 57),Z6110,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),(R Z7036 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4473 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1344,(R Z5486 u91 91),Z1344,Z1344⟩,⟨Z2346,(R Z6386 u46 46),Z2346,Z2346⟩,⟨Z3259,(R (R Z7253 u30 30) u46 46),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z684 78),Z4608,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1611 32),(R Z5666 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2691 u60 60),(R Z6618 u111 111),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3570,(R Z7460 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3828,(R Z7672 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,(R Z5006 u15 15),Z970,Z970⟩,⟨(R u53 Z1891 53),Z5826,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2903,(R (R Z6880 u46 46) u64 64),Z2903,Z2903⟩⟩,⟨⟨(R Z328 u87 87),(R Z4324 u91 91),(R Z7809 u111 111),(R Z328 u87 87)⟩,⟨(R u23 Z1155 23),Z5391,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2159 u46 46),Z6178,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3088 124),Z7109,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4500,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1400 32),Z5527,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2418,(R Z6448 u64 64),Z2418,Z2418⟩,⟨Z3339,(R Z7304 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z700 78),Z4691,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1700 65),Z5693,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),Z6682,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3615,(R Z7508 u46 46),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R Z7702 u111 111),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z5030 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1971 u104 104),(R Z5914 u30 30),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2928 57),(R Z6961 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4368 u91 91),(R (R Z7849 u46 46) u111 111),(R u68 Z361 68)⟩,⟨(R u57 Z1251 57),(R Z5427 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2217,(R Z6280 u46 46),Z2217,Z2217⟩,⟨(R u124 Z3104 124),(R Z7155 u111 111),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4538,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1496,(R Z5549 u106 106),Z1496,Z1496⟩,⟨Z2576,(R Z6530 u64 64),Z2576,Z2576⟩,⟨Z3385,Z7403,Z3385,Z3385⟩⟩,⟨⟨(R Z754 u111 111),Z4719,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1762 u106 106),Z5720,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2743 117),(R Z6728 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3651,(R Z7574 u46 46),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R (R Z7629 u46 46) u64 64),(R u1 Z15 1)⟩,⟨Z864,(R (R Z4958 u15 15) u91 91),Z864,Z864⟩,⟨Z1813,(R Z5762 u106 106),Z1813,Z1813⟩,⟨(R u117 Z2784 117),Z6784,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4080 u15 15),(R Z7749 u30 30),(R u1 Z192 1)⟩,⟨(R u86 Z1110 86),Z5329,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z6028 u64 64),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u57 Z2953 57),Z7009,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4413,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,(R (R Z5467 u91 91) u106 106),Z1325,Z1325⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6338 u111 111),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3206,(R Z7228 u30 30),Z3206,Z3206⟩⟩,⟨⟨Z638,(R Z4576 u106 106),Z638,Z638⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5583,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2658,(R (R Z6565 u30 30) u64 64),Z2658,Z2658⟩,⟨Z3489,Z7442,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,(R (R Z7649 u30 30) u111 111),(R u65 Z34 65)⟩,⟨(R u23 Z924 23),(R Z4991 u15 15),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u68 Z1848 68),Z5795,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2833 117),(R (R Z6845 u30 30) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4292,(R Z7778 u46 46),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1128 86),Z5362,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 Z2123 121),(R Z6129 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3015 57),Z7048,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4477,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1351,(R Z5497 u91 91),Z1351,Z1351⟩,⟨(R u78 Z2384 78),(R Z6409 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3291 124),(R Z7264 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4629,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5671 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u124 Z2697 124),(R Z6628 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3579,Z7472,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3835,(R Z7681 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R Z5011 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5833,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2909 u104 104),Z6902,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4345 u91 91),(R (R Z7816 u64 64) u111 111),(R Z333 u87 87)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5407,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2190,Z6206,Z2190,Z2190⟩,⟨(R u124 Z3092 124),(R Z7118 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4509,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1436 124),(R Z5532 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6456 u30 30),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3353,(R Z7339 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z704 78),Z4701,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1718,Z5698,Z1718,Z1718⟩,⟨(R u53 Z2728 53),(R (R Z6692 u46 46) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3627,Z7520,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,(R Z7715 u111 111),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R Z5035 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,Z5962,Z1975,Z1975⟩,⟨(R u121 Z2932 121),(R Z6970 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4376,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z5444 u91 91) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,Z6298,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7169 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z595,Z4549,Z595,Z595⟩,⟨(R u86 Z1531 86),Z5555,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2585,(R Z6536 u30 30),Z2585,Z2585⟩,⟨Z3413,Z7412,Z3413,Z3413⟩⟩,⟨⟨Z758,Z4731,Z758,Z758⟩,⟨Z1771,Z5726,Z1771,Z1771⟩,⟨(R u117 Z2748 117),Z6736,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3677,(R Z7578 u30 30),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7635,(R u65 Z22 65)⟩,⟨(R Z887 u22 22),(R (R Z4964 u15 15) u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1817,(R Z5767 u106 106),Z1817,Z1817⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6806,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4114 u15 15),(R (R Z7759 u30 30) u46 46),(R u65 Z207 65)⟩,⟨(R u86 Z1116 86),Z5335,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6062 u30 30),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7021 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z450,Z4417,Z450,Z450⟩,⟨Z1330,(R Z5475 u91 91),Z1330,Z1330⟩,⟨(R Z2319 u46 46),(R Z6346 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3232 u64 64),(R Z7237 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z644,(R Z4587 u106 106),Z644,Z644⟩,⟨(R u23 Z1571 23),Z5655,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2663,Z6570,Z2663,Z2663⟩,⟨Z3501,(R (R Z7449 u30 30) u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3800,(R Z7656 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u23 Z935 23),(R Z4996 u15 15),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u68 Z1860 68),Z5807,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2844 117),(R Z6853 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4300,(R Z7788 u111 111),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u23 Z1136 23),(R Z5374 u106 106),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨(R Z2131 u106 106),(R Z6154 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3036 121),(R Z7078 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z526,Z4484,Z526,Z526⟩,⟨Z1363,(R Z5504 u91 91),Z1363,Z1363⟩,⟨(R u48 Z2403 48),Z6418,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7275 u111 111),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u78 Z692 78),Z4646,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5676,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u124 Z2701 124),(R Z6642 u111 111),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3589,(R Z7484 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3841,(R Z7688 u30 30),(R u4 Z149 4)⟩,⟨(R u4 Z987 4),(R (R Z5016 u15 15) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z5856,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2916 57),(R Z6931 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4350 u91 91),(R Z7830 u111 111),(R u4 Z340 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5414,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2198,(R Z6224 u111 111),Z2198,Z2198⟩,⟨(R u124 Z3096 124),(R Z7128 u30 30),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4514 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1470 u30 30),Z5537,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6493 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,(R Z7366 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z736,Z4706,Z736,Z736⟩,⟨Z1734,Z5704,Z1734,Z1734⟩,⟨(R u53 Z2735 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3637,(R Z7536 u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R (R Z7729 u46 46) u64 64),(R u68 Z168 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z5047 u15 15),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u40 Z1982 40),(R Z5989 u30 30),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u121 Z2936 121),(R Z6981 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4384 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1291,(R Z5449 u91 91),Z1291,Z1291⟩,⟨(R Z2237 u111 111),(R Z6309 u30 30),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7189,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4557 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u86 Z1535 86),Z5561,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2608,(R Z6542 u30 30),Z2608,Z2608⟩,⟨Z3420,Z7423,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z786 78),(R Z4940 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1788,Z5731,Z1788,Z1788⟩,⟨(R u117 Z2752 117),Z6749,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3692,(R Z7588 u30 30),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R Z7601 u46 46),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R Z4950 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,Z5745,Z1796,Z1796⟩,⟨(R u53 Z2758 53),Z6767,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3954,(R Z7736 u30 30),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R Z5313 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2022,Z6002,Z2022,Z2022⟩,⟨(R u121 Z2941 121),(R (R Z6997 u30 30) u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4398,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1311 u30 30),(R Z5456 u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2242,Z6320,Z2242,Z2242⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7200,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4566 u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5573,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2623,(R (R Z6554 u30 30) u46 46),Z2623,Z2623⟩,⟨Z3430,(R Z7431 u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,Z7641,(R u65 Z27 65)⟩,⟨(R u86 Z897 86),(R Z4970 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1828 4),(R Z5781 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z6826 u111 111),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4267,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u65 Z218 65)⟩,⟨(R u86 Z1121 86),(R Z5353 u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u57 Z2086 57),(R Z6092 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2981 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4470,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1339,(R Z5482 u91 91),Z1339,Z1339⟩,⟨(R Z2342 u111 111),(R Z6362 u30 30),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3244,(R Z7248 u30 30),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z681 78),Z4604,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5662,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2678,Z6602,Z2678,Z2678⟩,⟨Z3563,(R Z7457 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R Z7666 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z5002 u15 15) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1879 53),Z5816,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2881 u64 64),(R Z6875 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z309,(R Z4314 u91 91),(R Z7799 u46 46),Z309⟩,⟨(R u23 Z1151 23),Z5382,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2156,(R Z6166 u64 64),Z2156,Z2156⟩,⟨(R u124 Z3085 124),(R Z7091 u46 46),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4497,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1395 32),Z5523,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2412,(R Z6440 u111 111),Z2412,Z2412⟩,⟨Z3327,(R (R Z7291 u64 64) u111 111),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z697 78),Z4680,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1692 65),Z5683,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2710 124),(R Z6676 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3596,Z7499,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,Z7697,(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R Z5025 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1949 u46 46),Z5865,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2922 57),(R Z6942 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4362 u91 91),(R (R Z7845 u46 46) u64 64),(R u4 Z351 4)⟩,⟨(R u57 Z1245 57),(R Z5423 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2212,(R Z6254 u30 30),Z2212,Z2212⟩,⟨(R u124 Z3101 124),(R Z7141 u46 46),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4532,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1478,(R Z5545 u106 106),Z1478,Z1478⟩,⟨Z2560,(R Z6520 u46 46),Z2560,Z2560⟩,⟨Z3380,(R (R Z7394 u46 46) u64 64),Z3380,Z3380⟩⟩,⟨⟨Z745,Z4715,Z745,Z745⟩,⟨Z1750,(R Z5716 u106 106),Z1750,Z1750⟩,⟨(R u117 Z2740 117),(R Z6710 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3645,Z7567,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7624 u111 111),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4955 u15 15) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,(R Z5757 u106 106),Z1803,Z1803⟩,⟨(R u117 Z2781 117),Z6780,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4063 u15 15) u91 91),(R (R Z7740 u30 30) u64 64),(R u1 Z180 1)⟩,⟨(R u86 Z1105 86),(R Z5325 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6018 u111 111),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2945 121),(R Z7005 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4406,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R Z5463 u91 91),Z1317,Z1317⟩,⟨(R Z2266 u60 60),Z6332,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3199,Z7220,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z634 78),(R Z4573 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1557 32),Z5579,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2645,(R (R Z6560 u30 30) u111 111),Z2645,Z2645⟩,⟨Z3446,Z7439,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R Z7645 u30 30),(R u65 Z31 65)⟩,⟨(R u86 Z908 86),(R Z4975 u15 15),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5788 u106 106),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u53 Z2820 53),(R Z6838 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4282,(R Z7772 u46 46),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1125 86),Z5358,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u57 Z2100 57),Z6112,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3012 57),Z7038,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4474 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1346,(R Z5487 u91 91),Z1346,Z1346⟩,⟨(R Z2347 u111 111),Z6394,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3260 u111 111),(R (R Z7254 u30 30) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z685 78),Z4616,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1612 32),(R Z5667 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2692 u60 60),(R Z6620 u111 111),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3574,(R Z7464 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3829,(R Z7678 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),(R Z5007 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z5827,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2906 u104 104),(R (R Z6882 u64 64) u111 111),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z329,(R Z4328 u91 91),Z7810,Z329⟩,⟨Z1182,Z5393,Z1182,Z1182⟩,⟨(R Z2161 u46 46),Z6190,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3089 124),(R Z7114 u46 46),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4505,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1406 32),Z5528,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u48 (R u40 Z2459 40) 48),(R Z6453 u30 30),(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3341,(R Z7306 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z701 78),Z4692,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1703 65),Z5694,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2724 53),(R Z6686 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3617,Z7510,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,Z7703,(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R Z5031 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1972 u104 104),Z5923,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2929 57),Z6964,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4373,(R (R (R Z7850 u46 46) u64 64) u111 111),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z5429 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R Z6284 u111 111),Z2219,Z2219⟩,⟨Z3105,(R Z7164 u111 111),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z589 68),Z4540,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1497,(R Z5550 u106 106),Z1497,Z1497⟩,⟨Z2581,(R Z6532 u64 64),Z2581,Z2581⟩,⟨Z3386,(R Z7407 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R Z755 u111 111),Z4720,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1763 u106 106),Z5721,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2744 117),(R Z6730 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3671,(R Z7575 u111 111),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R (R Z7631 u64 64) u111 111),(R u1 Z18 1)⟩,⟨Z873,(R (R Z4960 u15 15) u91 91),Z873,Z873⟩,⟨Z1814,(R Z5763 u106 106),Z1814,Z1814⟩,⟨(R u117 Z2785 117),(R Z6789 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4088 u15 15),(R (R Z7750 u30 30) u46 46),(R u1 Z193 1)⟩,⟨(R u86 Z1113 86),(R Z5330 u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u40 Z2033 40),Z6042,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u57 Z2954 57),(R Z7013 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4414,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,(R (R Z5469 u91 91) u106 106),Z1326,Z1326⟩,⟨Z2295,(R Z6340 u111 111),Z2295,Z2295⟩,⟨Z3208,Z7229,Z3208,Z3208⟩⟩,⟨⟨Z639,(R Z4584 u106 106),Z639,Z639⟩,⟨(R u23 Z1564 23),Z5586,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2659,(R (R Z6566 u30 30) u64 64),Z2659,Z2659⟩,⟨Z3491,(R Z7443 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3793,(R Z7650 u30 30),Z35⟩,⟨Z926,(R (R Z4992 u15 15) u106 106),Z926,Z926⟩,⟨(R u68 Z1853 68),Z5803,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2834 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4293,(R Z7779 u111 111),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u23 Z1130 23),Z5369,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R u121 Z2125 121),(R Z6130 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7070,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z515 u15 15),Z4479,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1355,(R Z5498 u91 91),Z1355,Z1355⟩,⟨(R u78 Z2394 78),(R Z6410 u30 30),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3292,(R Z7268 u46 46),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z689 78),Z4632,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5672,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2698,Z6634,Z2698,Z2698⟩,⟨Z3581,(R Z7479 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,(R (R Z7682 u46 46) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5012 u15 15) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z5834,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2910 u104 104),Z6904,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z334,(R Z4346 u91 91),(R Z7824 u111 111),Z334⟩,⟨(R u32 Z1200 32),Z5410,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2194,Z6214,Z2194,Z2194⟩,⟨(R u124 Z3093 124),Z7119,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4510,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5533,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6462,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,(R Z7342 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z732,Z4702,Z732,Z732⟩,⟨Z1720,Z5700,Z1720,Z1720⟩,⟨(R u53 Z2729 53),(R Z6694 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3632,(R Z7522 u30 30),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R Z7723 u46 46),(R u68 Z165 68)⟩,⟨Z1018,(R Z5043 u15 15),Z1018,Z1018⟩,⟨(R Z1976 u104 104),Z5970,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2933 121),Z6971,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4378,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z5445 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z6302,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7170 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z599,Z4550,Z599,Z599⟩,⟨(R u78 Z1532 78),Z5557,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2600,(R Z6537 u30 30),Z2600,Z2600⟩,⟨Z3415,Z7416,Z3415,Z3415⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4732,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1773,Z5727,Z1773,Z1773⟩,⟨(R u117 Z2749 117),Z6740,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3689,Z7579,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7636,(R u65 Z23 65)⟩,⟨Z888,(R (R Z4965 u15 15) u91 91),Z888,Z888⟩,⟨Z1818,(R Z5775 u106 106),Z1818,Z1818⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6818,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4254 u91 91),(R (R Z7760 u30 30) u111 111),(R u65 Z208 65)⟩,⟨(R u86 Z1117 86),Z5336,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6064 u30 30),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7028 u111 111),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z456,Z4418,Z456,Z456⟩,⟨Z1335,(R Z5476 u91 91),Z1335,Z1335⟩,⟨(R Z2320 u46 46),(R Z6348 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3233 u64 64),(R Z7238 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z645,(R Z4588 u106 106),Z645,Z645⟩,⟨Z1595,Z5657,Z1595,Z1595⟩,⟨Z2665,(R Z6588 u46 46),Z2665,Z2665⟩,⟨Z3536,(R (R Z7450 u30 30) u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R Z7657 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,(R Z4997 u15 15),Z941,Z941⟩,⟨(R u68 Z1864 68),Z5809,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2846 117),(R Z6855 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4306,(R Z7790 u64 64),(R u78 Z269 78)⟩,⟨(R u23 Z1137 23),(R Z5376 u106 106),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2140,(R Z6156 u46 46),Z2140,Z2140⟩,⟨(R u121 Z3037 121),(R Z7079 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z532,Z4489,Z532,Z532⟩,⟨Z1364,(R Z5505 u91 91),Z1364,Z1364⟩,⟨(R u48 Z2404 48),Z6422,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3317,Z7285,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z693 78),Z4648,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1659,Z5678,Z1659,Z1659⟩,⟨(R u124 Z2703 124),(R Z6644 u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3591,(R (R Z7485 u46 46) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,(R Z7692 u30 30),(R u4 Z152 4)⟩,⟨(R u4 Z989 4),(R (R Z5017 u15 15) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z5858,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2917 57),Z6934,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R Z4352 u91 91),(R (R Z7831 u64 64) u111 111),(R u40 (R u4 Z341 4) 40)⟩,⟨Z1235,Z5417,Z1235,Z1235⟩,⟨Z2207,(R Z6232 u64 64),Z2207,Z2207⟩,⟨(R u124 Z3097 124),(R Z7132 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4516 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1471 u30 30),Z5538,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6494 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R Z7367 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z737,Z4707,Z737,Z737⟩,⟨Z1735,Z5707,Z1735,Z1735⟩,⟨(R u53 Z2736 53),(R Z6702 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3639,(R Z7558 u111 111),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3885,(R Z7730 u111 111),(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),(R Z5049 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u40 Z1984 40),(R Z5990 u30 30),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u121 Z2937 121),(R Z6988 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4386,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,(R Z5450 u91 91),Z1296,Z1296⟩,⟨(R Z2238 u111 111),(R Z6310 u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7190,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4558 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1536 78),Z5562,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2610,(R Z6549 u30 30),Z2610,Z2610⟩,⟨Z3422,(R Z7424 u30 30),Z3422,Z3422⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4941 u15 15),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1789,Z5739,Z1789,Z1789⟩,⟨Z2753,Z6752,Z2753,Z2753⟩,⟨Z3707,(R (R Z7593 u30 30) u46 46),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R Z7602 u111 111),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R Z4951 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z5748,Z1797,Z1797⟩,⟨(R u53 Z2759 53),(R Z6776 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4058 u15 15),(R (R Z7737 u30 30) u46 46),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R Z5315 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6010,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2942 121),(R (R Z6998 u30 30) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4400,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1313 u30 30),(R Z5458 u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u48 Z2243 48),Z6322,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7201 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4567 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1553,Z5575,Z1553,Z1553⟩,⟨Z2634,(R (R Z6556 u30 30) u46 46),Z2634,Z2634⟩,⟨Z3441,Z7432,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R Z7642 u64 64),(R u65 Z28 65)⟩,⟨Z899,(R Z4971 u15 15),Z899,Z899⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z5782 u106 106),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u53 Z2817 53),(R Z6828 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4268,(R (R Z7766 u30 30) u111 111),(R u65 Z219 65)⟩,⟨(R u86 Z1122 86),Z5354,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u57 Z2089 57),(R Z6098 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2999,(R Z7034 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z467 78),Z4471,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1340,(R Z5483 u91 91),Z1340,Z1340⟩,⟨(R Z2344 u111 111),Z6370,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3246,(R Z7250 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z682 78),Z4606,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z5663 u106 106),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2679,Z6610,Z2679,Z2679⟩,⟨Z3566,(R Z7458 u111 111),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R Z7669 u46 46),Z88⟩,⟨(R (R Z968 u87 87) u91 91),(R Z5003 u15 15),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u53 Z1885 53),Z5823,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2894,(R (R Z6878 u46 46) u111 111),Z2894,Z2894⟩⟩,⟨⟨Z316,(R Z4316 u91 91),(R Z7800 u111 111),Z316⟩,⟨(R u23 Z1153 23),Z5388,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2157 u46 46),Z6174,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3086 124),Z7107,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z545 u91 91),Z4498,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1396,Z5524,Z1396,Z1396⟩,⟨Z2413,Z6442,Z2413,Z2413⟩,⟨Z3331,Z7295,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z698 78),Z4686,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1694 65),Z5685,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2715,(R Z6678 u111 111),Z2715,Z2715⟩,⟨Z3613,Z7501,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3874,Z7700,(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),(R Z5027 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1955,Z5868,Z1955,Z1955⟩,⟨(R u57 Z2926 57),(R Z6945 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R Z4364 u91 91),(R Z7846 u111 111),(R u40 (R u4 Z352 4) 40)⟩,⟨(R u57 Z1248 57),(R Z5425 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z6262,Z2213,Z2213⟩,⟨(R u124 Z3102 124),(R Z7142 u111 111),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4533,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,(R Z5546 u106 106),Z1485,Z1485⟩,⟨Z2572,(R Z6524 u111 111),Z2572,Z2572⟩,⟨Z3382,(R (R Z7396 u64 64) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z748,Z4716,Z748,Z748⟩,⟨(R Z1760 u106 106),Z5717,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2741 117),Z6716,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3647,(R Z7568 u30 30),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,Z7625,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4956 u15 15) u91 91) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R Z5759 u106 106),Z1805,Z1805⟩,⟨(R u117 Z2782 117),Z6781,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4077 u15 15),(R (R Z7744 u30 30) u46 46),(R u1 Z181 1)⟩,⟨(R u86 Z1107 86),(R Z5326 u91 91),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6020 u111 111),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2951 57),(R Z7006 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4407,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,(R (R Z5464 u91 91) u106 106),Z1319,Z1319⟩,⟨(R u124 Z2276 124),(R Z6334 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3200,(R Z7224 u111 111),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z635 78),(R Z4574 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z5580,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨Z2647,(R Z6561 u30 30),Z2647,Z2647⟩,⟨Z3477,(R Z7440 u46 46),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R Z7647 u30 30),(R u65 Z32 65)⟩,⟨Z914,(R Z4977 u15 15),Z914,Z914⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5792,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z6839 u30 30),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4290,(R Z7773 u111 111),(R Z250 u14 14)⟩,⟨(R u86 Z1126 86),Z5359,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u57 Z2102 57),Z6114,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3013 57),Z7042,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z493,(R Z4475 u106 106),Z493,Z493⟩,⟨Z1347,(R Z5494 u91 91),Z1347,Z1347⟩,⟨Z2382,(R Z6398 u64 64),Z2382,Z2382⟩,⟨(R Z3261 u111 111),(R (R Z7256 u30 30) u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z686 78),Z4620,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1614 32),(R Z5668 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2693,Z6622,Z2693,Z2693⟩,⟨Z3575,Z7466,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R Z7679 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),(R Z5008 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z5828,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2907,(R Z6898 u111 111),Z2907,Z2907⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4332 u91 91) u106 106),(R (R Z7812 u46 46) u111 111),(R Z330 u87 87)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z5395,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R Z2162 u46 46),(R Z6193 u30 30),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3090 124),(R Z7115 u111 111),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4506,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1418 u60 60),Z5530,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u48 (R u40 Z2463 40) 48),(R Z6454 u30 30),(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3351,Z7332,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z702 78),Z4693,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1706,Z5696,Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z6688 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3619,(R Z7511 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R Z7704 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),(R Z5032 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1973 u104 104),Z5935,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2930 121),(R Z6967 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4374,(R (R Z7851 u46 46) u64 64),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R Z5430 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,(R Z6290 u64 64),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7165,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4546,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1498,Z5551,Z1498,Z1498⟩,⟨Z2582,(R Z6533 u30 30),Z2582,Z2582⟩,⟨Z3390,(R Z7408 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R Z756 u111 111),Z4729,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1764 u106 106),Z5723,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2745 117),Z6733,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3674,Z7576,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7633 u30 30),(R u65 Z20 65)⟩,⟨Z879,(R (R Z4961 u15 15) u91 91),Z879,Z879⟩,⟨Z1815,(R Z5764 u106 106),Z1815,Z1815⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6792 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4106 u15 15),(R (R Z7751 u30 30) u111 111),(R u65 Z202 65)⟩,⟨(R u86 Z1114 86),Z5332,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6044,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u57 Z2955 57),(R Z7015 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,Z4415,Z436,Z436⟩,⟨Z1328,(R (R Z5471 u91 91) u106 106),Z1328,Z1328⟩,⟨(R Z2316 u46 46),Z6342,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3209,(R Z7234 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z640,(R Z4585 u106 106),Z640,Z640⟩,⟨Z1566,(R Z5653 u106 106),Z1566,Z1566⟩,⟨Z2660,(R (R Z6567 u30 30) u64 64),Z2660,Z2660⟩,⟨Z3493,(R Z7444 u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3794,(R (R Z7651 u30 30) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u23 Z928 23),(R Z4993 u15 15),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u68 Z1854 68),Z5805,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2835 117),Z6851,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4294,(R Z7781 u64 64),(R u78 Z263 78)⟩,⟨(R u23 Z1134 23),Z5371,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u121 Z2126 121),Z6138,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7071,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z517,Z4480,Z517,Z517⟩,⟨Z1358,(R Z5499 u91 91),Z1358,Z1358⟩,⟨(R (R Z2395 u106 106) u112 112),Z6414,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u124 Z3295 124),(R Z7269 u111 111),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4636,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5674,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2699,(R Z6638 u46 46),Z2699,Z2699⟩,⟨Z3585,(R Z7482 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3839,(R (R Z7684 u46 46) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5013 u15 15) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z5837,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2911 u104 104),(R Z6914 u111 111),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4347 u91 91),(R (R Z7827 u46 46) u111 111),(R u4 Z335 4)⟩,⟨(R u86 Z1221 86),Z5411,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2195,(R Z6218 u46 46),Z2195,Z2195⟩,⟨(R u124 Z3094 124),(R Z7124 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4511,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z5534,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6478 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,(R Z7353 u30 30),Z3357,Z3357⟩⟩,⟨⟨Z733,Z4704,Z733,Z733⟩,⟨Z1726,Z5701,Z1726,Z1726⟩,⟨(R u53 Z2731 53),(R Z6696 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3633,(R (R Z7530 u30 30) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,(R (R Z7727 u46 46) u111 111),(R u68 Z166 68)⟩,⟨Z1023,(R Z5045 u15 15),Z1023,Z1023⟩,⟨Z1977,Z5972,Z1977,Z1977⟩,⟨(R u121 Z2934 121),(R Z6972 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z384 u104 104),Z4380,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1282 u91 91),(R Z5446 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2235,Z6306,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7171 u64 64) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z618,Z4552,Z618,Z618⟩,⟨Z1533,Z5558,Z1533,Z1533⟩,⟨Z2602,(R Z6538 u30 30),Z2602,Z2602⟩,⟨Z3417,(R Z7420 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z4937 u15 15) u91 91),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1782,Z5728,Z1782,Z1782⟩,⟨(R u117 Z2750 117),(R Z6744 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3690,(R Z7585 u111 111),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7638,(R u65 Z24 65)⟩,⟨(R Z889 u22 22),(R Z4967 u15 15),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u4 Z1822 4),(R Z5777 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,(R Z6819 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z212 65),(R Z4256 u91 91),(R (R Z7762 u30 30) u64 64),(R u65 Z212 65)⟩,⟨(R u86 Z1118 86),Z5338,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6070,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7030 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4419,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1336,(R Z5477 u91 91),Z1336,Z1336⟩,⟨Z2326,Z6350,Z2326,Z2326⟩,⟨(R Z3234 u64 64),(R Z7244 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z651,Z4592,Z651,Z651⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),Z5658,(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨Z2666,(R Z6590 u111 111),Z2666,Z2666⟩,⟨Z3538,(R Z7451 u30 30),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R Z7659 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z947,(R Z4998 u15 15),Z947,Z947⟩,⟨(R Z1865 u104 104),Z5810,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2857 u87 87),(R Z6859 u46 46),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4309,(R (R Z7791 u46 46) u111 111),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u23 Z1146 23),(R Z5378 u106 106),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2145,(R Z6158 u111 111),Z2145,Z2145⟩,⟨(R u121 Z3039 121),Z7080,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4490,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1366,(R Z5508 u91 91),Z1366,Z1366⟩,⟨(R u48 Z2406 48),Z6430,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3319,(R (R Z7287 u46 46) u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z694 78),Z4673,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u1 Z1663 1),Z5679,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2706 124),Z6646,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3593,(R (R Z7487 u64 64) u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R (R Z7694 u30 30) u111 111),(R u4 Z153 4)⟩,⟨(R u4 Z990 4),(R (R Z5019 u15 15) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z5859,Z1924,Z1924⟩,⟨(R u57 Z2918 57),Z6935,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4354 u91 91),(R Z7832 u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z5419 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2209,Z6234,Z2209,Z2209⟩,⟨(R u124 Z3098 124),(R (R Z7133 u30 30) u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4520,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1472 u30 30),Z5540,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6498,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R Z7369 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z739,Z4708,Z739,Z739⟩,⟨Z1736,(R Z5709 u106 106),Z1736,Z1736⟩,⟨(R u117 Z2737 117),(R Z6704 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3641,(R Z7562 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3886,(R (R Z7731 u64 64) u111 111),(R u68 Z170 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5052 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u40 Z1986 40),(R Z5992 u30 30),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u121 Z2938 121),(R Z6989 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4388,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1302,(R Z5452 u91 91),Z1302,Z1302⟩,⟨Z2239,(R Z6312 u30 30),Z2239,Z2239⟩,⟨(R (R Z3179 u46 46) u64 64),Z7191,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4559 u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5564,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2611,(R Z6550 u30 30),Z2611,Z2611⟩,⟨Z3424,Z7427,Z3424,Z3424⟩⟩,⟨⟨Z811,(R (R Z4942 u15 15) u106 106),Z811,Z811⟩,⟨Z1790,Z5741,Z1790,Z1790⟩,⟨(R u53 Z2754 53),Z6759,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3710,(R Z7595 u30 30),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34514 ok34514)
