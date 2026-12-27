import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s39633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 10671579287) (lf 8486276978811053899804) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 1117024657037197412) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179345) (lf 8781559983183671934988) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 614411) (lf 3391869) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 8855247897879028072492) (lf 15503581351) (lf 15503581351)) (node (lf 14698537163) (lf 855768599447978010) (lf 14698537163) (lf 14698537163)) (node (lf 16175177901) (lf 7969714100451206758426) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 819754097556504628) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 8855355988668131672116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178595533) (lf 1103496271069052996) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130743) (lf 1044949473765752868) (lf 16712130743) (lf 16712130743))) (node (node (lf 118757323341960) (lf 105562445217856) (lf 118757323341960) (lf 118757323341960)) (node (lf 11584834534455804051498) (lf 8265096210403906191418) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120967257) (lf 1044942874816839688) (lf 8120967257) (lf 8120967257)) (node (lf 3178785) (lf 1044943978355015748) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 7527091322972686172188) (lf 123708011454623) (lf 123708011454623)) (node (lf 5704884293) (lf 1103500665089097736) (lf 5704884293) (lf 5704884293)) (node (lf 15504007363) (lf 7453250299084138692628) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479093893) (lf 774704907143184412) (lf 112710479093893) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 8855301941074556616748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 1103512761327796256) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 7674728324857902694426) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 98962757812235) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 1080962874132430900) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 134705745363024) (lf 6107586627) (lf 6107586627)) (node (lf 7986864223) (lf 1044946175365038118) (lf 7986864223) (lf 7986864223))) (node (node (lf 120409073885339) (lf 981901276328181844) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124061) (lf 8486457142587358347328) (lf 4094124061) (lf 4094124061)) (node (lf 1558297154224275482) (lf 6272559594774731063308) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260715) (lf 8191327260602071187536) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 8265006121918684200988) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 909804098395127820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777095) (lf 7010456384819777716246) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187975) (lf 1008892087766876188) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 9150666019036560490540) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1103490771497566246) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 7969849211738563002400) (lf 811091) (lf 811091))) (node (node (lf 99516339626117) (lf 918834388870463542) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 8486367065097252634678) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12544308434414017740820) (lf 7010438362724686807048) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 891817184522125360) (lf 3211529) (lf 3211529))) (node (node (lf 10478020867438799962132) (lf 123154362826848) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115691405495) (lf 9150539935839179931724) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 7010456379322219577356) (lf 15101305045) (lf 15101305045)) (lf 3424567))) (node (node (node (lf 73735) (lf 3506545) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 1008892085149630492) (lf 12148056227) (lf 12148056227)) (node (lf 1477229061658427400) (lf 1103512760522489876) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 16040960227) (lf 7969849206241004863510) (lf 16040960227) (lf 16040960227))) (node (node (lf 2214731789) (lf 918828891312324652) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 8486340042399976734772) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 111058526748720) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 1044928583044513828) (lf 991349) (lf 991349))) (node (node (lf 1499287) (lf 864793392096739386) (lf 1499287) (lf 1499287)) (node (lf 1107989974220161190) (lf 1008906378800791606) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564253847) (lf 7674593206973476683784) (lf 14564253847) (lf 14564253847)) (node (lf 3227925) (lf 7305793463174249873470) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489035404) (lf 136347495727115) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362592289) (lf 8855446078252865290324) (lf 4362592289) (lf 4362592289)) (node (lf 15101321375) (lf 909804095509233676) (lf 15101321375) (lf 15101321375)) (lf 3408193)))) (node (node (node (node (lf 548869) (lf 3457357) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 6862999529118679597084) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1103464381204840456) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 7453160227091591118868) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1663115) (lf 3506557) (lf 1663115) (lf 1663115)) (node (lf 8486322024707295297670) (lf 7822239236948668891180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 134705744920602) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897103) (lf 7453232287984164061210) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403094675) (lf 864790093830291508) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333661712) (lf 8486457135990288580660) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132505178579089) (lf 1103512763743715396) (lf 132505178579089) (lf 132505178579089)) (node (lf 2039929) (lf 7305766428382346068006) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 1116998268757737479) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276715) (lf 1008908577824047162) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950553) (lf 7674755336560062316552) (lf 16711950553) (lf 16711950553)) (node (lf 3293473) (lf 8191291225207982391364) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 819740900799725596) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734412128261) (lf 666609718516678668) (lf 46734412128261) (lf 46734412128261)) (node (lf 55531981545509) (lf 7305793440084505690132) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7526974222789667537028) (lf 819740903148535836) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816082665643) (lf 8265096202707324796972) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301325) (lf 1103489671851704356) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317723467824) (lf 7969903251635556663322) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10537312403) (lf 1080962875676033076) (lf 10537312403) (lf 10537312403)) (node (lf 6863008549520194945170) (lf 9150666023434607001652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 1103512765085892696) (lf 14295916691) (lf 14295916691)) (node (lf 210014640521278) (lf 972870983906361386) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8043492070650799079562) (lf 1035944471588290644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094074925) (lf 9150566950839874437184) (lf 4094074925) (lf 4094074925)) (node (lf 121510733373595) (lf 7305577262904345001996) (lf 121510733373595) (lf 121510733373595)) (lf 3522861))) (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 8265060165114212745244) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 1103503963892465676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 7231862349700968775702) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 1116978477548142603) (lf 1302667) (lf 1302667)) (node (lf 11068316686594672508940) (lf 7822239241346715402292) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6375989323) (lf 134705745018918) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 7453376406470775062560) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 981884783653765174) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309031) (lf 8265060179407863906358) (lf 4228309031) (lf 4228309031)) (node (lf 121510330671253) (lf 7674521149379438624776) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 891820483057057840) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 1035951066443415563) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372703) (lf 8855446073854818779212) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832803997) (lf 7010483400919983849484) (lf 14832803997) (lf 14832803997)) (lf 3277113))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 1116978477548732444) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 134700241125398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878251) (lf 7453367393773962166294) (lf 16040878251) (lf 16040878251))) (node (node (lf 5435957257) (lf 981879286095626284) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 7822284277342989189172) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 134705073340464) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 127554355068964) (lf 2040053) (lf 2040053))) (node (node (lf 10134659209) (lf 1035930175722176523) (lf 10134659209) (lf 10134659209)) (node (lf 4362526773) (lf 1035927976699265078) (lf 4362526773) (lf 4362526773)) (node (lf 16577716375) (lf 936823494652854280) (lf 16577716375) (lf 16577716375)) (node (lf 3277079) (lf 1044942878440718398) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 1117019159478976523) (lf 4228128799) (lf 4228128799)) (node (lf 35738221944865) (lf 9150621005030519259220) (lf 35738221944865) (lf 35738221944865)) (node (lf 1843297) (lf 7453340366678639755276) (lf 1843297) (lf 1843297)) (lf 3162439)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 53330676293661) (lf 8043591149838238384156) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1103473177297993736) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 7969687075554907602964) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637717129) (lf 7822257251347178405932) (lf 15637717129) (lf 15637717129)) (node (lf 1495239061920104516) (lf 1103486373048336416) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13503521126143398363182) (lf 7969759136447480545306) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013723795) (lf 954862086109429812) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 981883681524891700) (lf 3557187619) (lf 3557187619)) (node (lf 1080978823360118928) (lf 1103503967784779846) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905708437720) (lf 7453367402570055188518) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 50031738740763) (lf 954875280517398604) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466155454634) (lf 9150666026733141884986) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272277) (lf 8191291192222633558024) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 7969903275824812474438) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 15101075617) (lf 7822257242551085383708) (lf 15101075617) (lf 15101075617)) (node (lf 954875284410613892) (lf 1103469879031496716) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603345245796859940) (lf 7453376399873705295892) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 253969) (lf 864776899690758172) (lf 253969) (lf 253969)) (node (lf 12550774955) (lf 9150566939844758159404) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 1103496268921569316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919587536) (lf 7453223284083444187168) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117108525670547) (lf 1116991671687872523) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074917) (lf 837769592960401462) (lf 4094074917) (lf 4094074917)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7453367404769078444074) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1117009263874179083) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 1035933474257403968) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253867162) (lf 8191020978444014092300) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260721))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 8486457122796149047324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352519) (lf 134700106907668) (lf 5973352519) (lf 5973352519)) (node (lf 9076870068535266394310) (lf 7453232285785140805654) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433735) (lf 819749693805658123) (lf 1433735) (lf 1433735)) (node (lf 130303739076749) (lf 8486322028001467220020) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1103490771766001706) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 1044946174962384928) (lf 2023651) (lf 2023651))) (node (node (lf 1252030385236402194) (lf 100062269456395) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 7986405415) (lf 8043735279319965663286) (lf 7986405415) (lf 7986405415)) (node (lf 9003002017000365523092) (lf 7453178234893030866952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 909835981346619440) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230797) (lf 1117015860944044043) (lf 121506572230797) (lf 121506572230797)) (node (lf 864796144299327662) (lf 1117004865827799116) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510338139) (lf 7969732107153134878732) (lf 6510338139) (lf 6510338139)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 6862999537914772619308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175256455500754599946) (lf 1103492969447112726) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857723248810) (lf 8191246163922941165590) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 9731940489) (lf 94567328940076) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 8486367063997741006900) (lf 7449600047) (lf 7449600047)) (node (lf 7583965263) (lf 1103490773108179006) (lf 7583965263) (lf 7583965263)) (node (lf 991351) (lf 1044939578160955428) (lf 991351) (lf 991351))) (node (node (lf 14563860617) (lf 918839886428602432) (lf 14563860617) (lf 14563860617)) (node (lf 171528109342772) (lf 9150666024534118629430) (lf 171528109342772) (lf 171528109342772)) (node (lf 1108007568621060246) (lf 7453340364479616499720) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195163) (lf 7674755366246876266558) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 6715389547731715719196) (lf 6375596059) (lf 6375596059)) (node (lf 1581246) (lf 1117012562409193562) (lf 1581246) (lf 1581246)) (node (lf 53332287299617) (lf 7305793435686459179020) (lf 53332287299617) (lf 53332287299617)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 8855247889082935050268) (lf 10805829789) (lf 10805829789)) (node (lf 8338874188302428700867) (lf 1103489669972656136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 7305658332095684329492) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (node (lf 15570616456) (lf 7822284272944942678060) (lf 15570616456) (lf 15570616456)) (node (lf 1495239061920055308) (lf 1103492970118201376) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058031) (lf 7453340374375221149722) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 1008905281637974068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 8486511179185817124916) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1103500669518282826) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 8191246172719034187814) (lf 2007277) (lf 2007277))) (node (node (lf 102815008792731) (lf 112156897542155) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 8486421113790339317824) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909905947) (lf 5682263784414951669772) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326247) (lf 7969930299621600002122) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 9150422815860589019164) (lf 2617548835) (lf 2617548835)) (node (lf 116561924366468) (lf 855760902866583564) (lf 116561924366468) (lf 116561924366468)) (node (lf 13208400242012121219142) (lf 8191264177221939052564) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 385055) (lf 954848892238331932) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 9150593961442522431532) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1103512761596231716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506990739664) (lf 909815090625511456) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14295474325) (lf 864791193073483830) (lf 14295474325) (lf 14295474325)) (node (lf 93091568025196665124454420) (lf 7822284278442500816950) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 46734814781461) (lf 7305577260705321746440) (lf 46734814781461) (lf 46734814781461)) (node (lf 3416479) (lf 7969903260431649685546) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025421) (lf 1035947767908483083) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592311) (lf 9150666030031676768320) (lf 4362592311) (lf 4362592311)) (node (lf 15101305051) (lf 7453160222693544607756) (lf 15101305051) (lf 15101305051)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 981870487385358364) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436383241) (lf 1103492969312894996) (lf 5436383241) (lf 5436383241)) (node (lf 16175145191) (lf 7231979443291280621590) (lf 16175145191) (lf 16175145191))) (node (node (lf 1695919) (lf 864785695515344940) (lf 1695919) (lf 1695919)) (node (lf 1062944631225090188) (lf 7527109350565335220276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 134705745051690) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 1044957170078826528) (lf 1859763) (lf 1859763))) (node (node (lf 12282159251) (lf 1116992771199516679) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 8855392018564662329398) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967054535) (lf 7010510420318724866056) (lf 14967054535) (lf 14967054535)) (node (lf 3293455) (lf 127556905418800) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 126453166162020) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 860289795624386718) (lf 8486484175180238897236) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321435) (lf 7453250294686092181516) (lf 15101321435) (lf 15101321435)) (lf 3162431))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 8043591158634331406380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980291) (lf 1103469879971020826) (lf 13758980291) (lf 13758980291)) (node (lf 1974509) (lf 1044949472826228758) (lf 1974509) (lf 1974509))) (node (node (lf 14026940553) (lf 1116987273641295883) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 8043699249423435006004) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 1103500668712976446) (lf 62128917192781) (lf 62128917192781)) (node (lf 974903) (lf 7969876235535350530084) (lf 974903) (lf 974903))) (node (node (lf 14563942537) (lf 1008911876090232843) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 8855301948771138011194) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 7453367386077380771848) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 1044949475510583358) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 7822194192156302082076) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 1117015860944076896) (lf 1597507) (lf 1597507)) (node (lf 12986944728738332016672) (lf 7453376395475658784780) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490121))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 8855211860285916020764) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 9150666050922397696102) (lf 6644359235) (lf 6644359235)) (node (lf 123710025179297) (lf 1044949472155140108) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 15503646887) (lf 9150395803058917769260) (lf 15503646887) (lf 15503646887)) (node (lf 14698504387) (lf 1103486372645683226) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 8191075029336124031002) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 837768496066019380) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678124) (lf 9150503893848021368884) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132506252353743) (lf 1103500669115629636) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023655) (lf 7453250308979743342630) (lf 2023655) (lf 2023655))) (node (node (lf 118757994446984) (lf 1035933476472012864) (lf 118757994446984) (lf 118757994446984)) (node (lf 11584834534455804051482) (lf 954865382295502906) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101272277) (lf 7674737322161552801800) (lf 15101272277) (lf 15101272277)) (node (lf 3211553) (lf 7674755369545411149892) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 7822239228152575868956) (lf 10805813393) (lf 10805813393)) (node (lf 6778626117) (lf 1103503963624030216) (lf 6778626117) (lf 6778626117)) (node (lf 15504007331) (lf 909808493555744788) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552835717) (lf 810733703893778460) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994466657705893576714) (lf 9150449846254446313516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301381) (lf 1103473179177041956) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856716849) (lf 7453376403172240179226) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836931262867980292) (lf 98965375451188) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 1116991671688265780) (lf 12282388627) (lf 12282388627)) (node (lf 1745107) (lf 1103512764549021776) (lf 1745107) (lf 1745107)) (node (lf 7449862207) (lf 8781559997477323096102) (lf 7449862207) (lf 7449862207))) (node (node (lf 120409073901723) (lf 1008922873824018516) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362575925) (lf 8855392024062220468288) (lf 4362575925) (lf 4362575925)) (node (lf 1558297154224209946) (lf 666609713886167052) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309867) (lf 1044953874765119568) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 864776897073512476) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 1103492968776024076) (lf 13893165251) (lf 13893165251)) (node (lf 131407277777063) (lf 7453178242589612261398) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302673) (lf 85771235917852) (lf 1302673) (lf 1302673)) (node (lf 33538393350181) (lf 6863008549512073887796) (lf 33538393350181) (lf 33538393350181)) (node (lf 6376005711) (lf 1103492970520854566) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 1044939577892519968) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 954863185621057590) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152566636692) (lf 8855301946572114755638) (lf 134152566636692) (lf 134152566636692)) (node (lf 12544308436063486509076) (lf 7231799291609604079624) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227913) (lf 909831583300042800) (lf 3227913) (lf 3227913))) (node (node (lf 10478020867438799962124) (lf 123152013983755) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106115691405487) (lf 9150566957436944203852) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305037) (lf 7453178237092054122508) (lf 15101305037) (lf 15101305037)) (lf 3178809))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 8486511165991677591580) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477229061658411016) (lf 1103469879702585366) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16040960171) (lf 1044939577221431318) (lf 16040960171) (lf 16040960171))) (node (node (lf 3288473613) (lf 954857684640038923) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 8855274923874838855732) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 134703730999344) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 882795691481890852) (lf 958565) (lf 958565))) (node (node (lf 12282159251) (lf 864793392365174842) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 8486511180285328752694) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16577667223) (lf 7453250292487068925960) (lf 16577667223) (lf 16577667223)) (node (lf 3162391) (lf 7453367415764194721854) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 136348770959460) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 9150593983432754987092) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070927) (lf 972854491231944716) (lf 14967070927) (lf 14967070927)) (lf 3522881)))) (node (node (node (node (lf 548871) (lf 3490125) (lf 548871) (lf 548871)) (node (lf 14966841503) (lf 7084360458003596869660) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 1103466580228128776) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 5903651739295679725588) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 8264961094718503436332) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 1103472079396962336) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 7969741122048971030554) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 918833289090400308) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 8855392017465150701620) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 1103492972668338246) (lf 132506252353681) (lf 132506252353681)) (node (lf 1693419988264583256) (lf 7453340380972290916390) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50029859676187) (lf 1116998269764829248) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911276699) (lf 9150593969139103825978) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843417) (lf 7969903241739952013320) (lf 1843417) (lf 1843417)) (node (lf 3195173) (lf 1044949475913236548) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 123708011454621) (lf 9150404801462079504412) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 1103463281961631756) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603345245797105732) (lf 7453367392674450538516) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 7527046280383705464964) (lf 819740903416971292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745468587) (lf 954857685714108460) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 1103490771363348516) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192107241) (lf 8781559990880253329434) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925139) (lf 1080962874132037643) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 7084387493895012302902) (lf 1482805) (lf 1482805)) (node (lf 1794259) (lf 134705745477726) (lf 1794259) (lf 1794259)) (node (lf 210014103650366) (lf 127554757722154) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 8043618172539944263818) (lf 1035944469373550603) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094074909) (lf 1008911876358930496) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 7453151215494289850380) (lf 122610245066907) (lf 122610245066907)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 5436399685) (lf 134705744805900) (lf 5436399685) (lf 5436399685)) (node (lf 135805726941383) (lf 7453223278585886048278) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 1116978478823964700) (lf 1433739) (lf 1433739)) (node (lf 11068316684945203691532) (lf 8043600170231632674868) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449731147) (lf 1103512761730449446) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 7674755349754201849888) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 1008906381149601846) (lf 1237015) (lf 1237015)) (node (lf 4228309015) (lf 918834386253217846) (lf 4228309015) (lf 4228309015)) (node (lf 9003002018649834406084) (lf 5903651732698609958920) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 909834881834975280) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 1080987064931844192) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309487) (lf 9150593979034708475980) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832738461) (lf 7453205258689818394636) (lf 14832738461) (lf 14832738461)) (lf 3309881))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 9150620974244193681436) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175202411205714526218) (lf 1103486372377247766) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040681643) (lf 7674728322658879438870) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288604689) (lf 1008900880973791243) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 8043645206227906461748) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412365) (lf 16443572272) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007253) (lf 7231979450987862016036) (lf 2007253) (lf 2007253))) (node (node (lf 14563860629) (lf 1116994971229945914) (lf 14563860629) (lf 14563860629)) (node (lf 8120623157) (lf 1080963973644058678) (lf 8120623157) (lf 8120623157)) (node (lf 16577519767) (lf 972852292208689160) (lf 16577519767) (lf 16577519767)) (node (lf 3293463) (lf 7453376422963449479230) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 1117019160754192486) (lf 6375612447) (lf 6375612447)) (node (lf 4362477601) (lf 9150666041026793046100) (lf 4362477601) (lf 4362477601)) (node (lf 53332690018385) (lf 7674701295563557027852) (lf 53332690018385) (lf 53332690018385)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 10625612834976808796176) (lf 8264952078723155656732) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 1103475376321282056) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714698912) (lf 7010483405318030360596) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11141415048) (lf 837764095402262572) (lf 11141415048) (lf 11141415048)) (node (lf 12248998395249496195084) (lf 1103489671583268896) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194343) (lf 909811792090628122) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 954862086377865268) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 8486484157588052852788) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906966672) (lf 134705745281094) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1121531563521933528) (lf 7674728331454972461094) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85231410240267290920763402) (lf 981896878281670732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 7822338327135587500096) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711885013) (lf 1044949471886704648) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 7969930297422576746566) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 123708011454609) (lf 8264979100320919928860) (lf 123708011454609) (lf 123708011454609)) (node (lf 112163408068740) (lf 1103472078054785036) (lf 112163408068740) (lf 112163408068740)) (node (lf 1892455) (lf 7674737328758622568468) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 918820095219302428) (lf 385041) (lf 385041)) (node (lf 12550791339) (lf 1008900881242652716) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 1103500666968145956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507124990184) (lf 7453232291282698944544) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136283283) (lf 1116991672963498036) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074901) (lf 8486340043499488362550) (lf 4094074901) (lf 4094074901)) (node (lf 14698569875) (lf 7453115184498247565320) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 7674728333653995716650) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 1117009265149542484) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244527) (lf 1080969471202197568) (lf 35738356244527) (lf 35738356244527)) (node (lf 999920078253801626) (lf 1044916486805815308) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 8855392004271011168284) (lf 1351717) (lf 1351717)) (node (lf 5436399625) (lf 855765300913094676) (lf 5436399625) (lf 5436399625)) (node (lf 9076870068535266394278) (lf 7969741119849947774998) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695879) (lf 819749699509993516) (lf 1695879) (lf 1695879)) (node (lf 95119165653132) (lf 8855256909476329340980) (lf 95119165653132) (lf 95119165653132)) (node (lf 100949364644900102929465414) (lf 909820591069544490) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023635) (lf 8781559994178788212768) (lf 2023635) (lf 2023635))) (node (node (lf 1252030384766599174) (lf 100064887078966) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 7986405399) (lf 8265096208204882935862) (lf 7986405399) (lf 7986405399)) (node (lf 9003002018649834291348) (lf 7969687068957837836296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211535) (lf 936859778536783920) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 1117015862219309152) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299327646) (lf 9150621000632472748108) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338127) (lf 1044925282898968588) (lf 6510338127) (lf 6510338127)) (lf 3473723))) (node (node (node (lf 1188959098322862084) (lf 3424633) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 7084360466799689891884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 1103496267982045206) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857723052202) (lf 7674755344256643710998) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10805715085) (lf 1035922479140667403) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 8855301945472603127860) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 909831586185822270) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147495) (lf 7305793448880598712356) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747849) (lf 954868683179196480) (lf 10805747849) (lf 10805747849)) (node (lf 171531867439156) (lf 7822284280641524072506) (lf 171531867439156) (lf 171531867439156)) (node (lf 1108004269683425430) (lf 7674701293364533772296) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3244315) (lf 7969903271426765963326) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 6862963500321660567580) (lf 4228112407) (lf 4228112407)) (node (lf 12953567392) (lf 9150621008329054142554) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457315920) (lf 7453367388276404027404) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 9150395794262824747036) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 1103490769484300296) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 7453232284685629177876) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479126669) (lf 100064886702087) (lf 112710479126669) (lf 112710479126669)) (node (lf 15570600072) (lf 8265006130714777223212) (lf 15570600072) (lf 15570600072)) (node (lf 114912724082885) (lf 1103496268653133856) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 7969849208440028119066) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 1008905279020367883) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 8855446060660679245876) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 134705745313866) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 7674755353052736733222) (lf 2007261) (lf 2007261))) (node (node (lf 120407194837147) (lf 1035940071326973963) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362575931) (lf 9150503900445091135552) (lf 4362575931) (lf 4362575931)) (node (lf 52232909840411) (lf 5903624713299868942348) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 1044949476315889738) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 7527136358968959959068) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1103486371706159116) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 8781559987581718446100) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 647199) (lf 981870490002604060) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 1035922479141126188) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 134701314867238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 7231979448788838760480) (lf 974947) (lf 974947))) (node (node (lf 12147925125) (lf 864791188308672523) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 8043645207327418089526) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 7453151213295266594824) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 8191264189316566958122) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 1117012563415990362) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148511) (lf 8265096220299510841420) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832853205) (lf 5903651734897633214476) (lf 14832853205) (lf 14832853205)) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 8486484144393913319452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973254153) (lf 1103496267847827476) (lf 5973254153) (lf 5973254153)) (node (lf 16712016103) (lf 7305766419586253045782) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574581133446) (lf 864785690750451723) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129753983254668) (lf 7822257255745224917044) (lf 129753983254668) (lf 129753983254668)) (node (lf 16040730831) (lf 134702925594672) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 7453232293481722200100) (lf 1728691) (lf 1728691))) (node (node (lf 1237139) (lf 1116992772206690358) (lf 1237139) (lf 1237139)) (node (lf 105015642742935) (lf 9150539923744552026166) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716441) (lf 7231871349203642138632) (lf 16577716441) (lf 16577716441)) (node (lf 3326223) (lf 1071967769371164720) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084564) (lf 131948912345095) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581121) (lf 9150566961834990714964) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 7674611223571009454092) (lf 123710025195727) (lf 123710025195727)) (lf 3211583))) (node (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 8264952087519248678956) (lf 12282290339) (lf 12282290339)) (node (lf 14698520779) (lf 765696606900404250) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 1044953870872805398) (lf 1941709) (lf 1941709))) (node (node (lf 14027071633) (lf 1116987274916986924) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 8265060178308352278580) (lf 16040452263) (lf 16040452263)) (node (lf 7584096337) (lf 134705745215550) (lf 7584096337) (lf 7584096337)) (node (lf 7986798647) (lf 8191237164420267802660) (lf 7986798647) (lf 7986798647))) (node (node (lf 87970997764232) (lf 1008911878976176192) (lf 87970997764232) (lf 87970997764232)) (node (lf 34638710399019) (lf 9150449853951027707962) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288981) (lf 7674728314962298044424) (lf 6510288981) (lf 6510288981)) (node (lf 3391773) (lf 1044957172092092478) (lf 3391773) (lf 3391773))) (node (node (lf 10805829783) (lf 8043555121041219354652) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 9150621011627589025888) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 7674755338759085572108) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 9150359765465805717532) (lf 14966579355) (lf 14966579355)) (node (lf 97322144410151951708749891) (lf 1103458883646619656) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025113761) (lf 1044953870201716748) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 127005875298467) (lf 6863008545114027376684) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 1103489671180615706) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 7231862351899992031258) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 864790093561856052) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 8265096207105371308084) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353741) (lf 1103503967650562116) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781943) (lf 909818389160394790) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757994430600) (lf 1035933474257109003) (lf 118757994430600) (lf 118757994430600)) (node (lf 11584834534455803985946) (lf 8486457139288823463994) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16711885013) (lf 7969885227341442498568) (lf 16711885013) (lf 16711885013)) (node (lf 3244321) (lf 7969903274725300846660) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 12953329821) (lf 8043600157037493141532) (lf 12953329821) (lf 12953329821)) (node (lf 6778691653) (lf 134705744773128) (lf 6778691653) (lf 6778691653)) (node (lf 1859779) (lf 7453340371076686266388) (lf 1859779) (lf 1859779))) (node (node (lf 112711552966797) (lf 810733698323546123) (lf 112711552966797) (lf 112711552966797)) (node (lf 10994520702001000833034) (lf 7822338316140471222316) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 130306155323589) (lf 134701180649508) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317723713616) (lf 7969885237237047148570) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10182981046450943836164) (lf 1035926879402246196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 8855473082258443518004) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 1103503968992739416) (lf 14698586323) (lf 14698586323)) (node (lf 210014640652382) (lf 1044953871946547238) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120409073868947) (lf 1008922874092453972) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362575917) (lf 9150539929242110165056) (lf 4362575917) (lf 4362575917)) (node (lf 1558295504352788506) (lf 7010429357724455305228) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 1044957173300052048) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 8486367050803601473564) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1103496267310956556) (lf 15503777987) (lf 15503777987)) (node (lf 135805324288199) (lf 7010483406417541988374) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433745) (lf 1035913683047514123) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 7084369478396991160372) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1103496269055787046) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 7674728328156437577760) (lf 679987) (lf 679987))) (node (node (lf 117110136348821) (lf 954863185889493046) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 7305586267904576503816) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 972881979022753840) (lf 3260681) (lf 3260681))) (node (node (lf 10478020865789331144716) (lf 123154631262304) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691405471) (lf 1008918473428697164) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101304989) (lf 7969687071156861091852) (lf 15101304989) (lf 15101304989)) (lf 3211577))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 8855446047466539712540) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1103472078725873686) (lf 1663051) (lf 1663051)) (node (lf 15906463915) (lf 8781505945485701529622) (lf 15906463915) (lf 15906463915))) (node (node (lf 2214731785) (lf 954857688331354156) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 9150422829054728552500) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 134704133701680) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 909817289648767012) (lf 958549) (lf 958549))) (node (node (lf 12282224791) (lf 954865384912748602) (lf 12282224791) (lf 12282224791)) (node (lf 1107986125593821334) (lf 8855446061760190873654) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16577716423) (lf 882780298319101960) (lf 16577716423) (lf 16577716423)) (node (lf 3211543) (lf 7674728344649111994430) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1080990361923141643) (lf 2214846491) (lf 2214846491)) (node (lf 4362575921) (lf 1080980466318475348) (lf 4362575921) (lf 4362575921)) (node (lf 14967070879) (lf 127552744456204) (lf 14967070879) (lf 14967070879)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3408207) (lf 155659) (lf 155659)) (node (lf 8191210140627843104918) (lf 7527082315773431414812) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 1103469878763061256) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 7010456383720266088468) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637733541) (lf 9150404810258172526636) (lf 15637733541) (lf 15637733541)) (node (lf 42336231399437) (lf 1103473178908606496) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 7010528444612839030810) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 918833285130780683) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 9150539922645040398388) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898670284) (lf 1103496271203270726) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 136905775456473) (lf 7969849215037097885734) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 32437539397651) (lf 1116998268757737483) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911211163) (lf 1116994970223149114) (lf 105015911211163) (lf 105015911211163)) (node (lf 2040025) (lf 8781559980984648679432) (lf 2040025) (lf 2040025)) (node (lf 3227941) (lf 1044953873959813188) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 7084387479601361141788) (lf 12953329809) (lf 12953329809)) (node (lf 117111747289221) (lf 1103464381473275916) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603345245797105700) (lf 7674728321559367811092) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 7527046286980976582794) (lf 837755301926486044) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102815948431523) (lf 8486457131592242069548) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793800333) (lf 909817292534661156) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192074449) (lf 1044949473094664218) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408787) (lf 1116991671687872519) (lf 14295408787) (lf 14295408787)) (node (lf 3557187621) (lf 7822257256844736544822) (lf 3557187621) (lf 3557187621)) (node (lf 1728707) (lf 1103512765488545886) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 7453340383171314171946) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 1117009263874179079) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 8486511185782886891584) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 7674512144379207122956) (lf 122610245001371) (lf 122610245001371)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 8265096193911231774748) (lf 12013887651) (lf 12013887651)) (node (lf 5973270597) (lf 1103512759985618956) (lf 5973270597) (lf 5973270597)) (node (lf 131407143297191) (lf 7010510428015306260502) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 810742494416699403) (lf 1695883) (lf 1695883)) (node (lf 11068316686594672459788) (lf 8264961099116549947444) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6375989319) (lf 134701583302698) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 7969903254934091546656) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856606773254) (lf 1008906381418037302) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7986470967) (lf 8486421108292781178934) (lf 7986470967) (lf 7986470967)) (node (lf 9003002018649834406036) (lf 6272586614173472079880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 936856480001851440) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 1080987065200279648) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309471) (lf 1035940071327170636) (lf 105015911309471) (lf 105015911309471)) (node (lf 8265136760400524181660) (lf 8191075021639542636556) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3359035))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 810742502000967812) (lf 9150666010240467468316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175256455500821782538) (lf 1103489670912180246) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15235375275) (lf 7453376400973216923670) (lf 15235375275) (lf 15235375275))) (node (node (lf 5436088337) (lf 1008900883859898412) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 8265006135112823734324) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434573) (lf 134706147213360) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007221) (lf 7453340379872779288612) (lf 2007221) (lf 2007221))) (node (node (lf 10805764233) (lf 1116994970222805003) (lf 10805764233) (lf 10805764233)) (node (lf 8120705079) (lf 1116992771199893558) (lf 8120705079) (lf 8120705079)) (node (lf 1108007568621060294) (lf 7231979435594699227144) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3326231) (lf 7674737351848366751806) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 1117024657037197323) (lf 2080595991) (lf 2080595991)) (node (lf 11806208975238779502624) (lf 9150593986731289870426) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690018337) (lf 7969849200743446724620) (lf 53332690018337) (lf 53332690018337)) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 10625756950164884652048) (lf 810733701544968220) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 134699301601288) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 7453205263087864905748) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 15570616484) (lf 9150422824656682041388) (lf 15570616484) (lf 15570616484)) (node (lf 1495239061920104460) (lf 1103490771094913056) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194319) (lf 7231979445490303877146) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 981883683873701940) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 9150566944242804670516) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898670224) (lf 1103512763877933126) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 136905574121688) (lf 7453376409769309945894) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 85232590831888008332066826) (lf 1008918476045942860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 8043699256020504772672) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711950553) (lf 1044953869933281288) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 1044949476047454278) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 837755299309240348) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 116561454579844) (lf 1103473177566429196) (lf 116561454579844) (lf 116561454579844)) (node (lf 56631493189671) (lf 7674755343157132083220) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647185) (lf 954848888546885639) (lf 647185) (lf 647185)) (node (lf 12550758563) (lf 8486511174787770613804) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 1103503965503078436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507124990160) (lf 7453250305681208459296) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10537312389) (lf 837769595309211702) (lf 10537312389) (lf 10537312389)) (node (lf 3557072917) (lf 9150422830154240180278) (lf 3557072917) (lf 3557072917)) (node (lf 1744981) (lf 6124985639985762959368) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 7453376411968333201450) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 1008926172627337306) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244511) (lf 1116998268758032448) (lf 35738356244511) (lf 35738356244511)) (node (lf 990912328639266970) (lf 8781316788803793485836) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 55528357404707) (lf 9150539909450900865052) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973270537) (lf 1103489670777962516) (lf 5973270537) (lf 5973270537)) (node (lf 9076843046387410583718) (lf 7453250300183650320406) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433759) (lf 837764092583575563) (lf 1433759) (lf 1433759)) (node (lf 129753983303844) (lf 9150404814656219037748) (lf 129753983303844) (lf 129753983303844)) (node (lf 14027448523) (lf 1103492970789290026) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 1044949473497317408) (lf 2023603) (lf 2023603))) (node (node (lf 1252030385236402182) (lf 1035927978913873974) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 34638307581975) (lf 954863183272247350) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564352199) (lf 7453205256490795139080) (lf 14564352199) (lf 14564352199)) (node (lf 3244303) (lf 972888576092618800) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682637) (lf 126452897726564) (lf 121506840682637) (lf 121506840682637)) (node (lf 864796144299262110) (lf 9150666036628746534988) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338079) (lf 7453232280287582666764) (lf 6510338079) (lf 6510338079)) (lf 3506491))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 10847144912192639614982) (lf 7527082324569524437036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893214411) (lf 1103500666028621846) (lf 13893214411) (lf 13893214411)) (node (lf 129757540335786) (lf 7969903249436533407766) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14026940557) (lf 1080958476085461003) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 9150449850652492824628) (lf 12819226795) (lf 12819226795)) (node (lf 6510223437) (lf 1103492972131467326) (lf 6510223437) (lf 6510223437)) (node (lf 8121147447) (lf 7453367401470543560740) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942549) (lf 954868683447631936) (lf 14563942549) (lf 14563942549)) (node (lf 171531867521078) (lf 864793389747929146) (lf 171531867521078) (lf 171531867521078)) (node (lf 1108007568620961942) (lf 7969849198544423469064) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3277083) (lf 8191264200311683235902) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 7084324429206577840156) (lf 6375596055) (lf 6375596055)) (node (lf 12953567392) (lf 9150666044325327929434) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457315872) (lf 7674728317161321299980) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408201)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 12953329823) (lf 6863008536317934354460) (lf 12953329823) (lf 12953329823)) (node (lf 46734412128323) (lf 1103492968507588616) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024067) (lf 7674593213570546450452) (lf 6913024067) (lf 6913024067))) (node (node (lf 112711552868493) (lf 126452897726475) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 864785693166534700) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 1103500666699710496) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911023) (lf 1044939577489866778) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509587) (lf 1008905281906409524) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170899) (lf 9150593965840568942644) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 1103500669920936016) (lf 5704933443) (lf 5704933443)) (node (lf 1941725) (lf 7969903258232626429990) (lf 1941725) (lf 1941725))) (node (node (lf 102814874558611) (lf 1117004865827602443) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124085) (lf 8265096213702441074752) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 6051198665889813790732) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 8191327257303536304202) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 7822284264148849655836) (lf 2886000675) (lf 2886000675)) (node (lf 6912860231) (lf 1103489670241091596) (lf 6912860231) (lf 6912860231)) (node (lf 13208400238163494748198) (lf 1044949472692011028) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81605370723245044590002182) (lf 1008892084880637959) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538393350187) (lf 1116987273641754668) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695823) (lf 1103486373450989606) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 7305766425083811184672) (lf 974931) (lf 974931))) (node (node (lf 14295408773) (lf 864791193341919286) (lf 14295408773) (lf 14295408773)) (node (lf 134152566751396) (lf 8265006136212335362102) (lf 134152566751396) (lf 134152566751396)) (node (lf 12544308436063486623812) (lf 7674512142180183867400) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 1044946175633473578) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477269) (lf 1117012562409111563) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228341815) (lf 8486457149184428113996) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 6125012663782550487052) (lf 14832853197) (lf 14832853197)) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 8855419025868775440412) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973352457) (lf 1103500665894404116) (lf 5973352457) (lf 5973352457)) (node (lf 16712081641) (lf 7453340372176197894166) (lf 16712081641) (lf 16712081641))) (node (node (lf 1187857) (lf 864785695783780396) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 8264979113515059462196) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 134703328297008) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 7453250307880231714852) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12282224791) (lf 1116992771199516683) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 981884781036519478) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967054487) (lf 7305658325498614562824) (lf 14967054487) (lf 14967054487)) (node (lf 3178773) (lf 972891874627551280) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084556) (lf 131948912345099) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592317) (lf 1008922871475208276) (lf 4362592317) (lf 4362592317)) (node (lf 123710025195679) (lf 7969759128750899150860) (lf 123710025195679) (lf 123710025195679)) (lf 3309887))) (node (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 810742497637990444) (lf 15503515811) (lf 15503515811)) (node (lf 120410416439491) (lf 1103475377529241626) (lf 120410416439491) (lf 120410416439491)) (node (lf 1941677) (lf 7010483408616565243930) (lf 1941677) (lf 1941677))) (node (node (lf 936836693155217544) (lf 819754097288069172) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16040583343) (lf 918833286741590068) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 1103490773510832196) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 7674755351953225105444) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490509791368) (lf 105562176782400) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 34638576050203) (lf 7822338323837052616762) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 7969876220142187741192) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490077) (lf 7674737355146901635140) (lf 3490077) (lf 3490077))) (node (node (lf 12819112095) (lf 8264916049926136627228) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 9150666047623862812768) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 7969903243938975268876) (lf 123710025212113) (lf 123710025212113)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3440973) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 6715425576528734748700) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1103463281693196296) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 7305586274501646270484) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1400971) (lf 3473789) (lf 1400971) (lf 1400971)) (node (lf 127005875364007) (lf 7084369473998944649260) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 1103492969715548186) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 7453223280784909303834) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 864790088797028363) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 954862083760619572) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556881) (lf 134705745264708) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023607) (lf 7231979452087373643814) (lf 2023607) (lf 2023607))) (node (node (lf 1269787) (lf 1080969472745799744) (lf 1269787) (lf 1269787)) (node (lf 11584825526706189451290) (lf 9150539925943575281722) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1777877) (lf 1044943974328483848) (lf 1777877) (lf 1777877)) (node (lf 3277089) (lf 7969930296323065118788) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 8264961085922410414108) (lf 15100813469) (lf 15100813469)) (node (lf 55531042086981) (lf 1103512759717183496) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 7969849205141493235732) (lf 1859747) (lf 1859747))) (node (node (lf 6346382602072256233604) (lf 810733704162213916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994520702000933650442) (lf 9150503889449974857772) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724033677) (lf 1103486373316771876) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317723713584) (lf 7674755346455666966554) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10182981059645083369476) (lf 1035926877187244043) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 9150620987438333214772) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 134705745428568) (lf 14295916739) (lf 14295916739)) (node (lf 210014640652350) (lf 909820588183650346) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6862900449933387776138) (lf 116557561495636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362575901) (lf 981890278594658368) (lf 4362575901) (lf 4362575901)) (node (lf 122610379350171) (lf 7231790286609372577804) (lf 122610379350171) (lf 122610379350171)) (node (lf 3506477) (lf 1044957173836922968) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 9150449837458353291292) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 1103500665357533196) (lf 15503843527) (lf 15503843527)) (node (lf 128108608413863) (lf 7453205264187376533526) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695889) (lf 1116978478555529244) (lf 1695889) (lf 1695889)) (node (lf 33538393350157) (lf 7527091336166825705524) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214727) (lf 1103500667102363686) (lf 5302214727) (lf 5302214727)) (node (lf 13651122103079349665842) (lf 8191237162221244547104) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117110136283269) (lf 981884783385329718) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691405351) (lf 7822338321638029361206) (lf 3691405351) (lf 3691405351)) (node (lf 119311307415701) (lf 7453160220494521352200) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 127556100014128) (lf 3293449) (lf 3293449))) (node (node (lf 10478020867438799912972) (lf 1035951068658057312) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 106115691372719) (lf 8486511192379956658252) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832804045) (lf 6272613637970259607564) (lf 14832804045) (lf 14832804045)) (lf 3227961))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 9150593952646429409308) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 1103473178237517846) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040878283) (lf 7305793441184017317910) (lf 16040878283) (lf 16040878283))) (node (node (lf 3288473609) (lf 981879282806915083) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 7527136372163099492404) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 134704670638128) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 972867685371478052) (lf 958517) (lf 958517))) (node (node (lf 10805764245) (lf 102263910334522) (lf 10805764245) (lf 10805764245)) (node (lf 1107989974220062870) (lf 9150593966940080570422) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14966907031) (lf 909801896485978120) (lf 14966907031) (lf 14966907031)) (node (lf 3227927) (lf 7969876249829001691198) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 1117019160485757030) (lf 2214846487) (lf 2214846487)) (node (lf 4362575905) (lf 1117009263874310228) (lf 4362575905) (lf 4362575905)) (node (lf 1008928926708908190) (lf 7231979437793722482700) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457347)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 7822230220953321111580) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1103472077786349576) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 7453178241490100633620) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637733513) (lf 7084387488397454164012) (lf 15637733513) (lf 15637733513)) (node (lf 44535388872717) (lf 134700912214048) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 7453250302382673575962) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 918833289358835764) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 8265123228703135580212) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 1103500669249847366) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905708437736) (lf 7305793449980110340134) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 50031738724379) (lf 1116998270033264704) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 9150620990736868098106) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930389) (lf 7969930263337716285448) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 7674755370644922777670) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 7527109337371195686940) (lf 15100813457) (lf 15100813457)) (node (lf 116561924366530) (lf 1103466580496564236) (lf 116561924366530) (lf 116561924366530)) (node (lf 13134604253569890156580) (lf 7969876226739257507860) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7527046286980775231620) (lf 864776899422322716) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611234467) (lf 9150539918246993887276) (lf 11611234467) (lf 11611234467)) (node (lf 130305886822541) (lf 1103492970386636836) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856721) (lf 8781623041275036631066) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339626131) (lf 1116991672695062580) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187605) (lf 8264979114614571089974) (lf 3557187605) (lf 3557187605)) (node (lf 1728659) (lf 134706148212846) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 1044939578563608618) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 1117009264881107028) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 7969660049559096819724) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 954848889621086236) (lf 15235113123) (lf 15235113123)) (node (lf 4765294601) (lf 1103472078591655956) (lf 4765294601) (lf 4765294601)) (node (lf 135805189808295) (lf 7305658333195195957270) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 810742500255236140) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 819754094939258932) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1103489672254357546) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 8191264183819008819232) (lf 2007219) (lf 2007219))) (node (node (lf 1252017190627065862) (lf 100064618643510) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3691307031) (lf 9150503894947532996662) (lf 3691307031) (lf 3691307031)) (node (lf 9002984002601856041108) (lf 7010456377123196321800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293453) (lf 972885277557686320) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 1117015861950873696) (lf 121506572230805) (lf 121506572230805)) (node (lf 7084410014100092207262) (lf 1080976068271964236) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1826911) (lf 7453223273088327909388) (lf 1826911) (lf 1826911)) (lf 3391803))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 6715425585324827770924) (lf 1368103) (lf 1368103)) (node (lf 12175256454401242972170) (lf 1103490770423824406) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 130857723248842) (lf 7674737329858134196246) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5436219409) (lf 94564711235595) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 864790091213045812) (lf 7449468967) (lf 7449468967)) (node (lf 6510223439) (lf 1103489673596534846) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 7674701308757696561188) (lf 2023543) (lf 2023543))) (node (node (lf 14563942551) (lf 1116994971498381370) (lf 14563942551) (lf 14563942551)) (node (lf 8120705077) (lf 9150620988537844842550) (lf 8120705077) (lf 8120705077)) (node (lf 999917878626533526) (lf 7305766411889671651336) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3162395) (lf 7969885257028256448574) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 6641602571436743295004) (lf 4228112411) (lf 4228112411)) (node (lf 12953567392) (lf 1080983764853358682) (lf 12953567392) (lf 12953567392)) (node (lf 53332689952801) (lf 1044939576550342668) (lf 53332689952801) (lf 53332689952801)) (lf 3260743)))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 10625756967207516225552) (lf 8486313007608072929308) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 1103486371437723656) (lf 15235375299) (lf 15235375299)) (node (lf 1013430876934635680) (lf 7453223277486374420500) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 112709673787525) (lf 3506559) (lf 112709673787525) (lf 112709673787525)) (node (lf 127554490237064) (lf 7527136367765052981292) (lf 127554490237064) (lf 127554490237064)) (node (lf 1495237412451287052) (lf 909815093511405600) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194287) (lf 7305766421785276301338) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 981883684142137396) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1008905279289163828) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653840) (lf 1103496271471706186) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 25502318652) (lf 7674737338654227218470) (lf 25502318652) (lf 25502318652))) (node (node (lf 85232590957989897410068490) (lf 112156897542151) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 918839883811356736) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 5534689831825006821388) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 1044953874094030918) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 8855274910680699322396) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 134699570036748) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 7969903248337021779988) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 954848888546885643) (lf 253963) (lf 253963)) (node (lf 6862972516324592599178) (lf 8855446056262632734764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 134705745002532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507124957392) (lf 891800691847594016) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12147990677) (lf 837769595577647158) (lf 12147990677) (lf 12147990677)) (node (lf 33538661720085) (lf 7527136373262611120182) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 7231790284410349322248) (lf 48933972369477) (lf 48933972369477)) (node (lf 3350935) (lf 7674755355251759988778) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 119856096378970) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592315) (lf 9150620994035402981440) (lf 4362592315) (lf 4362592315)) (node (lf 999919527894007962) (lf 5682272791614206427148) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 8265123215508996046876) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973352517) (lf 1103490770289606676) (lf 5973352517) (lf 5973352517)) (node (lf 9076870067985174806694) (lf 909809593067372566) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 837764098019508268) (lf 1695903) (lf 1695903)) (node (lf 129753983303820) (lf 7084387492795500675124) (lf 129753983303820) (lf 129753983303820)) (node (lf 14027448519) (lf 1103496269324222506) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 1044953871543894048) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 1035927976698888203) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93696104730988573316399126) (lf 8486457137089800208438) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564352151) (lf 7453223270889304653832) (lf 14564352151) (lf 14564352151)) (node (lf 3260687) (lf 999910174259494960) (lf 3260687) (lf 3260687))) (node (node (lf 121506572181645) (lf 126450683117579) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144030826654) (lf 981901273710936148) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087631) (lf 7231889365801174908940) (lf 6376087631) (lf 6376087631)) (lf 3522875))) (node (node (node (lf 1187977) (lf 3473785) (lf 1187977) (lf 1187977)) (node (lf 10847144912193109417990) (lf 7822230229749414133804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 134705744887830) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857051963562) (lf 1044946174291296278) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10805715081) (lf 1116987273641295879) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 7822338320538517733428) (lf 16040452267) (lf 16040452267)) (node (lf 7583965261) (lf 1103496270666399806) (lf 7583965261) (lf 7583965261)) (node (lf 974951) (lf 7674728330355460833316) (lf 974951) (lf 974951))) (node (node (lf 14563844233) (lf 981890281211904064) (lf 14563844233) (lf 14563844233)) (node (lf 171531867521076) (lf 8486367067296275890234) (lf 171531867521076) (lf 171531867521076)) (node (lf 1108007568218308758) (lf 7305793433487435923464) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293467) (lf 7969930293024530235454) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 7527046286976412385308) (lf 6375858207) (lf 6375858207)) (node (lf 1581216) (lf 1080987063388242016) (lf 1581216) (lf 1581216)) (node (lf 1585320401457250336) (lf 7969876222341210996748) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 7084369465202851627036) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021443) (lf 1103496267042521096) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 8191102047635353419796) (lf 1892579) (lf 1892579))) (node (node (lf 95118293049477) (lf 774704900767711243) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438613270563) (lf 8486367059599694495788) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724082829) (lf 134705744969760) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080995317645164718) (lf 7453367395972985421850) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46731190509573) (lf 98965107015732) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550856883) (lf 1035926877187637300) (lf 12550856883) (lf 12550856883)) (node (lf 5704933395) (lf 1103503968455868496) (lf 5704933395) (lf 5704933395)) (node (lf 16376496348) (lf 8191264187117543702566) (lf 16376496348) (lf 16376496348))) (node (node (lf 120407060603027) (lf 1117004867103031372) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094124077) (lf 954868680830386240) (lf 4094124077) (lf 4094124077)) (node (lf 1558297154224275530) (lf 6124985642184786214924) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 1044953874362466378) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 8043645193033766928412) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 1103490769752735756) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108608643271) (lf 5903651740395191353366) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187979) (lf 1008892084880637963) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 9150620983040286703660) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1103489671985922086) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 7453340377673756033056) (lf 974899) (lf 974899))) (node (node (lf 14295670933) (lf 918834388602028086) (lf 14295670933) (lf 14295670933)) (node (lf 134152566751380) (lf 864791190724673590) (lf 134152566751380) (lf 134152566751380)) (node (lf 12544308436063486623764) (lf 6272568599774962565128) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 8781559999676346351658) (lf 3178761) (lf 3178761))) (node (node (lf 10477894764999764770828) (lf 1117012563684425818) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 96111964126363120197550110) (lf 8855392030659290234956) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853149) (lf 6272586616372495335436) (lf 14832853149) (lf 14832853149)) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 9150566931048665137180) (lf 11611185315) (lf 11611185315)) (node (lf 1477229061658427460) (lf 134705744871444) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 136355549880550) (lf 7674701301061115166742) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1140957193) (lf 918828887084204043) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 837768493448773684) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 134703462531120) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 7969759141945038684196) (lf 2007157) (lf 2007157))) (node (node (lf 1302679) (lf 1116992772475125814) (lf 1302679) (lf 1302679)) (node (lf 855784546461073558) (lf 9150566945342316298294) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16577667271) (lf 7453232278088559411208) (lf 16577667271) (lf 16577667271)) (node (lf 3195157) (lf 127557845057584) (lf 3195157) (lf 3195157))) (node (node (lf 990878240020267148) (lf 136348502524004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592305) (lf 8486511196778003169364) (lf 4362592305) (lf 4362592305)) (node (lf 15101321423) (lf 1044928581433901068) (lf 15101321423) (lf 15101321423)) (lf 3350935))) (node (node (node (lf 352267) (lf 3375485) (lf 352267) (lf 352267)) (node (lf 12282355879) (lf 8486313016404165951532) (lf 12282355879) (lf 12282355879)) (node (lf 13893198019) (lf 134700509560858) (lf 13893198019) (lf 13893198019)) (node (lf 16175177933) (lf 7453205266386399789082) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 819754091852234763) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8486421107193269551156) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573325) (lf 1103492972534120516) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040055) (lf 7969903257133114802212) (lf 2040055) (lf 2040055))) (node (node (lf 118757994446996) (lf 105559827677195) (lf 118757994446996) (lf 118757994446996)) (node (lf 32439015923739) (lf 9150503897146556252218) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 8191237149027105013768) (lf 8120901717) (lf 8120901717)) (node (lf 3522845) (lf 7969885260326791331908) (lf 3522845) (lf 3522845))) (node (node (lf 14966595743) (lf 774704904525938716) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 1117019159478976612) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212065) (lf 1044946173620207628) (lf 123710025212065) (lf 123710025212065)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p39633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b42b8515b820a456a0a8c79710561dac0a8516581de130c05e47578eae02f28b1c4d701b5458626c80daa197432c049515f8102055a8aec07f02ad456e1aa814ca2b3449410b50a5a14a02f28abc2e720cd1fae3f587fd90fa1ff28aac34f02ad454e2c58616a2a308c41fa514983de01f48a4514f8692419a8a6c00700e5452e1aa907ca29304148a3c35502ad451615380130325450e01e80928eb71d6c05e5141868a055a89fc751017941a6834827290cf220c43386c6a27b039c83e513b80c20104039513986fa0efa89bd0ef0f5d44d607282e120f944ce1f18306a26304dc0f0507d80c242dc415879704e2004c003907ca16f01843a3876b216d1ece3d99066a14b429413b512f90561e8a3f9c7df0fe5432e86580bca25b1d4c05e50f1a1e2084a895d0ef0e9944a6082814c854301fc150512791221f3e44187cea24b42a43c2512390a21e82890c2a3223f023c88ec7a310561d3a88dc22503b5204611886168e6f1cdc4085119841e0fca866d0cd0aed445e1d783f2a22b059c1f951138a2e17d2410c883104121ce43a88728eb31d6405e481591062052888c39d061e0e0a887c4e50aed40363cd900d0601443613f8360a217141435a510984060f62883d10307ed441618a83bd0705440e07990a2a07b0e0c3e6d03d0f992236447888d2089440626d80daa1ff139c2f350fd81e2431a82fc0c30192417a87dc87b0f3543e63008572a1ef082c06d50f587b60c1a879c86d0f2543c63c290ef90da1d0a849c0652125053e031814ea1db223c3e650eb81ae0f62858c79d21620c12874c87d0e95439e83183049f931b1c38b8fc910c943968708728a1c71b8482290e18e2e3f24446473d90761cf44468728a1bf3ed441d50dd9ff618b2442c8850e2d436e07a90d980ae029a86bc07f00ca08f485f82a30f22435643e879ca14b42943c950d384560fda868c065217d433e2118ffca19b05bc2b650cb8ea221ec3a450c981c60b1418250c78106013c0534737817a1cdc3ad50c58eaa02f23f6c86d0fd9430e2f3856ca1830b3c13650bf847a09ca3d9c7b30f2942f61ff8440a17700f485cc0df20c1055e03181568e6302f43aa87310ece05560318154a16f01cc002814ca16b023c18090b38e9642c643e87aca15f07d483850ad811242ae26a80daa15321b43b350a781d60fac83250a590da1d523d9d00702991cd639a87b2a147020c0e9905ea143018c19a8371029a1f0c84fc87b0ec542160319084a13b018c02080e520c301cc05e90610e7d055e05e87550e621d9c0ab509b90a21dd284cc22507ed425e1ec81fd07ed41e683c878ea12b07b40a65093807e01ca848c3eb0601423e43d878ea11b21f43b847e990f61fa2845c07f05be0fac843c0eb210d422603283eb04e2084c3c7887b0f01421e10980bd20c21e020d5c085035542160829083817a1d54840c7310ece053a83fc76910a21e5283ec14d00e641ee3b1907990f61cfa83bc87d0ebd41d60759064a0e71bdc80c507180c60532837c3350092096a836c7350f2d41ae17c8364a0d31e5c05e87350eb106be04281aea0cf08f413841af821e06ba832c30120c702f43d5906190f61d4282fc055014d4176061905b818a0f6242ec6a70e771cec42e50598de21c9c7dbcfb70e15415e2e885f2a0ab02140d743d38af21c2a1e8c3d301aa0f42829c23107ed40562c084fb202941462c98710a09f1bac38f504d80ee060a825c16106c94126379870aa08f063c0e050458de21ca2821c70b0dc21ce443847b791061eda814c6ed2051410607d8234a07f083c1fb503d8e7a21fe43f8716a07740dc2f95029862e0cfa440c7170bee40a444050398bea40de41787398e72220438b50358de21c2a819c245007140be37485230b0a40ba818c6f90e5140be0a2854ca05b17cc815c8152053220c4174ff98dd6148c2c385c9027215323dcc7171ff21ee2813c6eb063204fc19f50258b7a1c7a811c6ff0b1a1c46374871090d321a4363481790ea205a810c0fb07ed207e447881ea03f21d43dc46ab8d561c7a80ec2f5056d406e33d85bd08f612c280cc7250d4a405e446888f10ad405638590138be6145e43988751061143628680c70a2d40466fb82c51e9d090e1218241072d3f8e2078fe2867b1bb419e500f8f1e403643d87aa8fb321ec3ec500b88a2361a804c06f0e0611223f7c7ef200f21443b4500586320cf2801c087072e2592800c1ff0bcd3ffe06680d300713ff637186311ff71c5c41f8ff990ea2212122c243048a1b722b7c7030ade01bc26e84489fef139c06d4ff58b8612da7f9c6d10dae15c27f8c6fd0e253fbe2e885f69fdb030406782349fd71a0c38f47158dd21c527f4c6051fcf136428a4fe581aa08d27f1c08909ba12122bac5750da615ba7f0c60b0e3d17f62fe871e9fbf15c42b787031fb93f4e04484091fa53f7626b8fdb80de101c2244fd989ae14527ebc1ff0c0a3f5626c85e69fa7126c26a84849fa31b347e7c5cb0e3d3f362cf8fcb8e2e207c7e4c88f10fd3f1e12382b69f8b21c441ec88310793f0e38b87a510be221a7e0c6cd1f7f1a0c7dec5c30e3d3eee36d86d305060d927dcc64d1f553ede4378fb5911e22327d9c117035114a6293852900713ec617f86a89f5f0c541d88fad87360e027d5c24705e60a22385c6e10e153ea627b84fb1795) (ReplayFast.packedGroup 6 0x1f47a182e102ce38943af8de901c60afc02281b722411d7e74c81671c4a040c796823d00fa3d0c170806519e6020c079816d1ae2039c01f90930e7e1d0443d887d0e5a1e3c3cd875f003242fc83382a30c3a1bec1a382b905760af47768057014e1da60d88751824a1d2e28e8fc88baf1bec7e4434d829a1da41a685d705c61d2c3a88e891b863a3c73f807b057e08f48ad475183de1d440328f6b1ac6376475a80e7007a0f8c0da8763a1e201ca3a8c07d05c63c0c6af8eb31baa0df407381b5007a0afc3b1474b8f663a3c6ec81671c4206dc7818d6301ce01940f7807d007e0b8c849873f0e821d0c43d887d10da1d443a587af017a024486c917d060d436624384bd0d4213b48c28f368f67059c171807f0f66383c7448d511b8608f415f82a31cbb1e7c436874322c91ece03f816705c607bc1be87b3047a397415347db9a7606dc69947b380fe375470d82bf020606dc152877503250d361a685d79d263c14793807d06fa0bb411e85d68f2f01f408181b303250d363b4814d00d60b8c1a68e8f1e06358c0f780e70f2e3ad41f1879d1c420154083816b1e720d2414987b30fb603d422e8f368fb7020c05380ab036219ec8448675046e1e923d9c08305a2097c33a87a58c4a00e23d1c4a70a211e7607381b321e2424a3cbcf0301ce019466a82e3010603cc0b3917d1c420d24849873f0e8621ec436878f0f5e09c4180823905723b7402b80a701561e4e0ea87718cf61c7a3a9c85f0f490d361718769029a1e8c1a68f6b1aa239fc07381e907c6436c707816b1d520d248a787970f1e20ac43d87890f86085c2c083748baf0a9c3cf886d0f250d361718d5f1d123acc07381ef06fa0f8c3d98e1b02d63c741a680c304123c7c2f682170f0e1dc442881b10f4243621a6c2e301ce07bc1be83e300c201fc1a682a70026001c039873f0e8621ec43687510ede1e1405e8197042e12f42cb85d70bd2179c78f434d87c6039c030807f05c61e7443e87530f5a1f6c88f80bd22660efc22e834d0d16406286dc3e303d2039c11e806500fe0b8c04190930e7e1d0c43d886d0ea21e6c3c287af017a0a8c10b821322660ae415d84f303623a1c86d8ea6a23f01843a98783017a174c10b47b383661eca3d1c07f05c61da40a6911f047a059c3d1886d0f3e0a9c1be8d511c1e459483c914e8f271e4c8a7c065229d45960739092a27312ac7f0511f81e601fc1718769029a357c744806101ce07bc1be81671c3600fc08180730e7e21ec3b7879b032606c486c4769829a1da47498f051e4e0bb403e823d06fa0a9c3ce887d0fb607bc0b6834922f644e23b4c14d0ed2447c0b68eb501d63a3c0f782e3069205a471081b31e7a422288fc2e300fe08f40b6911f1ed6370c73f82bf22b70a8c3ce887d0f5a1dda8a2d145036a06cc6d551459b9606dc70a477785c61dda88fc23d00ca0b8c7b58e7f03d203ac1f1834922ed3dae11e807f00ca0b8c1be82a70f3e21b43c9914e9cbb1e7c43687a38f260194171914e8eef03ac1f183008ed30b8c7818e8900fe07bc1be816d1d6603ac3b48dd5057e06d415287a310561d3c3bb91788ed30f8c075837d03de0b8c07887690572431c0d887b384261dc603f87870f06214443e87a10ee245123b4c2e306fa03ac1f181ef00fe0a943ce887d0f0605a410981b31c351d8e88f82a4829b1d8c0a68f0b1e863cb472e8e99020a07b41708065069e1eca0a6c14d1d263c147938e5700fa0df4176823d054e1e7c43687671ee905360a68f6b22b61da2892d1250425456e171807f047a45948ad8e42a2f3023c0028192a2cb08f403f806505c60d548b28355047a01fc03282e306fa463a8b2cdc3057e46341514f6b85c63c0c7448e511baa01fc0f7837d020a0afc15287a310561ddc0c981b5036e3acc0b98e1a829b3dac0a687699d1e39541aa8f750ed221443ca806505c609c479ec2391dba0a4479e414d85c6459472181f306aa05348bc80eb1cfd45e61aa81f3047a0194171814d1cfe0f8c8bbd18b214701fc07887850f3e084c15181b10572431a0a6c23d00fe019407890670f2e1e4c415886d0ed61e7c0a682a302020ae48518e0ea2cb08f403f82e322b70df4153879f10da1e4c03282e322f2419a7bac1ef00ca456a7b5ce891ca2018c0f78f0306fa03c41718f75036243647b5879e9eeb3944082806303de0df403f81930ee63dae436876722f244a23b1c76323063a627b1c0e700e6010c7b18083057202ac24384a71ee2203c229845d1eea3dac2ac8f72a29b00dc136480fa2ca130c2f7875110f61e04407821705fe13f23b1d1771e0a3c0c6af8e891ca245e43b150d980fe020c15382a504760ae486c8eda8ec707bc073806106fa0b8c894876310f61cfc030807f216e20ac3d1914d054d45de8bc9176a313183428a517785da46246a88e931c86039c8bb518985da019403e918906fa08f48c7c2a7231b1e7c8c5c86d0f26419a8c4cf2705da07bc72a913d1ac5461e2f391238a5616d23bad1230ee9461607d85108fbb20ac3ee51839e163d0c6b88e5d05c2039c8c0c1ed22ff0d3c83e517d87be3c9a8bdc3df07c23ae28bcc349069639428bbc1f320f920063ef8800a2eb21ec3b7517380f6038c1628047011d45c6080814ca2df00d400f8434a2db05dc2b850a1820242828b5c1fb01b545a60b48572a2cf)) (q (ReplayFast.packedGroup 6 0x101c21a47a39e3603d43d1509384760104817476f817a1dba6eacdd5036a0fac15f82df00fe222c0038520a01719f416b4f1f808e08ec047911d05451dbe75980eb07d639443b7479b8f3602aa728c07f057608ec29040bd817a375407182bf05be3c7c70d81b7008a222c047874d21de39440398d5e9ca3375470d804501c606dc047874d21521d84081816d024639441b48eec9e3f375407181731abe00f40b380731ca21cfc0f68105213e053a3b3c34507ad02f605e8345029a402c70d90051db63c7c07387671abd4206054913904693c7e02b8103068a03cc04181fd05be01fc78f8d5f007e01cc39f87410e8e427c83b87351dda39440b78f1d1e4642040ea80a92113170c11a508181e6330c84081b1024a14ec78884af895e1c7a205c40d08161b72257c05705a212bc055508180ae03cc66180a720d30b4438f4f2381e60f6c11283010572029a78fc34503fa01a40b68e5100c607b477690070eae12f406d82fd1e4613442628f1f1e363f5c302850f0b7a461a805c2df220605cc15c8d5f02ce039c72881ed216e3bb4897900705461d140038072854b01cc83d8eec817b02f46af80e701e605348338edb00ae0a9470d81d3015242040ba80731e3a010c22e8f11094e3c6a152cedb00ae039c0798cc3020600fc039873f0e8243ec83b908103620754112812520d239440b78f1d0a763c4415282b9015612bc38f42a585be402c15250818e8e1cd402b80f303fa330c16f80a701520ae4168830107b63ef411a5069807e039c03981030e7e427c0f6814ea0cf039c16f8041057608ec817c2a30f3e40768778072817b05340b98e1b020602f40d8816d1ca207b4112814f0eca4234806c19320170de41e8500585be0aec024825a817b330c0b98e1b009e03cc87e80a9057205b43418e51017a03bc78d878d89521c7a12dc23b066a0a8c12d878d0f3d400e87087249fe300f43b14fe9906a17ca7ecc0e3008e0b144454fc7a0da1d1c0394fb981f6143a7d9c4911f57202c4064f718a36108429e4f6b8b323f227b1d0f31e153d0e28a91390a210d9e0b48e2103663cf4796435f86be1b541b3480f81de203a796c0eb2111148616f8520911f008c8a6488b80f642d2444c07b2195221e032906891070194852487d83ce42722b7c56f0ae121ee171913290eb0bb48a4486d899242f2435c085200521a60f3917090cb079c89a485f80f6450a42ac2e721ad214e22e900a80e70184039462f8dc618ba0c9c07d032509c60328270812701ec04942a380fe0a8a0cac07d0329065e03e8196811f01ec047446b810211aa220c067088109d6032827484f3019413c427380ca09ca13bc06504ed054e031815288d30204234446d810211b2237c08108dd024603d809090a313e424843398dce0ce22a1c6e50a85150637285408a7f1b9429f42a780fe0a9a238c08108e114f6372853c854b01fc15246318dc618c2315c6e30c5518b6371862c909f21d4434484b90ea212a3e0c8750f8120fe43a883e900b220c402477b91061dea3e3c86d0f8d1e36436878c8ec321b43b0483790f644fa396c87b0e591fee43d884e8fcb21ec3fd47e38fca1f8a3ebc7e50fad1efe3f287be8f531f943d4477f8fca1dfa41ac8371069209e41b8826903720dc40d480b906e202a3fcc8370ff11df641b877c880b217c202484d90be2132404c85f10111fde42f87f69083217c4204733911e1cca423c88f108d1f7e3ef8854905720ac42947cb90561f2a3e4c8510f911e1e42887868e5f21f4397478b90fa1e2a38bc88b0e2d203644487168fcf221c38b46c790d61b1a399c8650d8d134e40684d2880b1f9c20240198e660062397c72f00311cb639680188ec7039403087629e4301840f280e7007e06cc3b14f0b80ca455a776c10500c642523cbc1e50f2d3afe2e4902e9c4b1bfc8284de9810e40726b8c6e91fe133ce07c8fd88f6703ec7f4448581121212057c083015d02ae04180aa86831bb41a0479d80da3ee2144c06d05110ade04382b68f1f021c7e3454d8dd61532224c06f089102a604180a8814f020c05340ad810602b22a9c6eb0aa5153e375854e8a971bac2a545518dd6154219fc6ed067d0d0e37683428e1f1ba438747138dd21c4a3afc0851f6506a604281a8834f02140d341ad810a06b23aac6ed2009175e0368faa869b12ac38f40bd83fa03c40f680631e0a0b7c03f834d07b61d7c0d882270f1e0a8c152800706f2175c1e7886d01b20bf43aa87af1e4602f418284c50d42145478d478f8f3e21b42eb80490edf3b6c3b3c2911e411d7e0fe804f01e2020c66190c701523efc11a434d9e0a0b7c1a6474385fa44022ebc10503da018c3b0876702460da4894434d820a07b4031830121021eba0a6c14d069a3c2c7a18e991e5a0b8403e823d0ebe3afc07585d71bd20afc1f585208baf3d0c3af8ebf01d63a640f28f2d047a01f4170806519e6020c3d98d7107d2389402a816b1ee60fac29082b908ba3dc407a8f63014e1d0c0d8886d0f0a084a290d00d05450fa607581e5047a01f41708065020606cc3ce803f21260fa439f887b0e5a1dbc3c780190f2e065485f90670c3a14841bf85d68f67020c7a1875f1d7e03ac74c81e51e5a08f403e82e101e2013c0b48e2507d606cc109878710a21e8415182b9218e02ac3cdc5cb03b51d7e796823d1d32) (q (ReplayFast.packedGroup 6 0x1e143c490f30e6a434418386330d121a8464c8d8c895f062405e8c971da2013c0788c5902d20ae415d8e4b21fa02ac09b84ae9da33c4405e4ecf869e3bb264bc0f1192d3b361608f1e9d97040c3cb81231d930c3c1c04e898b8e153205ece89017a3c0a758c0f505ce08f4032803b00863d2c25380ab05720a8c42a90d50c6644b47ee843d1ea1355601f80e503ca01f417390a500e60f6c39f8d55018a1e3200cd0070031397626b850e9c8f03cc7a14e3b8d5e1c7a6aac0e905ce0194039873f0f1a20dc0688d549c631cfc3a28747106e1e343c3873507b642f270ac4530ab238c26eac4070861372e01b84329af3037403282df00fe1e0430e84ed106d12be33d84ae9abf1ba438f4d55898635541058f569aab12f42628cad81b60bf47ad4c9985fa1a7a64bc189017a08f4107804f192e0ae43c94c5981d608f462c4c9781d6316603f83eb0a411f6e25e8e350986131471c8e3b04163aca30ec0c3018a0b7c3c487810e6a43d43c644af8cea189c13642d1857202aa0c4c0bd047a0b7c16880e7095e062430e8dca8f1b08f484790fb0ed309c4153834506f20f3a3a8c0e722ca01cc01e8daa831312bc16880e7017a08f416f818902ce36e430ec2bf007a40ba0c4c4af05a2039c05e823d00ca0b7c03f8f110ed20af415f8c411b56040c01f91650e7e1d04877908f21f61cb483b827121a20a9c30e8351068e062431983f9097a10fc2248df8831343140c487508ed308f416f8855054618cc3cf90ef0ed112be25782d1017a05343c68f111c8e1f6c07a8ecb02d6117476647db9e22391c8338eb100ae020c0b58ecd0fb60ae405381d720ce3ac402b80831e22391c3ed82b90156326422e834d1d951f6e103806b01ce08f403282df00fe21541518ed3225e35e43ac81f108aa3b3c2b38ec88eeb064c3ba82a68f1b12bc16890671d62015c64b80bd047a019416f807f029a38540819165007e1cfc3a0908f21f61cb483b827121a20a8c153861d068a1bec15c82bd06fe1e343a847938f36029a3c6c3790362417405344af85a202f4257814c8e97091413644af81e607f407384af00ae1d2c88181d302ce05d415c90b507b63c446388e75210211743ed474b895e015c079823d05be1d2c3c8906d21aa1d1c15191650f260ae40558f11094e382471a816f0f191d2e257805701e608f403282df00fe09c486886fb0c663c441a387690e7e1d0487d907705460ae415e80a7015606c40ea8c59020600fc091872d024a1b9c3a54c5998b238240b78e3708ba0d3471a4769a2ca1da40b78e088ed345943c98e3708ba115471a8fdd1c6112be833823d00ca0b7c03f8f111c9605bc0b38eff095e385c15c82bd0206459401f873f0e821cb4847907704e2434437d83470c3a1da402c845b1de91da665680f30ed2029a3c9c0e722ca01cc0218e2a8e9718743a5478d88ba38da257c0e7047a0b7c84982a31cba385a168c0bd095e038c1688dcb1a6605b46dc42d1895e02f41688d551baa3c448028e4702d23852168c0ef01ba02f43c98c1d1b12357c02b82d10572029c05581d506990b460a680bd0f26357c02b80ef1b1230740fe80b101ba08f416f82a30f3e1e8486a90f321361eb413883451e22351c0b38d3b02060b4418183db210206c480642d181de36240fe80b101ba1a8416881b1044e08940c98379079e036417e8513095619ca168c057183a029c05482d10f19357e6af8ed11a75357e8028d568f2705cc02780ef01ba02f43c9816d0fb63c540ea8d5f05a212ac0554d5f9e22357a78ac16d0fb6013c05484a91e223c523edcf111ce51e4e0b68f111c964014704474f8cfa0b52257c0bd047a0b7c25787db1b96355415f82a3225e1d3c3c98dcb228a41a470a47db847a0b7c8588d33057e0a8c3cf912f21521d3c3ed81671a8e431e0f68105029d1f6e69987db20d234ea85fc7e30e2d42c60b990b0a16f1e543e48370a16305b46dc82bf216136e67888db8a16308f416f82a3225e1d3c7888e091b7201140db808e9b9f01fc7288521057e373a834c045011d12be05e84af20d235543c9c1690f2541a60b98ed182ce3c446a344af895e3b446aa4ed385be42c41514ed19c2a40146eaceb105223b426bcc4bd0d12036c17e8ed28f273c4472344af817a05340798dd5183a34ec08190051aae015c25782b9014e1e4c05544afa00a355c60e80f3047a0b7c03f82a30a421e7c1ed876121e609c41b4906903620754091804b095e35e2834c057183a03cc0fe8235014e02a42e190689cef0bf41eb4dd5817a375415d816d1e22392c1488e769e373fec31741118066044419f826c9e2b31c41a68e729e230d3c76dcf0b20fe3bb2759c2fd01b5386e17e83ce9bab02f411e82df05461e7c8798271069e37548028e1b02da0a447254e1b82da39da6eac16d1c11357e638871e8f47427c776476f86f20f6c1e740bd817a3acc075876f1abe375407581e507d6394476d8057214a386c85a82b9216e010c78887a30362029c07a8f151e3542f610b84f3060d1e8e1f5806101d60b7c8458213097a1e2439a83070d42015c78a87a2a16f018407582df00fe01cc3b1873f0e8a1d1c0d888370f0e1cd40538217060e03d42798f1aa16b0b7c03f83010a421ebc003901ca14b07940d9803f0ec53c7607a84a701553c5622e84531e3a3c5484ec547212b) (ReplayFast.packedGroup 6 0x3b34168cee505223d62163c20700d20b9c032808301e20b1c7a882d1106e1e0410a85670bda3d5a168c207097a036c17e8f5b031313440c442c7847a0b9c032825d0eb220dc443906d0f0218dc78582131eb60d141ed8e1a84bb12f42678cac83af08540488193a1d21e0a0c6c0bb1e4e3c147498f1102da395a0c4c5671ead048e02483350245049e2a380bd881610d205dc0bd03123a3c0a680bb1d6a07941f581271ac606346ec803d036a1d8a0c6c2e101d607941f591811caa3c8471081931e6e12bc0c6419388ba05ac79c418d81d603d40c681b104261d8c3c480430e6a3cc418084a705a1063607a80a701520ae425383011e621ebc021901c824f3ad474783af024e3a3c75a80eb05c20fac0c68ecf1caa07940da82130f0a1d843c190e9211a019403e8781106e1e2439a830706020b1c0da816902e2388479c8103008a3b2c04881250fa613b429d88090921049e17083eb031a3b3c72a81e506ce3764078808305c20fac0c68ecf1caa081c03481e501d601f46698065075e0d1c0b48e21020606cc10987850f061e243c090f3211a1cd441b8797060212f41cf838101b61f4c17e87531e7e0b2c0248126831b0794075876b213e1cd43c0830104260ae40d881b521fa376205dc0bd03123a3c17080bb01ce06346b140bb829a02f40c48e8f05c2075c6b191811caa02ec6ec819303e23cec0b78f391ac6159c22a8f34832b139c64c41939ac600f4039874120ee43a439f917505c2460472a807d00ca0ebc41b816f02ce3ce47108103036e06540c98123024a024428d839d065e14ec1c087d30faa202441384910986167a05dc189017a0b8474781d71ac6460472a806b029a07f404180f3095e10fc05d81f11e76134c79f81671c42459439f87470ff61cd479180f319aa0b8412e86910d463cdc7eb84d90c0a42042df918684bb18dc21e4127868e0d443c5907700ca08e419a825d04e61cbc093861b083e18dc28e84050d8d134e17e8ff6895f01f4032803b00aa015c02c80731c423b747988741020608e419a90770f161cbc093841f04b910fe079808305c2460472a806b03fa01f403281671c42459439f8837097a036c17e8f3f09a2133c79d843d8ace3cd21f4c61f0ca90d3683f8276857b19e433a41d7817a062474782e1031b075c15e81ed03190af60b98e2102060af479e8270857b1e5480390710319075e1a7818d82da39520c4c0bd047a0b840c682bf05461e7c87990ef01c6022c03f81890a423c2c1f5834f1cfe390c0b3875102da35420c4c0bd047a0b840c682bf05461e843c380e3031207940da83eb0425063605e818d1b8608f403f814d057a083c07583eb1ca2148474382b900ae0fa40f38e43087a354425781d701ea10fc75341d7990e029c05581d7087e0d34753443f82d610fa257c3e903c608f4075807f07d6148415c8e511d0e0b8470791650e7e423c87d8f0b054e0d141bc905b00ae083c3c9443d82d201fc29082b921fa3944743805701e21e6a1f4c0eb07d639447438057047a01fc29082b907d235442578e0f087a031406180f51d4e316422e80731d52010c2298e9f213a3a8a257c0eb05c2019401f91650ec61cfc3a28747036220dc3c38735014e085c18380f509e63a9a1f4c23d01d601fc1f585210572020c170806500d203c487e90a3036243cc8458f2d0426434425e834f0f12390c39a8207060e036c34482fd1d550af605e818d1b8608f41708e7f057a440c15c81670546390c3cf834f1ec50af60c68dc31cfe02f415e8d5120ce3a1c02b80f3047a0b8470791650e7e423c87d8f0b05460d3c15c8e43014e02ac1f48ea702de10fe22e8ea887d30754643834c857b05cc70782bd02020d3c7858795200e054a15ec16d1c85063605e814d031212bc11e80eb00fe0fac29082b91b9e31040f28db9040e187469983e91b5613c40b58dfd08ba37ec0c680431be6016c62184551bfe37e47ee90950c8a151409f874a831b03ac0f2845d047a01fc29082bd05c20194039873f0e821d143a3908f21f620dc3c3873521a20a9c10b8307031a17b4344872f0e7210fc269461d9b72081c0f2820f09e205a48a244f181d60fac10782e100ca422c10987850f121e04879873521a20c1c3448e0105fa0fdc3c644af831202f40a684af0c3a020c0f280eb047a01fc3ed80551e220fac29082b9087a030406280c3018e03d4278845d18b2203c039804308a634ec0b58f9d0ace3e4269dce691cda427473a44f19ce6041c278816b1f3113c668b90671dfa03ac2788073008611547c18f8f080e402484a80390a8a0912278c23d05c21cfc84790fb1e160a9c1a2837907b110f61f5805501d60b8403280a7015606c40eb908b04261d8c25e87850f12010c879873521a20c1c21e863309e234ec25384ab19fe1c7a69dcf831fb63e3a62cc0eb00fe0b840328e308fb7419c0f280eb047a01fc03283eb1e223c842908e091c2e0ae403580570fb603d471a845d1c6e203c70a8e38901f08f4075807f0a420b84032880f0bde35e410b47db87d6020c05380ab0362422c3b187db0086129c715461d81d60fac7288d5700ae08f403f8521057207941708f111a8e31640d881b3014e34ec06380f51b1205ac6c585f1042e1e1430e90f30d421a8c8688d8d0c66326264bd0b71e1531661f580eb05c201948458213097a)))) (q (q (ReplayFast.packedGroup 6 0x203c2a04c839c1e1c844dc81bf1392046c2e2871f0dd626ac2bf8e22930b1c844dc811b0dc201f4040807b10fe203440f877d0fde071471589aa8e43383c29581bf139216e408d87210e3e227672389690b72227403c807d00f61bb449383a307560ea44c288c511e633540d08c830b6230bc1e283c30bb6026406d4e478b720e744938e438dda1c7a71cc2b1072d1c86370880d0efa16e4370807d00f621fc0e290ed118a1c844b48cd50342438c2e785b09c1f046c370807d010201ec70787e7101a20243be81c5118a19ec4cd89d7092e109c09c89aa9c1f06fc4e4867d11e60eb41d288c521a6261266ac3af0b7206841c988398d9e1c7a390c07d00fe0e141d783b7130a08ac1f941bf907226ac2be811b1c1e20bc40a8543083620140df8e311c4626e4370889d00f2020403d8739092a1c844cd89850b7a11ec80d867b0b5e1e843ba84b901ea081408481cd01b6069c46283c319a9383e08d81bf107226ac2be8e311c4626e4040807b0be6173c7078871100a12544cd8e378b7a11ec2d74e358b7e1dea707c8391c1e26aa718ce230a5626e241cc5231071255e41785f2907306fc08d807d00f604e4462813f124e0eac0e2877f107216042f9836b0b9e255c6c4c70702c2161c2b8477b834216c20dfc581037e26ac378870b10e21dec6c48e2b827223126c4c11b00fa01ec0e283ab1b11385e4dc8e158ba2168a6ecc07d010214642928dd8837f13a408d857d1c4626e40df8e17105d06fe08d857d1c4626e470a81be9c4701f404087ef1c43146c4118e1b902e14fa70ac11b0bde15f470d88911c29386e2748e17902a150c20d880f2036266a70ac20f0de21ca41d783e107e626120dfc57d037e17d2707c57d2069382617a83d49c031dfc38b41bf8ba226e42be86f1037e37fe438870a9b8f09942574721874e0e8c4628137124d06fe29585cf023601f403d807f0ef606fc46285bf0b6216bc0d081cd0e4230c46e386650e3d37ee0a185509bf3078425d820f09d217ea6f9c5250b5d3786366871e9bb316944dc4dcf828a0d026dcc1390a99363617f82c89b1719ec8274d89827e249a6bcc08100f613dc24a4d6780fa02042dc85c11ac726e43f789aa9aaf0e1c6aad0ed0ef1354615886709a8f21fc18790ed070d34ee15883909a67020403d85bd1336338627a849499ab0eb41d588f3124e0ac4669c319072132b6187838698b3020403d8c4189f21252436c2110385203e21389d68ff7136428580da8fdf146c2d247ed85ea0e3488447db80ca1fc43f6906d218a003c13947d38102132c41b47a5810603cc06d47a18b7a16d23cfc05901510b1e07d82c68f3707fc07d91608f2f018c43687ef20e1023e022806301c2023c434909f0e91023e0dd808e8f270b8c1f183be8f1b187c33747858b8a07823c1c04f01511dd62f187698a5616ba3b0c201021e069a3aec683097116ae2d5875e842b0d2c8384193811e064c10a475187c607a43b147438a5616e42ec85ae8e5b15740c24721821207e40e481a68357069c0d581170b5d1b1e31387a48d13171c827461d8b921c7a2a3c41308221b722a2c5c309610d461aa83508a43102c21844f189ae1122276c5230a9513ae0fe83d489a7139422444af862e0cf221fc7b9067110f6035820701b5107e8958090880b19ec33a4403869e41c2200c34f1e150dfe173823d00fe0194862875921e644bc3b443678f2a401c0aa4351820241c43b5906d1e150d1e035916a865f186c31742d181be00f403942c78c0a08d212ec5c70e3d07c61ea818d87ae0c7c1cb4189878a036a0a6c67f1f9d049610584d282471a7c081c61f0ce902ee34a80da816b02ec749807d1e4e3c141738065029a048c6b38f111cae081c05a8eb903ca03940818de1007a06d403987630e7e1d043a283db106e43a43c3878d097a024410a80c5090e17a4275850f1ea5040e1038083020603d47a98d5508ba388c0b58f548207020c07281e5040e01ac03e82e700ca040c7a8825d106e1cfc0398eb108a63d4a081c08301ca079403e82e700ca040c7a98eb1031a01cc7ad873f031220da081c45d0ac23d5205acf271e22395c11e807d05ce0194670812501ba02d407480df1ea63784041818d1eb607c47a8863710aa434415c87910f32440c86a87df1c460a9c3488103007e0dfc350872f0f66100c2008f570d521c8439d86c683e3020c0c68f5b1e4e0b9c67184d703e218cc86887990fbe1a443508e4683e33f747a5856108b63d52092c23d00fa0b9c03281f11bc200f4039873f0e8243ec874907705460b040b38ee51c46040c0db872d024a02441fc8535090e10747a5805f086107c6103806b047a0b9c032808301e60b1c0f88f5709a6159c7ad86371ea107c6079808300fa07c416884bd09a232b2168d12d106e435439f82a300e60ae401f91031c450b1e173885521a20ae483691030e8e388c12dc03f00e50636103806b0e85048e05d818d1d723c14793823d1d2601f41738065029a3c4472b82c701ba03840768de11ea6013c0b48e23020606cc1978f5105a2012412d812305721d74055872d094e0fec7a5432f9d263ae471181b302063c9c03e84d705a208f417380650092048c3ae908f0e5a43441fc863308910b1e7828e931e22395c75c81e5047a01f4173816902e2388c7aa810303661dd41bc82c71bc2) (q (ReplayFast.packedGroup 6 0x1ccc4b18e1320d222aa709c9630f9605ac7138ded02de0e840c783f3075e384a713c30b062a0c3c19f89009c270e0c3eb86e10e2d37b63e585791eb61ccc4b1894911760e8437a90428f9703247ad873312c6032c7ce87cb117625dc1ec8f5b1292203c1de80831d023724118902f1c4e06dc6f64dc99eaa384c0db8dc89d03020c0428e9b1c1a370481781bb046239f23e5c0c91f3a203c3998963019602143e583cf077622ac4a2893d031e0edc2bf8e9a87770eec1b6857f12e90eee4588087010a063c7408e911d3605b417483bb1d151f2e82987ca9c233d5c73e4d538fae44123e5c3db1f3a203c3998963010602141fb816d20ee063c75789451fee38446e28d530242047c06f837100e61f2c3a34eaf901e41dc18a818f07421b84754d03d1d4b0ebc1f84e8b819602240418079005e02147088ea91b8a354c1a4804500c2037c0398e8b0e7e0a243e988371d5e131c3268ea4a0ef22ac46088b90afa41a637a836b114e0d0c13288a120cf0e7c8214e81810602147408e10a0bb020c042851b0afa14fc740ce81037637127cec0c901960f647ce505b8a2a12da7cec16707e63e7409f8f909f3b3d6c4bb816702361b8439989631f3a22ac4a2893d0742063c28d880d0efa209c0e085a10422173c308894c9f3b22c437083a106da25d428d905b1f3a386a82dc6110b9e0ef4871497792ee2522804c02d003a1bb4375814892ef0db44bb48b186da22c2802c5d10b413d6e044808522451cce7ad9009200a40247ad86e101923fe44b180cb010602141e782251f3207640ee811b026e16fc3998945120225344a4851b073a15f470d47338dc2022404383150dea0dac489891d122e146c2be853f10261ccc30c8674a05f26842be89b4a00b4014806c22507e5402604180850e3a07740b381dea00b02240438f91026e3e3a7fbc9450afa25327cec9750afa25ea7ccc083010a171411381dc9f233e4449e836f12013e461b6836b12113e0e4bd83b112993d6e7ad8083010a3e0c112816703be1c74412895f131e0224043836912663e3e19f86d90ce93e0e7ad8083010a076409b882512be24cc1b483f7131d3d6e041808502d605bc0ec49638192032c1ec89629eb315f428d8e1b9c362212479c8f30a79258e1f889629eaf38340dd8dc09eab06cc0da8da492c7258c811896e92c7258c1b689369ea70584291854b0ae215cc2718fda849b093412786dc9ea301fc16f87589e97131c1ff84410fd611c275dc4cb07fe18dc2204e959d7606d474a4f438102132441b4f3f82760d0a79ec203071a069a79dc6f70e4d3ce60fe80da9e6f07fc06d4f358cf219ba798c4d70a213cb612082b6911b22344374f27884a3ff2791c52d0aca104c36e4f1180d63c423bdc52b0ef53c8677f80db010a0e5a78fc73b10ed3c5633b867b09093c4603785749e0b03ec0798dac9e0719341444eff810e0bd406d4efd8cf619c277ac101020a3662772c06321050a8e341809d05ad08ee16f823b05760a8a76ec6a3060d376626e8dd88e63079c3984ed184060e3417a83ce9d9b0e346f441f187aa0e2c0f84ecb87820c7c1c84eb98b9602940f04eb58d0e4062729c34b1ca53ac630d862c9d571a1c3534ea78c361a1c316863b1d47211c41d4e9f9122186c41e862c9d2720d444b4e8f88421242743c137067d36e62e48db89ceb04fc19f4e738b821c7a725c5c10a9527a629585b090a304240d341bf90a206fc2c689e89c630bd41eb4e178a4a152a6fcc6790e3d376620784489acf046c699c6e51a65358e372857b1a6723cc2a1443980ba10ca217c42f004610e24e4c2ff09f626e63f3873b0d5126ae07a80aa93371284204843091e7206c4064851837e27a4412c6ff0e21124e4048494837f06fc47989ab092615e440781bf11e626ac249857913ae26e403e80810b8e17044cd89c91c2a2094291880910a127962e885f493af16ec292854c91e715fc249c493118b21c481a489d88f61d0a428c08100f6153c20d84968927124c33c88210dc201f404088511392359c39c871f0d9a1bac44e8d6290a3124c33c8851104206fc370807d01021ce470a89b91c9623cc462871e92d30684493c319072d231603e807f0dda249c1d5839d118a25a415881a118f92146410880500fa020442844939042201403e80810926359c4e488519a66385a249c9d713ca2084402883d037e1bc4384808100f6124c4e48df9135637642a8854d083615e4428862b0e16266c30c88770cf61cec32f84fb0d4a1a1433784a10936380a6fcc9d7104220140df86f10dc201f4040857d0fde1ce462c870b1372392c4cd887908f623cc33d88351cda106c80d8df909d223142f985fb0b9e06f471885ae9cdb205441e862b1cd31b0429e449393ae279440281bf010201ec734899b092626ac213849689272084402808100f637642a8841b09ee124a734c821037e39a44d58dd90b061532734c82100fa02043f789b908f60204410807d0fde1d0c4dc4e578a4a15426c6c07b00fe363272ac319068137e60528df89c970ea41cf892712d2391e18c833e9c5706840ef4e2382c2383e383857699ab0c5c3904c838e0e0d8a4c2c5230a9d208e7e182ca901f148c2a647218e0e05841b141bf8e4226e40df89c90236383c4c28c83118a0eac49386ed0e3e170c2e08d67133626ac411851b102e) (ReplayFast.packedGroup 6 0xafc7a6489b884e3ff2434c4f70d491cce30d86e31f911bf637e870e88cf13ec3e6438789ea17ca14fc0191b9104762ca8710816b1624412401986ae0224450873311da02d4455894d070e00643a189488033251444d839f0dc2020c03c8087010a063c38b887f0efe207c3f788bb128202342338dbf1b6e07140e1829f023e047400c88689177170c459459d8b86314a1c3c3b312921704375839f0dc21c5c3bf859d12021c7c1c3839f0cf6254c8678940870f063c1cf8253067a0d0c185811b070e0b040e2459d8dc20e7c38b87bf061e1644118817f0236254c1dac259067102d6450873306ae23b405a859d07661b841b588bb136a0ed448b48bb862a0e7c0c78ea88b3b0d5c460836b114e0ed62c88231027e05fa05ac8a10e660d5c47680b50b3a3a341b5891d0dda0ed43b88994876b26941cf86e1138a20344058487011a109c1da84990cf213dc4e643b5862a1bd41cf86e1019602240418087005e021433986750d0a1b5c30c861f0b6a2644144808d1b7a21fc0c783b511733ed439348b38112020c018801d1175167604480830062007445c859d116622ee33d8e268b3b0e7c3708885107e203440d88c3084e0dac4538ffd0c56094c36083430236150205ac8a10e660d5c47688f10b8616e438e83150dea0e7c37080b50112021c45c8963117502d618a839f0dea1b8406580890106021c01780850cea186430f8289016a264404688851f9236f441f859d134226dc4c9c4270c5526464c88fc90a36264a6decdb7069e36f2478c71d062a1bd41cf86e10112021c4d288f10b7a26d44b1c51b0cea18647e448f1934a0e7c4ca836b123a1c7404480870cea271436c8427067a094c7fe48ed98722534478896291a7206c29e47339142234c47687329b8b172c25b49638106021411281dd03b216fc08d813706d6258a399c5e9073e1b840418085115623c47fb8945101a206c11281dd03b216fc08d873291e3020c04285c9044a0772469c8a111a623c44a283b31292063c2c086eb010602142c38dc5011a25042e3877091e32284476c6e1073e1ce443885810dea1c2a474c6750cee19e434f48e58d0a1c9a469c8a10afa234c40d88e50d7a1bd429e842512a523962be906691c31a4c35948d3873e1b8440648a191a63a044728e8b11420dac4678e8d11da0e842be8e6911c223a437088f1101a206c748c4250a7939a6370880d110a206c41f8e9102360d0c12988f1084e39a43174e918a86109c4784e8d8196032411883f387b20fca474c089010a146428d87a111d13a2e041808506d6233c112813703b13a0674088d29d0704e40ef4e819d020dac2918587119e04fc2a64e81876623a437085c9114239fe1d08d53831e354c38b4c538cfe314a713c4350971384e04180871c2130e604180851871383608d81de9a9f04846274c818b82160c4074c7b8e2e1dfc0e24c538112020c28284b69873171411581dc92c70e7c370891d12263d6448b47c18a3614fa399c53f0a3625221d9c089010a16ec1d943bb8f7e20721d9c5250b690d5e64080cb0192258c39983b318f60f6481188cb12be0e8418a8c3907061f443e09115010a257c0a583bb1c1a05bc0b68e9b1a9e314c37c835698a7020c0428dc101be01140438e8d019a00c4173823d00e61cfc84782730c6611542248e96987330e41d08c5312bd37b637c90e4990331ec1d9873312c6032406583cf1b92408c4658c3911960e8418a8c810fae0e0c629c18f137e43846294c8187421c5a629c089010a14ac2db85cf206130e604180850dca1b9c61c8c81136624cc0db813f18a53726811895e98f70ecc4b18c7b0b1a372263dc963076637b23e6c7e70e761a921c3c087010a0e1c63d87cc9c231a0416b4e0b90ba1f9a6f6c8251b930ef44af49778fce210431543b387660ebc1f8896307660ef41db893c876b0ef44a443b387661ccc4b183b511561bd437089769b7703340658089010e048c33949778e3a0224043897711420e7c3398d4b8d0a25ee870872692ef1c74458c083010e0b5a1dac3b50766258c06480cb07b2445438e88b107421b8404480850776083c1188e27101a1ce438b883511221f5c1c1818f12ee0dac48b852b0b6e173c8224977811202144a689490a5616dc2dd85cf1fee17d2458c089010e0fcc0b38f8e891b099416c43b592c6032406583cf076a1ccc4558f9107421b8405f8089101a1c5c3eb848d07760cfc11a830b0e860e0c0c78976891b209c40d89630766032406583cf076a1ccc455893d1f22022404180850236059c0b5813f128a22c43a185c312ee25040c7851b0fde12346e048b19fee25341088ec0876b1ccc45880c901960f3c1d9873312c6022404283a1076a25dc29585b70f97173c87143bb810602146e48e10876b0e8418a8089010602140c78dc11d320e0c3e8881706da3e441da858b0b82170c1dd897512e2046c28d848d891a15021dac083010a370406480bf046a25ec73e81bb1c1a05ac09f905d12e90ece39989630192032c04180850f96162c0b5816f1bda384c1e783b3076a22c40c78e10876b0214455893d129a063c1088e7c8767384c6f687cb02de05c40b585870b16157439989630112020c03c80851f063a04455889b128a24f40c7821107660ed47058dbb1cfe3a0c6a5811f099242e2740c3bd12c5384e3e5816b0af2))) (q (ReplayFast.packedGroup 6 0x1e9c20d842711ce238c2c891be91d7236c3738fc28597236c373867d1f860b2a46dc67d1219124e0df88eb09250b2e03d807f11b60b2c4bf449387a61b9c040807b0cfa24343f388ef092524361d183a911b523be27b83d291d706fc1e988eb0f4e31644018809103e23bc48d867d121a1c743bd490d93860ea448649c380fa020470a88e6923719f448d492b8dce0e743f3491b921a0e741d488d4921b1b9c3f348ef8dce1f9c44fc3ab075219f444f48eb8e3a237e2c588cd84621842452c3a90597096416548638cfa23ba403c57907a61b9c040807b084e125c4038809107e205c2a1853d134a0cdc3f347a787a6020403d807f0cfa23ac4e182c98752096416582c90f4d0f4e1e9867b1331218618f836087a70f4c33e867b11bd0f4e373807b00fe09641d48822837f06fc33d890c837f19f44668679125606fc4908423010201ec27b8495100e20fc40586e30c620b0c40641bf837e19e449542c99016108c24b41bf8cf6243449084230cfa233403d807f10c60b241d688a5074a241c33d890d12421c740408497100e202c439883f10c218ac35486bb0c3613a427c81bf12361bf4115893107a6185a431c67b121a1ea443184f70d51470e30d8c528dfb196c37e51c1884618c28dfc5251c9546f61a791b29f8f1b6432a4f159e2a19c2058c34f020200fc8de9071017202c47e38276a37b00fc3b5900720da1d1413b80b300e546ee36d8364a3730c641c951b781ea02b28dac2bb0eed46ce11c8270a363139c8d7c20b0bcd46b602d8148a3570eac1d68a82a29324cc4f188cb133e04842138c54a1e317042a650b988a64522429d0b91b26214c6ca50b9a1e242e28d4c7070ace0d92892cbe9084e2f4a082c105036a038489251a784720bb4138478381e21e0a8d2c5250b6121461028850a347188c01c4fb78de23edc39251a18afa410a8cfc64109a507260e4875ea33b0394039512583ce0f848928214a337137c2d685e6a33319ec31284790cdd465e2e290d6a32b00fc0738072a3271c0c3285191840e0f5a8c7c23f0511463615882d4a31701640534e8d8c6e3a328c2c5cb03c1460e2e38550a303146c29e41d7905e17ea022c04503ad45f63c88272a2f740dc2fd51798b5a06a28bbc6cd0d9215da8bac6070e3d45c60f380eb1dc945ae1a28ed0a2b7083c2fd515780d601bc2ba80d3019e275c2f3514f83ea053a8a6c35f129545267c084591f2945160f990a2a113033c06085cb2111450e2de84b6a27f01fc11e872e83af06ec0eb51398b8e148c2a8513580f60b84071875a9a93112c6a4473786aa2192049c2c5012513f639b84fca2671a1c31c51298da215da890c68707723cea88fc6db0daa15da88ec0e705c220dc772873f000a01ca88acf8108b63e5a884c44f08aa3e3287acd0d08b233f2878c45508a63e8a870c23d110d434617390d09ea71c1c7a950db858a439a86ccd87089a360200ac0150881435e340871ea19700ac00d90bd8dd610d285ccf9508ba3e5a85bc6d70da215ca85ac6ed1f9d42c63fc8878a14b1ff43c850a385da452a84ec7031fd1426e2e3880ea127366c0f38d96a117004422050858de21c92841c47b0cdd420634180a5097541de015801b0cfe10ca3f5c3ff1d761fac2345069876e4112833c3ff08d141760f69084a09f0964318503d8c3618aa69cc5bd1c8534de0378d3708a611647144d3780de01a469c844b1a6d40be015801b08693fde37f870e9fdb060c0c081371fd93fae037806d00d2114422e8d5c9fd301bc03585230ae505460a882789f3b034c060850f204a3e4606980c10a2a19fc2874f1980de01b40358e71069e3c627c7c7291fd2225a7c1c7010e1d3d662df871e9eaf01b4035831706c93d564db89568f2707a43c94eaf87be0c1a754c2e1110d3a6e18f83929d3316fc0f04e9784723a3617782729d173ffc2244e838c3e19da740c4a108121212734c06303ea1d62713c0f30396029a20bc52d082e1b726e4c5bd08e61dd26e0c6ed1fd536f608490549b6f148c38386dc9b170584383852b0b5e37642bb4c53884618aa4e6c1fd1dfd26de2bd89b5884a39b24d2c6c10a7218ba4a9c3ad12a5268638e81dd03b60154055499188f612e24b2c61b0c5612444b1c80b1085254e046894d8fce202424c49498ba2167a4a2c683014a0b5a4a0c59113ad24de02c80ae82070224043810291f720fc42d48ed9ff63ac2456c083010e09941694019803224dc46b902312de1b8437a836b1206259c47d89650afe1c2c43888ed11e222b448bc3ad208523ee09f8e7506861b6c12988f1115a0eb48218ffd0af2106c2a748f18106021411281d891db04dc45688b3875a1ce2450c343053f05cc1fb4019914202d44508c39053e006447d88cb11da170c33d904f116523b61ab80cb0192020c042899f011a23c447689be91e3278c4cf80cb0192020c018801d076626cc21b83d9084e0ef46f348a18032408c14f88a111560ecc4df88fb0106021447888cb0b923a0a478c99f06ae032c0648083010a0234476c18f1b6e0d2c1ec8dc09157171c6c548a18032408c47d839f053e0c544d986e5114222ac04480870cf619d430c861f1f921bec4f548c39266048446548ab8112021428c851b0f4226fa450c019204623ec4cf89b313a6033405f80830062007404384310a1e13d42108f331bea) (q (ReplayFast.packedGroup 6 0x4b8e2dd852525c54ba61b58b48a5cf0da4546486d811a20343be886ca5cb1c0c36e427d84fa188c12848c58dc22312959c6e125654b8e2a589d725c3102421c52df85064ac296ec5bb0a4a017c02d8550a5b747ec82252d98d021ad2809d01320690e6618f839891a7234c42152d7a51e27bc1d28a0aa5ab0e8c1d583a913e94b4e1d4880ca5a30ea412c8ffca59f109c4794e918af63a42966c40923bd4b2e28d88f2a5930dac54552c7884e39b2430c3c10506218288dc11b030e446a962c707082d4b0e07980a6a5831b243658650a543170c950418d835206341ca52bf8fce2214420901f06721b0c316526fa4de210a95ec36f14554aee2be8b18a57316045ee52b787820fc295ac58115514ace2c088c4a5630c7c957c70506c923ce37288f2a55b0ea4462520fa41e0ce2955c70702c215c2954c4250a854a9e04581c6a54b141430952a386de2a1a94ac70125294a86282860ea4f71b9493d529f82c24a76141929b8e0e0d9294cc057015d499e9338884a52f0dbc52145a38b7e168a94ac65d0e1d4a4e1b78a96a523023424b528f875a0e9c539528d87460ea454c528b8752096444d528987520dac4f852878f7e0ce2942c30d06714a0e18f83c107252186382886090470234411528180ae02a292dc36f15ed48de9138b0d24b62e92913d237244d49fe42188450f7e206c93cd279067149f61b48b66a4f715fc46252798d8a150293bc57d0dca231293ac0f5015149ce31592719f8a40d2937c81b0a8549b61b48b4ea4d70a6c3c182daa4d30dbc5cc51db89aa476a933c83f18a5259627a8964a4cb0dac51052639d4a1c9a5cbc36f172d498636d8392a4bf16fc0d08de10b6149761b78b5aa4b70da45ad525986d22d7a0c6c1a90319495e18f83cd0721495637886f717fd494e2e890e4a4a30e4410181a8a49f028c16b524d8e06195a925c2530671492684091caa48f035c1eb45178bea145c3854dfb8b8e10b46fd524586d62daa8ebc6e10dc62c8a73bce7723ae490e4c5836b1271490637086e7125d48fe0af8574a47b059c0ba857496f30e745bc523b84060f524abc82112ad48e61d1839d16f548de1b7923586d62ce2840c36f21012cee1b58b3aa4670e8c43f523182ce15d2917c52d007148b62a1853d066a2692915c36d15e148a637c83b90e4d489e574836d1591471e8e38aeea41348245764acb86da2b2a912c21901b5488e381856c8b131624910c6ff0ad9487e2128540a43b206c421521b942e0e9c57852198dae1b442b652178d0e416290ac2012427043c0d4521186de2e82907c6c50a7d48361b48b70a41703ec28a520986da2b32903c3ab0746291a902ca1b074e2bd2901c58b0ad9480628d91d10a7d47fe8f09034a3fb0dbc5d951fb875e061c1c951f98c3625da8fbc4fb22f547d62268638a3e7216435251f18dee1a1c39251ef82f20fda8f6c21111010d8e1e68362a3d7146c4a451e980720c9c8f3c52f0db947962bc8574a3c714bc0b18e0ea3c310947368870a3bf017c21a51dd85221ae28edc4e10d69351e3738d46a3b315f42a151d786de47561b4895aa17f0e8c85f83ec9b87370c48251d3876e2e328e8c81b10f240d28e7c05f0975473637381211c35472e5da836916d9472650c83a715e5471e1b68acea38b0dbc60051bf94da04845f5519b8462184a8c6c6e10dca2c328bcc6871e75455e02f82daa27f0dbc5d5513d873a0eac519513586d62d82398c0630e6144ce108917aa22b28641d08ae2a213064c56b83a11415440e88183ab074628f2881ca0f074e2ba285cc211038142468488905074e228a848c3ab074622ba840c36b167d411e08481489f872bcc569836d16513d4e26888889e0704844d7836b128528c61ce83ab1461351e1ce8d469aaf0e741d583a3145907161878d5703893b7637283ab024231ea757cadf0742285273bc905125e370e1b688fc918b1ce44624193874e0e6c50440e181c2064a088c1070221222e071888a808b03840224db78dee44ca6c6c2e31d5d259621189649af303bc76e4cad8b0e3d4a4e1c0eb21211e5e0fa879686a307cc1a849a185c244f24c8c4e9217125fe1d09046923719f48c64093808e024a486c065226923d6032913e91df442488a48eb8b7a2642473c6eb1b6d08560f9821490f703ac43d48078b7e201a471c2052335236e102917891ab32048ab48d18b96420242fc2fb1e051e3e1dc90308ef7082c73b45ab8b7e1dea163c1ff058d125606f885e87a70e7424a42c9840a16aa0e4c2f30f1d06fe33c81c913ba06fc1e9807b010201fc33e82c911e9227e02b826c90c7196422448338866152a403c1a10b65168e0d085b10db60e5a24ac07d00fe32b2249c4e705970bdc06d422b89f217ca0e4c493037e125433e82cb0b9e1c7403e8081073a0ea444f88d50392200c4048fb5103e20cc2d188e7034208ac47185250b6a1994765839511a21e9e1d790308457218c1e98487100e08ac3d384f90be615f441288f884571c74115861703ba03d44d041c990c619f41e9808100f6125c0e4842711c512560df86e71f5606fc6bc83d28393020403d83d3092a13a424b841b18b21e9c33e871d00fa01fc2c886170aa6392c0ff91030a4a07246e186651b7d0b2e33e82cb11b6173c1e986e700fa020403d88eb1b1a218c3f3887f1012207c62c84970b46) (ReplayFast.packedGroup 6 0x3ec88050f18b2243c2a0fc3a505fe0fb2a0ec3a10e71506e1328754919b16444665419842217d2446c88d2069505e2e89030a82b020c04484b8a827021404485b4a82323bc6ca416382c615cc9ea8570a78b4ed49e2415982b20d9249ec36b06de24f2a07c1612556503636d8c82a8170a6417d86b2a8131b4c36a8118a7f34c2c01c8129033a14bc9fc40f181e202aa904cb3d24111dd62df877484a309ec12854078a3615029cac20b07a91dd69ca85b50eea081406d540589aa143a098d30b02614c960af8182a63f4c7c99254038b9204e498441318b9214a40988038a8030c8c82a53ff83fa07629fec0c101a6143a987c039033a4c3a9fdc52d08314fe60ad8118a7ef0c7c9b253318e0e4cc29fac1fd1c613a3e8c6880d10163a3a9f9c6970d694fc634b8670a7df0e6c5384941827225029f6c4e908c54f8e3498670a3cf1afc3944f298e06479a733c1c91ccd3b9e0428087072d3b7e04493e29bc7082c1c94ddd833a04bc0ef4dd19ba23ca46f182c11dcd37466e882bb058a37726e8cdd1057e3b7a9f5c3b707054fa6097819f03bd4e3e0cf938ea7cf461c2d9534781864d1a7bdcec31ef217bc7bd53e5840641529f1c40900714f862c0857f17014f7e080814ea7bb140435a4ec9873a3b229edc41509094f6636d833ea63f160498f53d780d600e29cfc72920624e7a2ccc7cf10ce16641c1518d8dce46329eac4e308914f4e1cf9104a187035406c844921854f4627884d30d6d4f3e0cd85b082634eac098819d023205bc0ed53b78d724edc35953b18e0a4ed436e539da73a4ec29e6d3bf1d0d4f2e2038e8aa7932e941db8b8682270d9408986dca78f031406183d4a78b1c1c8f353c38cea1a5c15b53c1825e00e29dfc31b063a00e29dac32127694ef603680d127213c7602c8f1ca7772ae42bd8aae8ac71c1c0b08df70ae6035c22445578ac6155c36e53b98a564e529dbc4db0a1d4ed61918038a7671364287511d80ca44729d8cb7b077a2d129d7c4f50bf54eb628786b4a75717242948039026215329d4d32106de4c8a10cc1e103be086482a53a782c24aac2ba852d089137160528dc4a74b05841af53a3826e0d0a9d0d32126460dbc1b49325a64a2d6a991d323174a15ec5d753238afe4c8a9cfc6f716dd3eb61db8fac96e72dcc1de8b38a73b0ee41db8b34a7330e6c9cc539b82ca383a9ccc3b70702449c3954ba9975217445d75225844648929cbc1dd02ea077a3aec5cb0eb94e562df85aea7270edc8bc538d89ea4e329a0c5d126814e4603580cf07aa0d7a9c7c5330b614e36210857b1f0d4e2e33e871e83130f0c0c453898cfa4e0a9c3c09905ad4dee9bd8ba2a44f15fc9134e678e06194a6a1ce6b1a86114c7335385834216d29c1c5c50e3d4e0606280c307ad4dfe55f8259164d4df636a8710a3a310948e851e1a3c21c2a8e8d1d123014dee1b78b0aa6f34d9c19e537797420db45ab53758bb216aa9b9cac104b22ca29b8d0111df14dbe9b7892ea6874d0c43f536fa3aa262a8e3c50709fe036a840d081238d48d691a9034a6db1c0c36e91a38c42468a9b5c1a107251b1621585508b431b142d052ad8dc64ab296dc51b10e221bc4108fb525b616829b4c2e301de4192973d2e715454d9e13082690071497692e8b9aa6a705d49a953658e0e412a89fd13f162d4bc61b78b06a4fb49f458e4b3b8dea23f2565cb3b06de2b2a59dcb3b15d549b655192e7150548369068b28a4bb49b45815259a4b22c523a4c7e50e9148d69638870917322e41b6925d159122e691a8ae890af22e442b4a9b95364bc29b1c0a123094d862e790e49eab15ec7aa535f907e20c29aecaef074a29f29adc423209d4d6635e85a0a6af106c31745938272164c2a6535587460ea454e535382ce15ca9a8c57b084a46027aac4fb1ea947ce27d89b723e54d3e2e78e34a69b15e42fa534b84b23ac290ed21d0c613e162e78ff29bef15c42b984e30bcd122e2108f871f0a122c6fb534989ee12429a3c0d70a1d4d1618c8e86a66314b436e4fcb9f964cc29a1c81f0b414d0621084f50af640b68169180a67f01640ef533d884223ca718c3971c620e4a99dc2ff0d4d4ce639c88910e554cde08d932e9e3f4c0c78f9048a66b213431d533389d2173c2f949578ba2255c4a453318a361682997c1db03be03cc055532d8d7a23ca802c51b20094cae035806d06c94ca697a8af5074a2a0a993c6f90e4d4c962bd8b669fbf059c7ef53238b022e72990d321163a15ec58653218b0215fc582531f8afe2d4a239c4d908e612c298ec2ff1371416e0418089017e033482d531b9f463b5c2f78fa6a6334c2c1c8531780d601a40c0531580d201b414c531394ea0e94573531183fa076a987c393072a021c985530d810a021c1ca530b864a0c9c01c5309810a020c0ef5307872219a436e4a9b87462a6a982c4f50b0217ca981c6870d492cf693e836b06de2cf2706c08b1c1935c632d8d70a603413c47d8fb08b0b148c2c252ff85ca419297ec5790a9d48861d48a9e95370ea454d45858b0a488230ec6eb0c394bee3618338a5f30ea450252f796be0ee45d452f587460ea455146238e0a188c36e527da4fa2eba92cd25917514bce57883a514fd4bc653d83a515d94bbe1d583a913fd4bb62c0862d1f8b3f1438548e7863e239a12ec6eb0cfe0972975c6d90721))))) (q (q (q (ReplayFast.packedGroup 6 0x111c2b948bd94ce1bc452088bf117a09bc84b828314c6186c3438ea70c762134425889510b647c48bc93030d4e07dc171914d04b250fe2578a12a12f299c513836b14260cf41a1875506361b6c36a8289212e0fbc0b9816702ea0a6c3238572a87b4e4453390f714ca1bc4370943d04de09fc1408a2714c60dac30d8687142618ec19e834310922134185813f107a219c43b8a4d0c5614dc824543d852650f451383c723b550f69c88a6706d6284c1a1817307de0bd4a1dc2fd0ce143de87b8a1326d312bc1a1875507ee0fc40fe83d905f205cc14950f7a722299c460802506d6289ca1c90f7052601dc8ed83c70ac6036a8edc35f02da0fba87bd4391182009413f856301b6211e11683f68ac7476c34a866e824f29049c88a670db20cf4509836b144e049c36c9364824f29049c88a670db20cf4509836b144e049c30c8a610de222fc45e826f0506298c2b18a651d4e1a1c12c863b109a212c44a885b23e245e498186a7098607dc9b4456394c20a0c531827f04de1b6430c86d70de2230401288470c4a158c224903510e221dc41e884d18a618ec52486850d6a05847118c830a1243da423c62514c2186436b8563206a1a5443886b5107a14046298a48824f1b4436586d914c2299c4608025083610344238a65287a0fc4a1d828f07820f1c1e4835b024e08b406d91db0d2a1ad43398501039210cc02c82da824f05ec0c1805d024d50f61b2829302da0fda423c6d10db2186437888470c3e298aa1dc6b90d660a5414d84db05f603e406d9439843a0f241f748478d0e18ac41d8fb5108e45e431d9437875e09bc1b05433909a22522b1c5790afe293470b8562a7c70dac509539194c24e447fb8a64a7231bf45319261112a4aa67529178a4c31a1c30d8841109a1cec3158db708961a927fbc65d1fed490624185aea3ab0bd41ec51b79182009437e8a6307e20fdc1d781fd234a299432e86b90d660bf488051a59d3e45e28b0c5d70529453607784c320c942ae02f8edea04b0da49904337907a205439c8631066e15027f5cb6f176e0da45934f9d8cf63f3a7abc79b1e33135c2b64f0983f2021407d90aa9ce307e40d34e6581f201a410591609c9f021c17980da849f0adc127866e9c9b043c46d4e1f893e46dc05480571235387607c86012765386607a84d5093e02a401184849c0f0d944ad4dc38b76469269ac8150fe9273e068806d00d6273c9c849e78c3e35424e7c31f06c9271e0d092608227271c37f8113139624bc38391d49397408c4c549c78226271c48287090e0e490a4e3c36f02261c1c6e149c188ca19ba4d1c35f12ab0ebc446494b8c6e3eda492c34b1e112466037806d00d6399472686371cb524562dd871e8c6b1f3c1c041138dde009403580690dfe1c1c92081130c6a24bc4ad85871ff2060c78888c7041e173c1d59039110243941a48fea8c6b044c3818707122a0094035806906d618d44aa4915804a01ac03489250c6b161c78885cf0306083c2c091132091044e089931700d601a4013801b029208940c141138e061c1c37f86ef0d9200942bc855b022624bc4f389af0c6a245448c892982ea0fda48cc02500da01ac034817b044a231c0908e1f1a6a174422989bb1f3a387248ac9af12b624bc06880cf00de01b403580270036393c78c834b0ba23c244dd83d90b56231c0a481211c3118d6497895b135e0344067806f00d6009c00d834f069218d47388e5b0ba20f644dd85ab118e05240908e068c6b26bc497895b061a490406880cf00d601a4013801b0c6a18dc3938891112e205443388350a3626ec48a817b023605242a185ab089e0f646a04915841e08942fd88c7089617d6090854282271c0c36481130be9242e2e892da8beb0094492857900d601a4013801b209221e441a9099029205ec10785fb0bea4ebc27d85d1121624a448a867f2049044e01285790e061c1c1b58955209221c443c8815106a42644a1806b00d2009c00d8149115205ec090820f23b217ec20d8d3680531c1c7ab40259232252c01285790e0e408c4e7806f00da01ac1af8365075e1b6c71185cf11190096383806f00da01ac00d8025005242dc2b986cd0db6044a48cc9cb138e408c4e7806d00d601a41b589190526094c4e0861b0c5a210c420881b10ee45340c0811b027e268c2bf92a8a29b272c4e39023139e15e4824509d82ea0cfa4e5c06d00d242744e58659053142768a68587213945369f189c12046273c037806d134610948a6924d0c3250cc315894b10821bd443b870aa29b01a435080d30182145400d802b086a01bc03589c1134610946a1914d286e4f8e81189cf0af215fc9f1514d80da01ac1d7834b229950de81189cf286b1a1482c543380da01aca18c6d90da20d92a17c5bb0b5d50b634086b2a7d302a416d53e3a13a268a9ebcd5105624baa6a8c67d1aa142e61d390b8a40b481c9024ea78dee3a9a6bcc2e51af126861a789a0a71f16fc9f453858cf24f8a3aec0a50eb94b5e2df93848b2717242c9528f87564a3a96ad2d525ad064e1d181928127038c04948eb8cf623aa8ebc5bf271d385e2dd8e16896b1b9c8eb411d8e020472259c4b50e3a12ca8d3c349234d044e383811306ca4cc49eb542b83ce4f7aa14c7950e8a509e039800704e5417603e905ca067014481954258dc61ce2a11c2650679508602e8430a203) (ReplayFast.packedGroup 6 0x1c64a43c087011219d2a42c7190d71520e272856ca903057ca3b817ea8ff014c84a547d8dd64252a3dc56702fd51e638c84d90d7151de36486cd03fe07ec2b848c382361c6c37486eb0dda4c2446189b2a8e31b3ca3854758d921b34035806f0ae551ce37486eb0dda2fa40908b26a8e33b9c1ab546f845e185a831c0ef20c551b637c83bd074225eaa35c67d28d3187c33854678dc63feaa32c7a127b721442d753c59cda37fa918c2ad072d3d3e34287cc9b9700846e54f3588b23d3a6f1d3c50071201e23d88069a6b08146f149658a564f6a2c4c45f1a6a46022c2c61b18a6210c41a87f91082108c2c489650b0a29ea4b2c58914ee148c30d8c5310763ed42438c810b061704a2c8e4b0dee10cc2048407081a25942e791f10e4a2a043428f3492cb48c4308458594ee21dc27a85850b0238945414585a092117c2f98a830876173c2c245898c36314c4208877108620d440d880b0846162453d84f50af625949d785f3093246042a184650376173c53c93b913dd16262c4857f016a2a0a2c4c633230214f48248a790a322a0c2ec87431bb21622a31c5bd0b5d51861f182e31fb14f8e9f1913aa8bf148ca2ec70702c215ca48ac6eb122942162e89084a8b716e42e281a881e31c7416b404f809e03c26c4c5231b11516664085c10b06515e02e854a87030ef418a8380a70b187c9c254558b921542839c68720e515162828544a8a71a4c3c6544f8692513aa28c08705ee4402a27c2ed04ed2dde5bb83bd168151361418294a6b317447da881f26b21c92a25c65d0e2931e63728738836706cc63c81bb185d06ce0db81b3186151263758e72a88f00c42195445849a0adaa21c203071a06aaa20c597035150f62068432a7c744dc1804e4183d239029c8c787042d4bf606180d70a21498e00f9262a5530c541c15273840a069a6dfc07f00fa36fa831c2e520c635e247ac2e711e939466d18d9d1ca23682931c0350865498601b80350652102a8acc1e722b241c28fac633047209ca492c34f12493f561048fd4a36f0c5c02d833e802f004400b8886a2fb134426285f291eb23d48be509d8d020b52532c47b0f411a2e34585d30e49298e5318b3706de2b1a531c36d06d62b9a530c1610305292634a8eb294830bec8c74a338c424ed49b24a2780be09b2460d3bf007204ac19f46218c42111432a48bf8dc6410c35d90dc912b1b6c36a857090b713dc21185998d4a23ec31541279482049c2cc885b117e299c460889514c9230632e83f70e2a05e414d489594c60fc41d79179112a498453048bf90b6298c52081270b32298430d867914ca1a1c8db88c10cfa19ec41e89fd149218ac12c84271426293445ec13f0685216e093859914821bf4533885b0cb20fdc1f8829503fa0a0414183d9144e1d549f1485b9482049c2cc86fd0cf6292433e89fd14ce299453086f10e3a108c27b885b0d520fc41d788bd0e1649cc43886c3107a1f3c827863114260aec1618755070228ca45ec6fd14ce1c7445e8a1306d6096445f8a2690b7216442d883d10e6413c38588bd14252306378870f9122498a2ccca410e1e29842cc8a130dfa299c1b58a2704a622fe37e8a670de2230401283f107ee50e41e3822d01b622fc954870a8e1f298c5208253236e29822ccc25314c247d453386fd14c616641fb865d0e1e1c5436a909ca3eb47d45308253206a4aa6438883d0cf618c42118a48a3eb1c7445e51b78cf2166653285399d4a4692093ca41024e094c29c8a1304ca29844fe86e30b3246dc53391f514ca1acc32c8a631d62210443b87e7206a0e7c2bf8a33204e29328fac25314c247d45318ea7234a09bc1d78349144e1c1c18b8360a3eb2984129859904ca09848db8a670de24704526861f0ce2409c6f483f0a38310942bf8fc59f8a18c284bcea7069246923dbc28306bd16663428a6104a6166453186fd14ce1bc43db943d14c9295e10e83ee917b15e42bf8a4d10cf04fc40747b78dfa299c37883f707e2196434c81fd075e47022ccc3f1236e0ebc8fa8a668a73049c52088bd146644f484b8a650a723fdc533453984a60dac51383f1061e1bc45309439075e0f1c8e0865914c6186c95487290b9e14e4438870b0af215fc5268523255514e618786e7107a1edc43385990c5e0ce428c853914ae106c08d8a4d0b761542954c6e71122224c41e87b710ce21cc31783390a3214e4385841b02364bf452651f58c361bc439390591122224c41e884b23ea18ba8e0c8c1004a1ae435984db0d0a036c39385091122292441e91c0a12f425c533836b144e298495494410de2094ca2183af27221c9aa21c253274a09bc1418ea714c55106342868714c60a0c382943f8c3e194a954c2531182009414692a914c61c14530943f0d0a187c338878d0cae090420793a526ca37a413393b4a87f1bc4a1ed263272322444498895107a21cc39d86310e16115c35252a9852228cc187913d04a64aa444888930f6e21cc19c9049023615e487bc161030122f652088bd14ce425e12991b714c122f6520836b256e289a450c31f0e41049e5208a612722299c09390f714ca50f445e8293212e289c1b588a11425425e149829514c250f487b939123b60ebc1e083c9146650fc53386f11182009403b865f01b622fc385905910e21a143e78671053a3b2245fc7050af215fc526852302c2)) (q (ReplayFast.packedGroup 6 0xd2c1a48c66a8771b2436685710ae6138c38d86cf0e420f1c06d94131bed502e07480e719c94fc689b8306a18304040a949638932258c3184ecb893e03d426a851099e70ccc19a88ec999f0ac4765453b875629520d9c53b03661b3c37486eb0dda333c8609053264233cc32f864705224d941fb931f02da0cd4651834f18c933ce860905300ea51f46838cf308ae3482860c57902361ba437586ed030206140fd8231045a4c848608c25066a32dc22d920d9a0e017ca3e50c18dd201bc36587190cbe1904223943b07e1333e29d90c1199e0fda860c53b036615e408d86cb0d921ba437586ed0d9a06040c29475046208b4990833521ee15b4a3887b310a6197c1f88125249a0a346078e199956114c6584ccf8af21b24366865582da15ca29dc6cb0d92333c32a828f00ea14eca3e81b30dd2197c32b80770dd610d401880690af21b3c37686cd1c324d942b6815f2742177c34e80da9c33333c03a853b28fa483232acccf00ea14eca3e86eb085e106c37487190dda344c2288d21094e312c32a828b196e33ac16d8335058a29dc2bf8a828cab312c08d871b0d961b2437486df0dda1954906816d2182327c0f0857f0376481470c91f914d548362bc86c90d9a15ca29dcccf00ee01a40d9857902361c6c36486cf0dd21bac38c86ed241a341c29d844d08ae430491b8d131a4205fc1b28cf309ae144410f827f282a471a906cccf0dd21bac3768291051e4fc4906833515d215fc57a53f18d921b3c37486eb0dda32a429d90c106ca48da906c6cf0dd21bac3769365241a14ec91b520d8dd21bac3768cbf19ba0cd491b83eb0afe324c56a816d069e31b2865c45b08ba340278cc2ef05c233b2139c23905c209ca667cf19036615e408d871b0dd21bac3768181030a01ac86590c1241a15fc22e88c3199e51f42b3805f27e2183c658833526414fc6a3e805f030206140fd806b09ae03ec7ee80db05020a4a667c6e91a0e340432f864709ae03ec3198cbf199e423c39f919519b9333ea2790d119de2734667521388aa33f2906c11b0af206cc78c81850d921b3422e84551a1a1ecc2b651cb8e7e01ca865c11b0af2432a78cc57902363c6460c90cb8a7643040c04f198dd63c646078c25036615e408d86e90dda06040c28335264208bc87b947103f61ba432f90cb221b191c14950cba1961b2c36486cd0ada177c06d869d0502493278cc1b30dd2309432f86330af2046c38d86cb0d921bac38c828d030206146088c1500d607ec17090c10a763064217805f212a10d460d865707f2102460e84c708821fc483690d11e32304ca2884b6a1831ba437586ed02c248da812c4a7085d3c6602b86ed04e6434411b90c118253a3e253879e9c331ba43768b23024229a266cc289052522e637486ed241921ae37486ed23962c8a0d9cf1920a63c64a3785790e361b2437486eb0dda1b34812947510d622e464480db221a06cc2b886112542183c0b6842f28161ab491b853b1a0a34243918cee99131c6c10f85e10c2122e638d85df0a06183a435c5790d9e1bac0428087003a00c4a4084351a0e322466c8cfb0a760df443541b383661b2c38c93f0836740948868f190bb21784909857902361c6c36586e90dd61c6437682f70d6a13a4282860502fe06bc0ed866f0556119470c81b311721bb496a86e90dd629547478a4aa42715e4a3a90251e3251bc08d86cf0e323b9c1c98391291a17842ef85d901b60bdc15486b50a0a18140bf92130f0a013c0c2548d8d9e3b9c38d86110c1e0acc7ab510d8d921b3c88650258af251bc78c902526de1b2436786cd28ea4aac82585df05f23c841ea50258dd21bac3769025117315fc45c536f8e36087c1058610a04b3c64a3785790e361b2c37487190dda230c9b790250c22185c092820b0a0650ee77f8670a04b087c36586cf0e320f441eb8e31071a50ea78cd46f0af2046c36486cd28ea3c6432c9481204a15c42b993d51bb2138c01a840702fe51dc06d857928ee138c38d9187291a08941f883c3034d52362bc86eb0dd251dc38d86c90d9e1c643768235039612e472e86b505f60bf41b093a0a04b15e436487190d9a4094a46856d09ae139435a548d8e32139c26c86b4a04b057c2bc8f19290251d4a3780db291e1c6478c8659204a3764861c6cb0cdd4096a3785791e3252040af947501b6058432c8719204a523c35a850f21863bfca46548f82c20bf4a46c3f10dd61ba437693a0a1871b3436485790ada057c86186cb0e3219d2861c4770bcd409637586e902be15e4a3a80db02c24c7c0ad86ed26421c6c36487190d9a409499183f7044a0fc40b683c305f20bf40d386b52186448c287849b291e5244a46844d197d52462268d08a91f306c22d8cfca91b1ba431b836b28e629aa812c6eb0dd2058498f86ed2049521e533812117c5520636486cd00620334431857302c251c278cc6eb0dd251bc2bc811b0d961c64a4783f7193e4c8ca43948d290251d4a428f1901b5523638c8ceb0d660f8ca46548f8e325224a428f5728161acc0b682f705f60bf463b8cd919920d4467d4f57a8ee51d436486cd1eae036aa05c7192815523617e8cfaa8df15e4a46871b0a1651baa46c84700ee15e408d86e90dd61bb487b93a0a9171bb437486eb26424eec12c947997ce15ec5fc52b98afe4ae278cc6c90d9a51e478c54898d96) (q (ReplayFast.packedGroup 6 0x162c58e84fb084a2ca435c86b5118629246498c910ef62b4c0bd811f0ac22cf62298c9495a71b2437586cd00ea05c484a857694930fac2f78cdb0ef633a24c5cce707d6327245cc0b107ee046c38c86ed11722bbc1b68767159e0584461817f0d72162c59084fb162d22e605881b302360fdc38c86ed11721ae46758c9f1a42349c1f58eb291730fdc37486eb0dda230c91b898b294222e43b3498b87ee1bb438c86b50cb21a144c58ac515e2186c37a903520b221dc1a4933493171a14111905891871b24367904b02c20a3c0bd48b986da1bb445c8ad306da1bb4a46949091731b24367907a8ecf326c1f58ce48b0b3094a408d20868f05c4693422387c20f7c647411f981a0fac60a40b1823e50ec2c281b30dd21bac1a380b117d6048453682251772453c45c40b183661614a1d811f068e0cd4374822302f205bc2c5914f0cbe18cc0588767044a13ec59e47678dd21bac27d94868163307c6588c73051a02c4662422383661614a1d811f068e0cd446186cf0dd23474673947728ea32cc3518d290ece088c4c583f10e4233e45a28349051a331a111c6e90dd6088c1168ba50242291a3b3d47528ee06cc2c2943b023e0d1c461811b0dd20f6c1b487671492262c090822301ee43dc51543479186083c37486ed16520d1c1178b1d181613ec68e4495a25612521a3c6ed0dd22ca4497820f068e2bd46058d1d19ce51dc3b386a3131634a2605c6eb0dd21bb45868b230b16527458e43478dd21bb449786cb0e320fc410e898b068e273433843478d961c641a3949f09be19ba1a3c6e9088e197a08fc58511861ba438c86ed0d6a0d1c497811f07e208b410e898b85fa049406d84e5293d047e0d9858528760d1c08f86e90dda2bd43758b0d16461c6435a84250cb2302c3b3816f1315302e2c283470dda1ba449787190d6a1a1446181fd05fa520c06d498b8dd21bb45918b270c361bac58686850d9e1c8456a86fb1315047e37486ed15ea1bac5868b230e321ad434286cf0446286c32c8425023e51cc390861b15aa1bec3b3816f1317319c137863b1cda21223b3cce707be33e208fc6eb0dd21bb458682231436047c11780f301ee037406380c3018a2c8c38c86b5084a19644c580730e8a1f243b3837293171c6c3758719180a30640db842f1fb6302c25b949f0b5a46c21a3c5850dd61ba41a389af0e321ad4461898b14930cd4a1d85850d921b3c37486eb0dda2e9491b836914910d1e09083350e321ad4a1d858511861b2436786e9068e231c4c58a4706d228ac524d04b02c20a34147948e93170fc4116821d14910d1e38c86b50d961ba4112834706d2262c6bc434784461b2436786e90d2a4304912834700da381a860c71927e535e69f985632449252ea278b0c8b0b06cc38c86ed1af252644a585850d72349c6908eb395e6162c27d8aec8b0b52643768d79129624240d986c90d9e528c1a2904b02c21c841b8828d051e09fc14187c3291e3acc84f80f32182161463454a38dda2bbc3758ae929432b1437a91e0929752646bc820f03661ba437586ed06da252c350943b229e48dc56794910b162b34a4ec4fb136e075aa48cd1d19ce1a8c1ef9058a29f1ba432f914f02de347467380ef292152362c584fb159950ee0d9943a929706cc4a5943b9a4e05e4a4682530535252e1b694990d921b3c376894b15a641eea1d904a929735e41b6949903661ba437587190dda1b3435a86590d0a41ec91b8acf15a21094379861b209221c443b883d102a213462991810c7218ec531894b159541ee38c86b50d0a19641b694990d921b3c82581610e4201b413f828d051e5284a4780490b0a3054634940b20f601caa47cc0f2816523a2c2c71905b61bb4a4e810102a61d9480390e90e8a465460282c5012629fc2c28a7ca93b1c6416d86ed18e6302461680ef04b60b143a08a7d21d25272a50c1fd010603cca4187a4a93b1c6437682db185a024c162858514fd523e607948f18c952661b7836b1af21b2436786eb29322cfc4c08b9f20961c8409082f91486088c759549983660ccc19a88bea29f1b24367943b06c9252e4a585cf1c6d443e23a866e9d671b24367904b00da05840fe81b30e32036c88794830d6a50eca504d7983661b243668d7902f205b42b88eb30ae535e638c83f129321a1435a86e903660f6ca50865f1af205bc68e8ce7184203bca4e4d798c6635e46728c1518d202c42298cbb0c8e337a6bcc633075e06cc1728d79183e31cca05825b01621cfc3a38cc5213e1cd414690c1060232c437a82c3208535e60d980ef1af21ebc87790a904b630248a7888ca943349c6758d2102f203bc612949d84b644dc6bc543b8dd20a0c32f4eb3845a08c41f881fd00de1564271856728762734a4d949d1d65527e36486cd2199527638c86850d9619c2a4dc6cf0e32021c0418ee705ae0062a4cc3f1075e06cc82c4eb3a8ea3acc694548383661b2436680d3293234a40929482a9331ba438c816f02f2443c61386b51a5e348c32f844708a63452887c0d30d921b34092910ea92f195c32f5495a86a1ad2a49ce130031524631986c90d9e0d141418cc706ca0b8413b816d211e308439f825aa91f096c83dc10120f6054aa46cd21196e3094906c45308b24834689548188a6344a8a7c101229d51be2278d0298cf319c65e834f18d5513e2138b0298cf) (ReplayFast.packedGroup 6 0x474e39f909f0429472e6d290a91b3607fc8e942eba9ae082c6d884d10406366469880e505d64172854c20f110f052c0bd42eb81ae030c06782eb05e236846d289cd040e05ea003c887106e001c8e54eed88a636a21b3c0151b36079ca6b8d9f06ce46cc415c2e11b451dde1a5823905da09c43ca90f3200e4314006907084270d2c00a8d9b03ce535c6cf823905da0d9c13841c581d60b8c1a583e104a6079c15c82d30eee0a743d787ab0f6242a43e387d90f0e3bb41b883bf04260cc40e242a18696365a11dc7231b6900566d982a11b52005411d8da485433a5c1488d9d105636948d38795200e0d240b68d971b4a07cc0aa423b851e0a846cf4015802a36d4a6b8d9f1b4608ec26d94e11b5939a68d98d9c869b0d340aa482b9cd208ea181cdd91b550b9e15c830285430a446ce91a721e61ebc3ca90070f2243546d183df06920bb411c80151b6a0a846d082e703f207ec1bdd4f71b310b9e17b808701ee01a4a288dad29c2036a150c0150522367461482bb05420c0c180837b01de1f3211dc06901ee27346d082911b3a368c173823904de20ac138879121aa08ea734ce9709ba135c27184bd00d203dc0fe917f1b6a368c17782911b5602046d88dad01de367411c826f02da20ac6cb827120da39a28bfc2fd233e139401880da9057367c1a794c884f336d435184c501de18cc16e94c31b2e018c0f981511b3e0bcc6d08f5110561a420a8c1f300c60d5400790c502ae43cc0098278801f00340078150a01f1a8c07782dd05f20bd46cf8da129a23674868900f22fd3aa603f823d1d513c566da80d9018a131426784d11b5a36a46d884450c3e4e1478a85d90a29543e22e8d30aa1b1a8435185151b59542e6cb835b1b4954262288daeaa0f114c6d6476f85be0aec9f1876f054154162298d30aa07366ca80d4d51e0953fe84f94fd068a0d6c0aa8d96a9fb175ca7dc6431b6553e62ac8daea9ef3bb46cb54f588a611546d686011b5d53ce0f482e3106d53c603f82e9218953be22c8da6a9db03e40c254eb80da30ac89d80731b3a00ec11f80430072102c6d354e980ce12fc04080ed08a236bc6d194e329ce20dc3c087ab29be13ec1f58306a9cf079ca72c1711b2d538e1708e96a9c30b84260806701de139c2708db11b560204a6a8d9b03d617bc41b878129bf0fac10b54dd82e236baa6dc6471b65533626694cd1b615366a6a8daca9af0a3c6d9401582da365c6d180151d2f0a3c6cf401585ca133c31b834f04ee1e543cc90070fe600540a947f19f0e18dc3f8906d1d2d535622984511a6205e46d7517f85760c12870c07f21c1220ea14878722fe084c6cb81b111060d246d294d500fe01f46d08d99021e3cf2a6ac837110e1cfc003919ca9a701fc0408da11b56135477f488384ee220c8478003239553466d98453052234c242ac2bb10a9533e10584d900d203e477f82fd024a02246d986ad024619ec28854cd898e13046d58dad01123992a65c49b1b4d53260b68d96a98f26846cb514ba296365a726c20f03ce07946cb8d99230a3932a62c4550aba36baa61c56723a71c8c6d84f878c6e0fec26784409b1f1ae407c829a9afb363c6be84531f0d363e225844f1b1d21ae340886a96ef52d41cf83a515ad2cfe8e98bb496632cc459f83bd16e92cc61dc83b716612cce5bb83b9076e2cca2aac55f0aaa1b72769c0ef1da518f630d863ca983039410954bf982a0f8c60b54bda31e0a6aa5dcba5148e048457a4c83a76a320aa5cc15f030105960b294b78e0e15c29e7c5bf279d52d61d183a9073a2a3aa59c5cb096152c60b594af8162301aa56c10102ad52ae0e994a4a953079c0aa54a789a220daa52c0550291266e02c86eb1335528e3759024a94301740a4549d88b231b2a4cc49b0cdd52460a48c06a91f0164a3e5133874e44caa1fc693287d52361cb82030721520e10f8614a903182c7dc5477843e1842a3ac5e720f6036aa39c115034d03860da80e09ef319e434b86b29cf3114c2258d80820b3ab47bc8e791daa041470152e5885e10d42048ff52286179a8a9c037086925c629192e49207243c1b7897091af454c48948cf91ae240c1cf88cea89f04842a0543b826e4c229f9c211275d2376467836f11b94f9e044808705794d5e27c85faa66b0ea40468121038d454e1b78974891b020c043848ca29f021c77386d9270a23a246bc39d0752235a895c0cb01920f641f850c18106021c805507b819a0324044808527cd3f1e33e81029d671a0c7e748ad924e22b400c4e838112021c7414e0b8daa1b643284d7985060a621ccc0cb0192021c042839907ae0e521ccc087010a35e41cc47138e021c4a703c6d51f8d35e606580c907aa33e618f8ee691d303340658089010e23a2493c087010a249a605c52b0b6d2b4e28c86c126ae5152524c2652745262e096815b0b0e0602461c0350a621e8493985ae91730e3c36e486b84ca0b52111c6e11c1502c6058811b044621ac1b781b306660cd41b583f7117222fc59f486b84460cd419980b110d60fdc37486eb174a3c9c5da48b99186262c65b486b90d6088c19a80b11172046c4c5c6c90d9e412c0b0828b02f522e665283eb191521ae11183db066a0ccc37486eb0dda48dc793886a844702c40d9811b1172088a3b3c71b22a5088e37586e90dda2c34591871907ee2bd411187671316)))) (q (q (ReplayFast.packedGroup 6 0xd541778da482a7003c6d481191b3e18dc0ad8d9704920d3c0a9424982b6365c08c8d9f069e1d5a0a9c00f1b52056c6cb80ff004e00b407280dd01d2036c6d684d909aa36c43cb8daa82331f640c381190492056c6cb882b05f2054c6d2482b80fa056c6cb81ed0166061c08c824901fe00cc8a082888493003c6d4815b0066133c6da82fb05120c8c1244119830e1f640ad8d9703da01f40078da900c602cca7d8db50232535c267828d1a6220dc6ce873f22751f6610a8da28eaf003c6d484cf069b056c6cb807d03da03fc059815682a707b403e8063016603fc3ab9007054241c208cd4091c16194436b8118801f003c0ad8d9702a603b2177c2f51b46368410a90e082a7536c01a8449001e0d140ad8d970066036414480ed869e367a007c00f09c636c40ad8d97097a07d426b8dad01d203fc05984dd22be36aa007c15b1b2e02cc01a80e5089218cc0078dad01da34c400a82ef1b36079c140834d1b3d03b66d18215006a112431980b302a6401ca1480ec801f003c6d885591b5e053ca8747b19b621dce2ac8208801f03a401a84490c6614bc0ad8d97016603fc61581f50986055c03e800f1b32367c08a824a82a7056c6cb80ff02a50a860ad82a08c9f138c26e8db10b3636aa1b3c77321e608f41aa8270854b159c6d8424b8c92193c36e40b385ba092c6da80330fb202cca7d828881670c8c1a2824b1b6a1f640598c2b1b460b7c1718da11b4a19a41ad835d0dba365c08b8d99054a34c414583671b390a96152840380820c261848d9c85df009c01680f922c5092e1728da2849314bc08c42139856092412585551b5e11741478d30841311746d742079b3e08e46d48e8d0f3243cc83687f3099e0bbc31b8065002a366c2208011040e36c40aa8dad01d211443ac94e71b5d081e00a8d9b03d643140758da282ab36cc6d182911b3a03e426c814f1b5200546cd80eb29c60a3c6cf83eb02aa36d4a6786ad1b4a14540f491a70bd24e443ca4155802a366c1f5823901d601a40728e8d0f2a43cc3c387af0f260c1c6d0950d1dfe17a46d281e9042d053e00a855928f503b6a6d8d9e81cb078c0a78d9f01ca36b407487b11a6200546cd80ed1b62082410582051b2e36946cc8ef505da0d5403e815709de100a076c0e51b5a1ec469880151b3617bc26180e9029e367c03281e301da365c10382011b4a3664176807d0eae1e1c0aa40ed81ca36b426187b11a6200546cd80e9042636a40a78d9f1056080c6d282ed06aa03b43198dd91b560204398482b829e367c4158d9900fa3bd40728dad098603a40a78d9f03c645523d8c0e51b5a03a41098da9029e367c06b845d08b236bc6d38db31fb6156431986410ac236c46da8d9707c60bbc0a8905d1b4a080c6cc440387c245620aac3e1042d03b60a78d9f01ca36b407482ed02a103a607480ed02a9084e0728dad042654121dfc6330d3d084e1098d9702e20394a848dac842703946d683bf1b3603b426082131b4a080c6cc89c320b9084e0728dad08a634c46d98291042636721dfc0e51b5a13040a78d9f002a07e40fe8d311b323694074887481cb36cc0728d31002a366c0a78d9f1b460b84075814f1b3e39a46d883e3080601f40068d990402080c6cb8da5077e0d543d84e699cd208246cb4e69840a36641058da5029e367c1aa8f750f6341fc3d843e3899a0f8c6d447b1829e367c0728d31052239a2201c0e51a620a446ce814f1b3e01940f187570eb2401c83687b10806365a3d8c14f1b3e081c6d283492365100e0728d31052236740a78d9f00ca078c1df8ef504061ddc6d243bf829e367c0f1840281cb053c6cf83bf1b4a081c1018d971b3203948038ece81cb36cc1df8da5041636c410181fd1b3603943d88da907c6366403e814f1b3e01940f189c30ead0f8e26884c91b6a0f8c6d549c3829e1f664158d9e8f630efc6d282031b3201f41058db1040e365c0a78d9f03c6133488e8da2877f0efc6d143e3881e467a1dfc7b11b2e07ec6cd80e50402366403e82091b6236cc0f180d701860f8c1df82170bd214540a78d9f05da01940f186a10d5a21ec6da94a70f550efe3d88d9703f6366c07282011b3201f41048db1029e367c176806503c61e043c388372852133431983bf1b511ec60a78d9f03c6428c0738da2877f1324181414f9b46053c10ac0eb01ce05566cd80151a61053e0a783eb07be366c0fe8da4829f270c84f81e302aa1ebc3d890ef0f0e0efc69880150516366c6ce8217029e369410a87d91b61085610482051b2e3bd410a47d9802a366c2f68daf042653920e2c03708910556a6b89c3213e053c6d282e306020c2469889c30fb205540f18d9d0536071415d834b1b42365c2eb82090c8608ec6d8414f83c6081c1018d971dea053a4e1c73f077e1f76a6b8d308f270b7c15d89c2877f36cc1468da31b3a0dee073913a82ab0554184c28d1b6505566ce81551b450bae6d38fdd1b5105560aa8d3100820d140f180e700e61cfc3ec909f05d607146d242eb840e080c1bd41c581ce0f7c17193e3077e0ae415d91ca82ab0d140f18015051605746cd8d97038a1dac0aa41c585d636d46d183eb01d63674141827b068a1f7439a83091b4a07143c991b5239736841bc81c88613368c06b83cd19321a841848e51057237a2854d0a91b350bae8e581fd05d6366a8e5d4d72395) (q (ReplayFast.packedGroup 6 0x36b41f180151a62368c1708277211e1cfc3cc87f3042a01cc004844087c718dc1aa415382a60bce26384cd1b560bcc6d8415381d236b46d1814f1b3e0b8410a815306ab055c6da42f381d236b426c80151a62113ca7a94cb0a1d084e2d381a8829f36cc0a782f91b4a0bcc6d18215051a0f7c7284207a70a0f8a0a7c06d01ca053c6d690ad1b56084c1038da88427053c6d6806d01ca135c06d80311b66191c2784207829e36b403680e508ca081c6d884d91c9e084c26c80151a6253d428a421382ae36cc3578672840f053c6d68da3002a34c422a8db302ae36bc6da820705ca085400a8d3100c21f4c39f828d227636720a7cdb3029e368c10a80151a620184323828d0ee636746d880410986105c6da821305ca0a241aa8dd91b56020483044178c8e0394272815487c7126c28843bf8c6e36d40ab9506840f07ac0fa8d9b02de365a0aac06f01b600c4224414f9b5203a600a950480cb0b9486240159b6600546cd80651b2e018c0f3814f1b5a03a414782911b46367c6ce94e307d60d3c8d9879521e641b480387870f5e41c41be8307001a13cc3ac414f9b46055c6da80651b2e00546cd80f902aa36c426882911b3a079c031806901ca0854a71828f1b3e0d3c8d9877721e63694a6990c480cb53740328dad02ae36d407c81551b62081c1488d9d002a366c03480e50bda053c26b8da306fa1e2439a87931b421c8c77f8da4829f01940a78dac86fb0854a6f4207802a366c0f581551b61019600a8d9b001e0394615806503d607a40f28db11b4a36642b385691b5253a46d584df1c9a16b424290550716105a032c0651b45053e14881571b3a36d4a6b820680cb0df400a80e909d20efc6d48171029e36c430a84c3002a366c1f582170f02538c0b083e3106e019474b43e380fe01f44bc8da11b321fb41f743bf88a253721bec0151b3617c4a6e436783d6366a1aac1f503ee542a11bc2370ede3682177cd9703e6452a175c45508b60baa174c6410cbd0a866d08f3d1b31092607d86ad09b646220abcda309d236cc0ab8f051b3603e469884db0d5a09246cf82e91b2e0a84170806107d608543968db10b1a0f8c0f588830c66197a174c34f10c90a860ab84e91e0a53b2124c0c50541055e6d186ad09b603940ab8daf05d24c5c06d80871b4209246cf82a18c861a7a124cdaf05d21ab426d82ef05420fac6cd801504910bbe1df90d085430b8410a82a085d3085416e82fd05ee0bec6d28da11b3e0d241ef8f0b054343cc3d783010576367414882499a62116c22a8da71b5208ee203919e82af1ab426d85150a22368c10a80e50c0218346d88d9b07c607ac1f582491b3e019411d86330542055c17e82f71b4a36841a48f6329e1055e0ab80da854301a403594c71a6109266d1821501ca01b4727828d1ca108ee1f5821501ca01941708ea911063684698808705ee01a406d415b8a22170c28a41579176163c32f411980c2175c8c78da11b3a01fc174804120c1045e33e82da81ff41546cc40b3801e00bc00e8031011236ac6d984c71b521904745400f81ca00b4013803502b6365c0078da90232366405984bd099e133426384c11b6a36c46d58dad0b5a12147eb88e31b36471c17d82fd1b3e368c6d281550e6e34c2059c15b1b2e02cc07f8027005a039408b8db10542055c6da82ef09ce036c11d8f051b3645c46d1423b8542045c6d881571b6a0bbc11d815b1b2e02cc07f82491b36079c7724249801e53546d44157801e36a40ab8d9f0c6e045c6d882a10476056c6cb80b3004e00b400b81e70492366a150c1571b3e003c6d4815b1b2e02cc15087d906aa36d431b81511b4a0bd46d18da1201e43446d687990fe63aec7c38dab1fa6369a1aac1571b3e056c6cb80b301fe0bf417b8da51b4207cc1aa915c8543055c6cf81171b6204646cc815b1b2e02cc07f85ad1b5602043ec82a11b6a0bf46d281f3228d0a8608c8d99022e36c42d68dab0b2e055c6cf800f1b5218dc7a542498f3653620abc2491b4608540ad8d9705f236940f982f31b4201fc0ab42498fba003c6d48453022e36c411d815b1b2e009c01680e51b5a1e6c26c8d9b01b6079c07c8d31022e36c408c8d99001e36a40ad8d97016603fc7728081089e36ac6d385ad1fa508ee013802d01ca037407480db09b236b208bc7d90232366411d8117068a1fb46d0807f02b6365c0fa8157816603fc77241178492367c11d82f902b6365c0fa800f1b5204646cc8117022a02cc07f8033185642bc3b687f30fb2055c03f8081002236846d584410c660a24336835d0db908ee3ec8da501fe056c6cb82a103ea02cc0ab82ef04750d36319908a8493368c0ad8d9703ea02cc07f8215049236d477282ef80fe02046d0866b1b55092610a815b1b2e07d40078da90166054e31b80178fb6005c220411982b6365c08c8d9f069e368c0a981191b3e003c6d4815b1b2e009c01680e50492369417784bd0982533406d8f051a6221946cd42ef9b4608541a6424982a6085408c8d9f069a003c6d4815b1b2e009c01680e5097a130406d8dad01f23c1469887371b35054e10a81531b6a04646cf815b030e50246cb81ed001e36a405980ff01ca0bf417b8da51b420d541be8367069a065c26684c10b2e36c46d690ff0a5e43e20a9c1191b3e056c6cb81ed001e36a40598637099e054c6d182150eae) (ReplayFast.packedGroup 6 0xbdc8cc44418c4e02e220bc4a91c75100e2b393b887c719f415882d8877f13e4352437f8cfe3ef21bece470e22046c2bc85428577050415d43678d02099c16d436382ba0c7c1b143618d021ae205dc69701750d769df834086ab10b48c1434da36e12ba184c6bd1c350c0e14182ea85e714b4222857285df016c028818085d70c5c9b242c18d060b6a15dc26b1ca90a9e2e08616854b2b0455c84f9154d0a8604484df1e6d003e0078de51ba60aec6ef427984b23a9a138c035090908de1029054842b0c7ca00420985ca3f62103cd7d08b236120cbc61f0cbd064634086830a21055e30d859882a719e4a1e866e82a3161c407414f875a208a08cc6d51d0d03fe1d2942481db19f4158867481d323ac21580e58072189c15a80b988f6101205bc0f5014d02ce3728fca80cb1a0c6e240178db21b441b0401585fa3ce2009c0eb00c900460dd9460801f003c79582c11dd1003e16282bf1dc1003610193fe80131a7c2708674800f19ec3c640038012365c00a8887000e3c1400a8d311b463bb400182e31b4a0b7c6d082e51b6a0b846cf80b9000e037405f80151a62003c3ce835906ba53aca7f873e8007001c0018011001a3c12008c0091b2e0054854400d801a36a400a8d3109861ec2006c0091b2e001c00a84c11e0a42a2001c017001a000c6cf8011000e037400a8d3100c2100c8304011801e0394615807f010201f46d08dab1b32091c1c68ecd20aa19f42d4871e800700340048d97000e037400a8d3100c230a46d1801107b6000c39f87450e8e02cc3c387351b360c040f394c1106e0eb403e8c7a8007001c06e80151a6201cc00b8003002502ce847909f0012365c003800f0452100476782a0802300340088013002f001c0048d9703ce366c78281f51b62005469894d508ba53e46d440139b4600246cb8015223a34c2008c0091b2e001c06e80151a6201fc03e80b71b4236648b5907c801b001c06e80151a6200246cb8da503e600348518d9e801b005469884030012365c6d281f3002a34c4030800701ba41846d280091b2e000c00691d3000e037400a80731a6100260088da90ac236bc6d180091b3e0b8400a8d31000e037422e8dad00260bac3c386332851004e0088da90ace36c42b08daf1b46001c07d8d9b03d617b41be4011802a34c46d180091b3e0044a628db080230b8400384cd002207aca814011800e037400a8d31077e005a004c007002a34c40088da90ac236bc22e80088023001c06e80151a62004439f913b061100460b08da3002636c400882e505be36d4a7e8da0802300546988da321f6001c06e80c501ca02cc6d280110c6652f414685d7051208dc6ce4011899a1fa400380dd002a34c4030844108a600447828367106d02ce26687e9000e037406280151a6201840fb8837069a0462009c007002a540439640099e0a0612003c013000e36b40048da9002a34c40598d9703ea1ec2059c0071b5a00246d480151a6215841044013800e36b400a8d3129de03a46d08087000e36b405980091b5201bc6d1814f1b3e0b8400a8d31042a01840728407002643140408dab09ba3bfc06d8da505ee09e40048da9010236ac26e8fda802703a46d08087000e36b40048da900de368c072801308923bfc06d8da505ee09e2009d0f3002a34c40308da3042a02cc0a78d9f05c200246d484dd1b560204896908d09c636c47a187ab000e36b42728db50d460c1c1ed80d901d2368407280ed1b4a0f5c704834506f20e341388d990026193c0cb40ed9b46053c6cf82e1042a00546988061001236a426e8dab09c636c47a187ab000e36b42728db50d463632074c0071b5a02cc0048da91b46053c6cf82e1002a34c410a806101ca01fc11e90e11ea218cc89784591b4e101c26984491b6a036483182a707b60edc1bf8da4800f055c0048da9002a34c46d1821501da18cc7ee8da70086001c80e87fe800f00246d484d701da18cc22483f901d236ac0038db3016630ac23584870a22397435780ff1b6207ac7f08d9a81ff159c302909281db03a46d58db5001236a426b80e500de001c0768eff1b42053c6cf823d0166368c170800f21a21e443cc90d50ffa1f7c153869106f21a84288848708da165c0c880fe800f03a46d58081000e368c0a78d9f05c208540748dab010200546988061016600246d486331fba369c0219060800f02cc6d1814f1b3e0b8400a8d31042a018400340ed9b4a07cc0fb82a51b2d03a60048da91bb218cc6da80e91b4a00246d480b31b4608540a78d9f05c20544a618d9681d300246d484d7016601bc00a8d311b46053c6cf821501ca3bfc6d08dd90c66081c7548da708b636bc2b085591b2e07d46d840b3801236a40748dad0166054c6da84cb060503a60768db11b46053c6cf82e1042a005469880e905de36940048da900de131425f8db51b560224092415381ca00246d4806f016636d42658dab215a12f46d1814f1b3e0b8410a80151a6203a41778da51dfe3c52059c0ed1b62368c0a78d9f05c2085400a8d3101d20bbc6d280091b5201bc059812481db368c0a78d9f05c2085400a8d3101d20bbc6d280091b5201bc07284c309a213246d68db51b560bf485640e9801236a42b38db1098613441aa8dac80130bcc00a8d3108aa36bc0a980091b2e15740b783671b610026004814f01d900260a78d9f01d2))) (q (ReplayFast.packedGroup 6 0xe441e5925721223a7c0768d5109c23c8496a8a0b03260ac48a5809d04e2063274fc2531416064c96a82b1063e0e441d7867d0c3e285450b86f7208a19cc3428e9f0e4d411630f915d2392199c94a8a17240a1bcc96a8a0b03260ac46a88a150dae1b641c883af06da281c48d82531d6220ec4208fb510ee411438585cf0af24aaa8aec6a122ba282c0c992d505621b641c883af142a285c48d825323494576505819325aa35443428a17239228541f286a710b220f4758915984a6246a8aac423269109c68a580951236030405f848320c64c2c0d28e38831b031c06180c504e2063273ec89123e139161d0839d1435390628586b49c7f175c14941ef8cfa189c157867083db07bc0f681e703e639f20f7ce3f03ca07bc7224e3f9c8238fa8a9c1f52299452e158900aa29309941a14493810e124a8a3c203071651ca8a0c0e700c20b942679060979b2ef42128bcca27b18943138f62a277406c9998e36a107420c7f9512fa25e3b542f5931aa25f17b498d49f3873a27ca1adc35b110d44b62958570a24f09648d251158e3a19d2889c3d1261638c274cce9903b142e601f919c9d333a640d74e019c0242e287dc42724de264a87cc6d50db2194a870c4b7231612c2128c2af0c4e094286dc47b000d435637b85d10e5143165758a0b031e2b5a470c65911c142fe27c86a8a167024c85990c8a177148c0a885871e7a3d8c203854aa15f1ad432f50a9803a511a851c4492735424e27d9132a03b119433941658bc205924bfc08305a51de61db818f12fe1de47da90ed203942362bf8adaa11700d40118148a0e31c1c8385083a7aa42da83ec69d0f1941c62b9940d05f21b4a826c0cb276a4132835c05f2129419e95e8a06a0c7097c1338038a09b1c1c8358c82a097032c1ea50398a46392a819cad7220a2b1280ed1e71dd9403e1d892a89fd331e441786e5084213d42bd8d330bf606ec4a64fdf8dca1b9c5744b97972e2bf27edcb17142a08445774e4d9c9a1e3a2b7c7430bb215ba7ecc18722093f2e41289e89f87061c2e79105224e40c24f4ca6324b91d860898fe88adf14ac4f487610add3ef62bd8b8a87770eec19c4f93a05617d27c3cbb3238a2c827c1cb21248a30027bfc3b7222128de88a839d075628da7bed13d1efa284a3d8c7b10b693df689e83a115b93dd61de90309ee30e7439c4f63825a04f401c4dab81f636aa4b8c6eb12e1230e23b88c28c7b1bcc31e4f518b1a43da70fc0f51c3d158e33c85629e87131c8334b7785722dda362c5c70d89151633f85449e7b161ca2f46218e061882727c06d1c9d37ce34082da8c9f16ec6f941d383a6193a79cc67928a536fe03d8dbe9e6f148ca2c41af840206ba747c0f51d1d3cae03490329e2b1b9c85f4f0b8dda45223bac52b0ee93c16822939e9deb19e49e14111803e0442776c39b27d511ce2de84728c470c8431142cb8cde19d427282ca8f3f03cc3cf4ee98dc21b9c58a4ee195964962767c5231ff250bc0d44d838b86185a6bec05b04d935ee02c8409094210ca6bbc0e321b5084e1028109039e084a369c6d32375081e1038d7d08aa11442268d7a840f081c6bb845b08ae360a6bbcf7d08ba35da103c2071efd3aee213857d27893aa609f81508f031b844429043107e1aec629459f8a36203496588270f02167a74bd11320693a0699691a09cd31cec1df4e518d021872726ce932831386e20d89529c171a0c1c7924f261538260c790049bcb173c28b4ddf8de6410a6e2c5d11f1d36de81f90389b6b1ae42748f8e9b671b9470d4db18c3218aa6d7c139030921761ef885c9b5b15fc7b84dab89b600524e1c9c31c9536a6371861b24cd369e2c585749b4b0eb444248cd8b8223326d1c5910c2136862e192a49b3f186c31c4d9d8afe48d2103c2071f25366e44385d70721366602f915304d9365e217843500b23fd25a1cfc31b2e2d0c1b78b709b2f0da41b58bb89b2b01ec03090ba9b1b1c0c2b94d858eea120406d8d318bca4f3a63dc61b23e250cc6db4c2b8cea19bc614c2f70d3d1a9642b86a482af1a1c0ab4bbf8b8e152a516c60d1f71270e3078fdf0c2125e6187839d067123d6149888785f20a2211ec23d11e9220e9be833c90eb186c4c94865875e173ca074837877a2a52415c5bd1b15208e2958e368ff717ac8f847f38bd2160481193ba8fd3186435d88e50ce11f7e05c86d714c91f762128d32857b1b1c15e47db884a108c5df476787ee0bf4105877b07aa0c7c383932b05fa082c3ed81dd07aa06848d880850fba06543fd87671bf11f763ed82fd04160774042877b07aa06848d8858b0b1d1f6e2df85c523611546292847b28ca1542277c58109de174c80945a191221f3c41085a107051f663ec89f5073627ca3ecc3a5073e28b23e9c3ad07422a523d8c1a7035a08142d7479980ba02f23cbc65b1f051e4e073919d07d64fc23c4c4d509091e06244903a80ab077402a81da83bf016c02b81de8eef018417090608ee702fc06482348edf3e8c7c684591b291db6086922e8eb308b4826475784fe0f1c9d247378bbe185426b85748e5b1a0448a4723a7b6448a348c109035119b602a92748c9f03cc2d6c0550151166637693bf0db9163e38182832096058436d86cf0db215cc22293b100ea0bbc14944f3a41249f2266c67505b2138474044c18cf6420a236c037056e) (q (ReplayFast.packedGroup 6 0x4d9a49fc01b261524e600d89cc926b006c77f47a580361e923cdc01b0f35049600d812481b7006c06d4039803600e2294c01b0a5124be2e28df892531bb46fc41ab835616ca492c6c11325247e3418d5e91a7109c75d86bb0d7a234c3154919a58e37fa488c6ed06fd241637a91a091fb15e48c048d5885610b407248c7803629940d18e3708f616f433c8545203614248b580bb056619ca454c01b14ca069471b847b0cf20e3415e8673024a142404b914291470ac497580ec81d3006c074842d11d520c64e392d6832b06541c68a648fa7139c8c341958cf611ec05c86730c3e06523bcce37100e1b5c2de847b0172510c2d946c78036387c920803881cb006c2198a65034a03922d1c01b0d8d14ce29885ae8a2f161c4eb43098256075a037c2bb00dd075e00d9378834f02648a541138b7a11ec33d8e370b663f4429981a681a719ec8a140d18b7a1dc2060c6790d6901be00d85a31c6a0ab470f406d874e4d0a035c42b177d01a600d81412781006e811801a8057113c78940258b0222fa00dc01b20a600ac0128f910d124ff2012c025003600ac274806913be26bc2bd83f7136a083c0eb4069a62a009400d84e901a6030428a83f70cb2083c2c085fb106221cc417881520921c2c4ea89a90d7a3a42015c02b0ef20c24015c06f00d2231c00d8929003601a4035817b044a083c3e981810af20094068902f11aa00ac19f89050b9e3a5a015c06d004a034403581130056173c4d188a31e062cec28b48a391520dac451402b81a201bc035802b0aee146447e836b1e0622a247ec91111fa1bd43858871102a3a4448f48c7a05e081a3e9c01b00d601a4118817a81a3006c0689099118d03464d7806f00d201b4149902f040e006c494825311aa048449780d11c8e1f4c79389de91ab01bc0348d371c6638b42278d3c8613161c18488d4922f05146e786db0a992416037806b223d236633f8e4281a301b403480d08ef3164400d806b00d208c40c147618b76395a25dc59709090fa620d8e16879f02941604309827e1d82068c2650525033e1cd900e814f0c649b5402b80de01b403586d31c1d009e0a293d928a9006e1f48925004e15e446c80d10dc20db44a7802b00360f3c49a894306321d547238e8704a6046c45483a706123f12015c3e901a20db446c894f084a0f3c4a1401b87d20e6c46c80d106da24940138579129e00ac1e789430ef21e0449f867b1ace033c060806b00d2006c0bd9149046a4224053860d09751de60358069026e05ec1138e8100490f3e2c380268057009c015801b139d03461f4902311b2009c2bc892501a2033c015801b12b61de41e7896b0762245c482844f139e01b403589191cb11de63aa8e47204e094c08d89af13be109490e8542805321043184027924a00a403580690306083c49c892520460fa406880cf00d601a40138181044e046c78885cf0bb206a41eb91b9128e231c4dd877912d5251e1b688a9128e1de449a4939924a01ac0348fec924b01ac03690231cee4ef418f929a922f01bc036806b122d24661a78f06922f249472d490580da01ac0348d59069e35021f4d02307d2241492188d980da4fdc9de43e987d2261c48b897d0dc6099446c806b00d22464723817b262e25841078579073e162c8fb8024923301a41f4891712fa094c037806b023604fc4b9902f084a18c4421881b0a8615e478881830f66081a48bc06d00d20a4a457c5c10c1d0fa64e5870901a2033c037806b00d20fa44c188af1272490c482891712c20f3c1de90771cc6350472d89190d5a114c72f507793960fa44c18709115e490c4828939122e25841de80cf01a20f3c037806d00d200ac00d8925069e356422a844f1e1a3c1c4e7c5870869245e3aa8e47204e094c08d897312fa15fc212861b24de18ba457c8af139d0fa6457806f00da19641f448af939641dc01285811396044c37786d528463a1c46c8917115d41de36a89cb0e12034c06780c100de01ac034801b0e0e490c48294230b163a1c98b81831e22029c09f82c7040e41dc97251c589821b5c71b51bb856a0e5a8dbc05d267d20e633e88391c7146d637191f8a3674bbc53e83ad1429469e292875e9407280c1d58a80a33b1b741c79444a3071c7473c4e758b0e04fc98b813f068639d436d854f0a9a1c74813831d23061bac85591490db21b5436d8e788cab19541fb518b851a525a73cc66f0cea0bdca224d8788463f124c8d18b132239e46c3518b9b263e2c2278f94a313094c45f5183863639d28b5c5010a1251d21ddc3ab0775458e2e48552a2bf162ca41515d960e108457e4ed98cfa1e32548ca77073a2a424b2cbf10ba22fe22f8ced90be23e9226ec4dd12c93e5e7c68f9708963e8a1ddc5f502420eea848c0c9124e0f52828c7070ae642dc36d8de2a08b1b8c3728be69bc74cc46f14f219ec6153a70fc5330a6200e2453c10d23591c0630b81ff0c1d09c683e8c2a83271c04828418da5aa282c0c982b1114e424470f80ed031a030ca4683272296246c831847925010636505819325aa387c6a88f21031a3a7c07682b1114e42441eb80db07220e54193827103513c8634e869722ba472270fc18d25aa282c0c982b10cfa1b6430f8391291a45741eb91c905fa19cc8a58e1f0d69063696a8a0b0326063448d4e9f81da13846a8418d9416064c96a82b1063e) (ReplayFast.packedGroup 6 0x4cfe2e38ea8a667161c2918bbe947f2bac1d58a3ea633162c98c53318f3e0612995cb9323022e52468c98311a200e298cc2271b054c5e09c8ee7262a359a433c5c110cd06f60de9356a62b0c941568691872e52343484d59853a0e02468c19d09263562032c8d112d60192988c3a70746281a5e2c4fb17894c3e1d383a513f124464888a969e171ba4785430986320c22329c5b90ca5397e1e68e5e9b5f16446d748d38afa234a954c39f255138ae2df8e2a922f172448b515f8bc2457a461c5bd1185411637090448d8b149c36243378dce0cda679c6e719e513362668670a0c31b8c4424a338e0e28ca804c06120c11dde07387769e1740247854d418a563502985c0410ea115462de8550a5e703aca7940e9876603a2977c5bd28c94bae07393e29eaf03ec7ab4feb95a23faa95ad2b5277526be98689aea57713dc7d852b58afe4ad2946ca99075a28f254bd28d14760eb454b528d874a0e9c4fb52258d025122910c683013a0b6a848c425168d2df6212842316f935de03d8d769eb7032c8484b3b9eb614ac59d502f924e40ba0ebc95b03ad4826904922125e53cfe9468a77074a2ba25bcd35526b92aae55583ad149d2bce79f8b7915e53cfe1cd83a315c52dd69128b75073a2bba0ebc8c10066075a538c13f19010c261848e46941309a479f49ef94e227bc1cf8a08959b2d942be8b5895932b342be8ac8a5130eac944521b963615f45854a45a4360eac1d18a44839b07340bd5109813e0d9a6abcd572211461e0d19186a487068c91585b30db634d2915c1a30b69463e010825f27d143163409243213940cea5e829896830db45d04a9da18a40ca4ffc9ff153a290a568cad106d648aa568cb4106de2b42500d18f14020e94522518f874e0eb454f4b63a5762c22595cb630afa2d5a1a0c29b0532463c17c83f08283050413482611655050619e83430282256a034c06906812a4e5498adf073e29f2595c95b00d20cfa542cb2b074a0e6c5424b2b96560e7c5434b77a96a2ddc9f78a728ca7088432952a38d8218ba538c3ad074229c28b0d2a314dd2e66435826522c12d365a6836d17314b9692182d4a3cf03cc16b4aa1a3ce275a344c6830d112a0655083a507462a02550caa107522bca4e1c5e1138539663758e58a59b03d4940524f8b0e468a8e3cd6702a104ce4ad8133067d3a0629185bb0b5e16d48e385e528e518d631a8890953b0eb454e4a199d024c7a501ca03249e0eb450c52bd8b721ec2954c3ad07522822952c681291a0b5416b86cf232e4a0294dc421179d4a5e2bf8b9e95270e741d48a92a4fb211c0c45275809e0782937c0770535499e04e84b6a4bb015c02d81e0a4b325cc0f04da782c2369a92bc52f02c5493e19583a9140549162949244a043408428952459ace43c2329c5dd0c2505761e4815c850f1c1434c82870ca5058e3838162a0834d1c8205243a5020b5a1b0d42d06c234f669e83f0a483142428080daa45f031c06b823493ff0e941d389fea44b0e6c1d18adea4130e8c97951cd875647328fec3ad0381461e70585b6951f16e438f47d98fb2461c1d083ad151d47a6378897a9a6314ac698424f849e19ca153c59104620a9a8f3c5250b761c8a8e9c52b0bca4e6a8e5c0c3018e179a8e4c6790d261ac28e3c6eb0a4a1b728dcd4a102f505760ae835e828f0f2c1e680da8267051c09951a38b8e468c2a6854b0856359a8d1c5c70a4e14a46b3842d0aa5461e1d387d8a2ff25cc09a817aa0733cdc81c516ba8ae153289ec71d0d65444e79b8583207310cc81c50ab89d6016c0bd42cd8a4a42aa022c0450599440610580da9b5f089c6d750bb821206b2099c133007105661918158a15b47f459050ab8dd64b743a55089a52e285283bc3a707562bba834c3c902ba1eda831cbb106de2c7a828c505079e019496688d0a09b0e9c63c502f9c8e0c6419e826104d21bb4807c76d02562cea7f6d3211fcb0dac98f4fd18a5a2cea7c8c23307ed3d8e24180ec814f06244d7406f83420c64053806f041638c22d0c3a1077a505c2e8818f0b413c8612c843e9387148c2e089c29e23160c81c49c39902160c4e14f098cf21fa2783c3ad28493c0e2ec912c9dff19fc69c4edf8b9e41a26c1c5051b053aee1cf94249d2f120c3374dc390fe0ef47da90ed2062173c95481871b853a061b693229cef187c77e41af8b8a089c0ed81af02fd398e2e18dc08d371a6c34e80da9cbf0c7c102839292ef1b8c4bb4e5b80be14a272cc5231675395e09f90289c6b03147f24e338b4619da70fd2610865124e10193108037006c2494e0f80364142705c01b1c3d378e00d8de29bff006c7904dcf803644f26d5c01b2175361600d90629acf006c7b14d5f803641326acc01b22250b2e00d82ca9a83006c6c24d3d803636aa69bc01b1c150af600d82bc86bb006c1ae42a180360a823b6c01b0ed9320e00d91a29677006c9b6458f8036163a519c01b1465166600d85988177006c05d49df803645fa4eac01b2159273e00d90aa802b006c00a49cd8036320a4e5c01b2761271e00d94749377006c8f449af80364c624d4c01b2201268e00d8f08930f006c9e648c1803623024c1c01b261d25f600d93f892e7006c912477580361dd2098c01b026125ae00d8ede8313006c0c4496180364eaa4adc01b277d253e00d91c6928f006c9da49438036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d40bb8579023610bc2868f290ab21484286865f1ef618fa2a6c0190a99381e3768f5d0cf639e2099c13f117a09842c381328a9b15e43ec88c482670cfc36c86d50db61bb42a690910e3a04cc73c4b7da61e4a3259bc28b1c0d0afe7978f47057e37ba0a7ca87143e053c59b4b3396622ccca33861b0c56470c2128b7d168e0ec45c94d759eee35d42298f6e9c674bf428880d9056e38ca733c61b1b8d37566ea8d74954b108c5a5495b8632256c2368aa49b8f1b8c86e424f8892134c6ec80d9049d352632c93850c3e1a4c7334d398cf23bd43374be58c4a1064794847f0a1d2aae0d48e30954b1b646b5895a93bf230c2de907b00711fce3f98ab492871c2c4628871107a205431885431555236624192bc910f23a46f147758c4a376c7ff869e8c93189433b463f97c62f2c5fc937917f5160e2138bea88fb34c423e8774803300642c1829f2051160e2c18019053e45222c1c01926d20a2c0288d49052209842c1833f0db61b5436c895b0c4201dc1f8863f0886376479a463f87ee17e60b681790ae5160e14f80188947376433b4019a132006223bc0230db21b5436d93fb0aee238c2f385bf08ee4cba1b8c4fb0bf10d961cf936686834a6c5f2424b88461094552415b884610945dd4019a0a60062078c5831e22101c81c4019a046006205ec031086a030200cc0191b8e02f2060c08302b6416a05ec0190e0e0c5c1a69029095e030437680f106820fdc12e817502ce02f4125836500620a349e888ee868300640608e750e0e0c5c376834d017a12bc13090290cf61c7c883815b0682378a0adc089017e03340ad84b2868318940eb41118cf6416c2d140f18606006600c83f701820dc425181111bb218fc07883f103fa0d0450481d713be466231fc50901e612ca297ca6917e22e3473f8b6c87b33ef45c34111818200641f883f701e207f446c863f1c8e0f640628f0e81e3249ca4940198a5e030400c8371088a18fc1a1833f063a250a00cc0870106249c00c80f1022118fe1b886ed0a42016c19d82611cb618fc32482988a43443414d43718182148433f8d3907ee0fc40fe8e711c8e221c1b84e718cfe48f48d893dd200122b63788fc4910f43ac2f34521915a1484297c52f110e0cf2297c31b0e891486060852104c209a4297833f0db2256c81782651c1f11b46b5c479080914be376833b201d1486817870306860cf436d93531aca0a4c1f7828105d7082c1ec4111924e0064341905a8183408c17580c1062e1c1c3768547069a12bc6e3826106063a2c9ea802d0a5e04446b494b681830bac3838317069a030428686ed0606197c73a852113210bae81182ea9ad31bb42aa8413118135966b28576887b10bc4c842eb818239d4175843d110e0d0a21ec50d085e197c819829905f20fbc0ba876e85d722b473a80c10a1a0f6c1958703205e35a41a1833f229209a436c831d085e4a644ad844527f62644103828d231619ac270843d1ce205bc1754d69915a1bb46b4805b067609848074d698e060cf414d82930db6191c6b4443d87de03f40bd82fd087935a69a983f69acb05ac2b6488784c21d1632f888686e348f419f86db0daa4332175c02b1a860d3c1b8874481831bb41fb822d018212bc175828d276e1c746fc40c19aca0fdc1f890eb1f7207f41ec82fd018135961fb83f1124e49f4723813b02ea059c6b2844303ad359685b8562992f39749d9857484971c1c1b2823f1c1e1db4146854704964f42494c929192e116c22e8f4c992f35a422b8d649253325c6b541cf8726073c4944dd59eee11647b3485390a637543b748ef91de5042794cf29226e113c22c8f6c9e533d946b684531ec1302e3f68c0a9cb73ca47e880389b03187c4b8476f8ede360422d84571b2536066c0845d1f151abe3579174894719fc72184a30d7208ec35a49178e0618846418598828b4e3421790a91b96051448b8e5b0a994e362e485cb085d34f669e83f6a26f35bc2258d7282674e7c0448409026539be321829286c30d841fb447d88fa036a6a2c34f1a87350c7378d449a93249c00c4d459a923512848d3d90a9d3d76044847903ad3cd60c48de90cee00541fb4e338a22136c4ea80cd1c653c5e7d48bd517d64e345fe4f0f8cf21a4c79c849d0d6900260048670969742445a54e5385ee0ada6edc6710ce602242d148f58cb223d26ebc05d0869325e79a8f5c8f470b3c1cb43619c260d8224ec49d28091d161a787a286e3325c1b887c90e8a0b446eb84591bb535866b0834f069239826b0ce531e19356e183913700e535361a78b4a805700ac6ad4d3f869e39ea3d1c371192e1f0c69f87a31a99357607382e106021ebc87790f3284d356e6b08d5b08963572015c02b08b2114c787402b80563c5a001c03f007a000a443c299110e0fc2737c459089e39ba47ac8f507e14e7e02e805f06854366168825b000523be47790d8a73713d45ea520ba4160fda875c0d921d51e9e7da87a68a2703ec28953918dca1f9c420842526fb18ac36088f2a6f3186c87d536d8e0e162c0b08f029bfb0c7c4618946891f12242478dfc96a32ce45118b2d16a2063c776536b88362532988d311158a0eac50f4fb189f23ec29b3c7170fae4f4a439c87320c14d7641e8815124b18ac3608540866f249419b508789f20efc9ab822b0d5245f417281eb210d4d56043808305b1) (ReplayFast.packedGroup 6 0x99407088830b1a038606081051cc60382099ce6f05350386060942306360994070868110d649ac16d82ab0cb21e0c66c40e18032030413288bd2292046c297842f020a17a4a11831b07a2282433e848d10ce42ec09982b90cbe49bc14d8ef11d3a3da42d6817302d201346f78ec303da0382099c2db0f0619b42908f28820b03048a4811b04ca22f4a11831b1412041409990bb0a9a1654435829d0d06099416d8a09091a075c91088bd28460c6c185914900320f443768f5d23320aac79c868501760a245cc8293082e05dc0b98169041a173c37d932327324f841ec46fb9e8a3ddc7b98ec11e1a358473080ef05c2020425f87308b2b0064297454d81820994504810528463704341848d03ae1b6436d8f5d1ad646642a684ad05b5153620c82e90f3a0a52297cb31273a25d43cc84250a86206440d884110f21c2c35d862a867b3bbc77a8be6820b0304132867d020a21ac93582db0cb21e0c71f41059412030433e848d03ae099445e94230db219f472185cd090619d4337848d063a1b6c217841905d213943ce8917185503060608105067a0d0e2ca944a867b041406086ed06fe030408286ed1bf2006419e8a710b721f64822852f24f625ba19ec019018229c408286ed1bf216e433c8343141202bc3ec833d04a61bea19eca710dda0cf42a686db0daa1b6473c840f208a1f64442883f166610bc1e887cb1dde40f46f38bd3157e023453547cb8f96480a1a1cd49020904ee7778f68820b03040828a7114123d7445d813b03ae09843128e52820b030405a83430032041459880c114e21f64822887f1f6a23645c68c01176a4e4c5ff48d991b20db45d99179176123665b4917916d50d0e06083430b2a35c21a1c019141204140608a710fb20d0c13088d910ce278c93d89a691b3411400c87d9166225bc46c861f0dda15fc4f18b6d1cb61b6c36a8d6c91b31f644628b8d16da29a46a98bf08687187c0608a71208a006450481050fb20d0c19e811b0db61b545f288d912df2e0c5278bd71aa62d5246cd04500321f645988885102e23642bf8d6d16d9236646287c117e1219e0eb8e0b006a236237dc6e30e2e1f5c442883f1ffa371c75886bb0d86449482186fb16822d4237dc537084e1bec3998b4d22491bee37891250df62d3a082c0c1016a0304538842f10ce00643ec83d10cbe041412988c10f323da46e38aa5084a186c5d04799a73a15fc4ba41058032219c32f80c114e210bc3cc8a09015e1f641e88343067a04ac36c831b17ca0a6c85d896f00ee05cc0b48b331c663da422b810492eb2dcc1db83b91659219e060879910ce35c430f8a090dda28644ba85b917ca0cfc0958b3a954b3ff47038aa497cb1b6c36a831d17c925d613082530032187c50480c10fb223046e386c312ea0cfc36d8f270daa37aa4bac2531b8e1b043718885102e1bb408d833b243e371c36186e30e2e1f5c5a889751cb5381e7fe836d1ddd25d64d9836d12e9286600c87991ae2030443386e30c3e1f645048343067a046c09586db06161b545f28885102e25bc50c8deb0afe10942a0851b1ada2d7a6f5c01914321b8c38b87d716a235b637c90e512f6173c34292031d0611140eb4a198dc61c5c3eb939d0afe2d441b68b7292df10bc3ec83d1118a4e747778f66918323147778ffc8f33162c060413b86860cf409d86db0daa1b6470340c1a04603022a6c343067a04ac09d86d9063623a401c413393be230c01688c081831e64060854d04d209840998f5d1a721b5c36c8625067e2304977895f13a625bc46585a1137d04ce3cc8019273a04cc060854d04d2098412987d907a228646b68dea94331534099842f0182352433c80190f324e74134826107a2286436c8625067e23041278177017e03342878f2894331e6400c87d9026615348228885107e4a6421780c11a924e74134826104a60f443768d3927ce37640eb8035090611fc0d685cd0a5e28647778eb11e52379c53581791d2937ae94c842f1a9209a413086ed1a724f9c6ec81d7090611fc2e68a191e520a4435b866b1f2e0afc95a4a198a1e38ec06280772065030600c8799273a153409983d1018210bc2868a191e2e3ddc7b28eef28f1286600c87d902661534129826104d21e640608d6d0a1a10bc50c4d6d8c3218946e389e31181286600c939d07a21bb46f5854d00324e74099904504d20f4436d86d5063a0cec5f2852f1ada3bbc1488f688f3300640998a18818309a413086ed1eba19ec72986d90da2189419f879901822302729c67b080a394c3374deb867e15540bb8f289adb09a413080191e5215847f1817b0ee648bc71a81d7056e1924222869e8a9b153419e831b0db21b5436d8343026637ac7388d6c9deb10842128bd09adb00649ce9045027604ac1e88d391c0e2f947f1896b0a5e3bbc7b08f6708aa45a46b64eef884610945e04deb8a9a0cf436c86d50db60d0c09d812b026639c400c9045273a1f641e88e0717ca10bc28680af0a5e3c5c39c8eef1eee37ac7b28859256a0b1435487da9ce3006450cc7d9143223125f2c6ed0c7e022424181d68c7f460c3d8454d867a1b6436a86db068604ec703813300320d0c19e86db0daa1b6418d863f0a9a4e740bb83d1085e04ec69c8d4927ce37640eb8d6517ca120c8e5463f82660d0c09d833d0db61b5436c854d00324e741e88e070686)) (q (ReplayFast.packedGroup 6 0x445498440c7818a031c34f41458b4619a433080cb0ee900ae0578e870db22924069831b1a7202bc9d1802b018314340a280c0805715e405793a314923a1c06981d70db21b6c20c802b11d205020ebcff9085d00ae00c80270055056e3128d38820b40cc17d829881a702bc74386d501a61c442c680d3815e4e8c09b80890282102427080d30182143c7dc80770309034e2bc8019015e4e8c1298e870daa04dc5248089028210240138415004613841e880d301c23ca44d593471f723a6423b40e1809e05e40b881d911c615da069cb31273a25d421288ac805714340158b37087900ae12983d10c860a44794802b16620d2454288c08183081c148820c815f1bb405780c10b861dc2060c0c1124e0c24057919901a60304493830906321bb479180c1124e0c240698411020a02bca3180190182506c08280af124e0c2406984070dda0c6472380350a8e192c0ad84b309ca00dc42f868501c21bbc8138aab01aa1a7ca2586ad208a40cc2b581730b2a075a0f6d2b928f1075e7d38f9f1cf63c947028ed71ebe0204264834f01c60b84398415ba0be034455540e186321bb4209855481a704140608927061200d418c801901c2034a0a7c077045e060a070c58b0e86056c55540d38182249c5048e47061200d418c80af0032038436880d302ee01dc0b4815b0aea38c455582131b92271c1598d6a81a7006450480c12836249c18480af01c2391c01b876d020a00d418c814f02b62aac2de85af0ad2060c96182c701a5056e69a923e829f041406089270612006450480af01c21b449fd841b0dfe1bbc72380370eda00d418c85790ab6053ca318aaa829f00640608927061200dc08280af1c8e046c3aa8253204e506c504918723321a144a1814f0a86204c7da87270e4a4bdc5d485d124522d9a0a7cbe303ae17445ed4105815e28247ae40e1924e391c01b876d06321bb431286dc815f02bc060941b124e0c2401a80370632006437680e10826103c2a3815b03da0aac81386ef0876391c08d875504a60c64381856b0aca1d0c6cd8aab043e457ca3b818309d21c74038866f0d0a0df438a9045029e0f6419e810486fb24444ff8a0123863a8c6cf410586fa203408292f71036501a1ecc57f16fa15fc3f3884107b20db494b8eb11741053e38a842f029e135419e8d330a99135623090b10e150aae06080af01c20c644938309081e00d400c874315564bf48af41ed8b1602ba0adc0c106321bb449383090a8e103c01a875500320a4432280b50b16197c0f6915f0e862aaa070c0c1204e10bc49383091c8e0c6400c82ab01c205a40ad437d92f6439434285cf227a18420adc035216e15d49fd8d3511b638c20a7c91116fa10847c640e18182249c1848037063203840a7815b0d2619e435942ab829e02bc07080c11c8e409c3768177087a181c6fc414f815e03841a180c1204e10bc3aa8253124e0c2401a8e4728360c6400c86ed05220a340a7820703db38ec2dc860b264a2aaa0a7c42f023615e40b586af03d903860609027085e02bc7238a0901c2249c1848035006e0c6400c814f11de01dc10692fd0a2238c455584d509b2516c299420d9f2e14bc7c584511f01053e0bb89910c0e4bf430086c71555038605780b5055502be0708ff70032030481380e1283628240578e470236249c184803706321bb48178d9b029e08346ec85470dde157c2b5829906fa1adc34290450b4e16a42cad2b5263e4c8c1d285948b5310bc2458a97208a1ce469988711dea41245e645a7a08a2df42a6931f264616561dc897a8a9b41144bd87e7075e21046b083d9968e2d548e18b56841b053c06080e1204e10bc00c8e47041a05dc0b4837d0d6e3e5c98f93230a5e47941dc877b1ed10df60608e4702d201dc0bb8c96841b053c0608927061200dc18c902f02b7366c14c414f8182249c1848037063203848178d9b204e10bc00c90451c8e1d54129941b14121bb4148837d0876104c6ec84110a8e1bbc2af856b0aca060c82089290cf219d4337829d0d0a1c7c2e685b71da20f640a792b5263e4c8c2bd857f074a2fe40ad820c829f35846ea83df029d0f665be83d917ce4acc5ee43d9a84a21246cf937717d10df6217837d040e38ec9a385cd1c6216a42d3921927f50df601b8d9b085e046c2bc816b0eda0df40f6c1ed0056350c2a6834f0a86206440d884110f240d43188b6c83db10bc5be81ec86fb38ec9a385cd1c6216a42d3912927f507b60158d43069e2d1c5aa878116b503860608927061200dc723902706321bb40708d9b07b207b41be850d087a05dc38a452f88ae11347ca41ed8032506c3aa892706120c64376829103da0df637f854683db1434813842f040e409c723811b0eaa094c2bc870d02d614bc0f6837d1032210431889ff1a6507b6286842f03da351401541ed951207b45ac452f8a1a10bc297854d8056350c21284211a9914be286842f0056350c1a78b4708462d521ecc50d07b1123e241841887b303044938309006e0c640708d9b204e506c50480af0eaa094c7238019055610bc1ec885302d2123495a931f26460e94703836d28f112362178f971f463e347928dd9091e34fc5a543d982ee35a44c842ab81c2197a106cffd12f60ee45da41ed968e2d545a98a23011a13e44b141d797c629545d28e4d16b504165d283b916b5038681780c18182) (q (ReplayFast.packedGroup 6 0x37cc1fb878303a6060254bc7090dc24ad43f3825910823ff47588a8988462f32518d0530e123f9247ad0530d5e0f6c462839d0756211c09388f5256e28c44698a2e91eb23d494446afa0a6009c38493210d5e2c5c57e903509ea21e441a896fa2b60fda357d053004e1c24990896f256e1abc81a496fa0a6009c3849321118a211c378870b10e225bc47ac6811be60d848c788738f0623d2357c6e110e221cc3574a03804e280a542c6e10e1621c435792c713e129e64da86ae9447288c3054a778462162c3ae8a61143229d603a8148946f1964a264a039406246c51b4a4f84b2433a524c9bb1d5d28d612c808d1ba5288e91a8606943b40d4438896f118911f6018847c943300d492b45278c4a35aa035c52700d52826031915294030e9c70049ff81864a9248bd30924b101be493806e915300748bf474b804e1d2a363c9170d8d1de64548195832a1de24fec5cf225d27e60428d368ad715ac09349f390e221dc73489f090e71b8443889f111a63df443949f1941a507456c49ef94f629d44698a7693970a7480e448581da3a7c2424337907a0cda4ddc3ab073a28d21aec6eb137504be01a812f06b9270633e82b11aa2523434d8008937719f473949a592362b7a1c3d1c3070d261e57f8427161125d63438868870f16041c384f5084617442488f4b08bd0cde213833692df26d4305495b916628524a1c18907e1245e04280890b65073e18c81ce9223083c3e5490d876614944e548838afe108444148dba4222c2246cc8692692230634289c0915b148c2c38dfe910f170465648838dc21ce4438932d0e1521ae2bf910290cf1c249d4481382c2162c0c047cb82c205ea3cfc9ef25520eac4f9479d9cb600e436d84450aed1e6665685bb01b3148c2c3870702c237da062c0c501b11dd68ed82928ebf05840c0945d00a64f2a06cc0d927591d76118858b02c205fa3a1c6e123d11cc62bc8715844a2982388c2db0f3e0fda37fcac7257629ba0dec879106a21c440a857d037a476237dc4f709311bbe53c83ad14211abe507941d15b51a7e1d5839d1439198e1d583a913e1198657b918115f1192e1d58738846708cc05d46498c1615f4322c56b1425182e30583ab075227e2305ca77075a283a303c565141916a62c08b1a8b4f160457d45958b0215ac4fe83a9142515ae1d6856a8b27160458c45838b022c3a2b5c3ab14f515961d683ab14e9133615884cc892b1254168455f8e0626ea2adc21f045e02ea2aac47b098230ac06384db21c115360f1890c85973f8c1654547855e1332299c8ef0d5a081a297c587130914463af92150ae1143e0c3933689531a0406282f525ca0b5c25486b489ab2fe453482111769123e29490f0869b0d3452383a116f512364a78ff488ef0ac4348443da47613ac0ee441589ee2f12209d39523c510463718f1a8807160c5ea43d989ee258a1bec7890d610d361d3839b14710d2633886730c4a121215ec01d05790c7605d86708637382c2474309851a1aca181c2e5214d0af601884352829099613293e684c300e424182bc8257376c04385a31d2e00e2013c027060604aa0b1d1a5286e3a9a086c10d02c504ae013831700321bb41a6830904c20c6c0958cd5110e3d6c2d1431ba052009a184c4af004d0ba630c8e52857f09bc30d863a84d3139c61542658dae504a109c685233107269718aa082b7372423d8c2a828b173c34291c48283109c8fc413b970e0e6c5d24137872252341eb4123807a1e4a08cc22f020b02ec35a40e19bb2093c01b815a815f189c05740d39d7a0fac7a040af8b4605140438dda804f009c18c8e87015d009e0578e87015e034c36c88e90282008c36a86db004e171407093a30676099418e821912b64cbc05580c320a9034e05786ed01a6249c18c87551c8e0504134812f1fa1034e0578e870e06009c05786db01a603862e294130e8617640a0840f2405034e09b858b035d009e0579345004d03060d085bf0a62120c2da402b81b2491a013c0af004e0504043801d005a00aca1d871d1bb5009e013802b015e29240118035006e466433c815b1bb611fc15b80c52759009e01591990a1a04140608413080e038405780270612008c01a8037005600641e8866f0c921c7433e82b70bae031414c80ab01a604dc81181e1080605e4246931f264607b43cc836d0275041622280c081c3030422290230cbd03060118035006e00ac057862501c219bc324871d0cfa0adc06280ab01a614c420c80c11d7e10ba060c02300561894070866f0cfa19240e48037056e1c7405780c50156041432f8295053203040bc9130820b046432b40e1a046102420a802b015e0414013850d0cbe10f410681771d0e292436a80e0820b18948c9870323164e8a015c0af00560c2408285cb287605042038212820b02bc0158309020a0504a1d80870196139438e81231e721122082c0af00560c2401b8413020a292469c4105a04602bc09b802314921bb401583090826104400c83d11d0e1b5473c871d0cc60ba42038027006e217c01a850d088a031c08280ab043207842018179091a4ad43cc82be85d30ba401543098112103c0a042ab8fce34cc47988411349084e33d85cb282a1d740a081d78c4a383a015c0af0056172c376877081a704dc10c402b8056034c0578a091d0e04dc36d86d90b2610bc20c8987010e) (ReplayFast.packedGroup 6 0x35626e810d07fa12643c080ad0b0e362479e85230dd61c1c481858f0de21e6465693d501aa030c1b1820b03fe1c7401193a514c202a414782db288a410c00792930b4d1e0605683fd0d5d1d0e343874304470f7c11143fd893203c4056810d07fa1dd41b7857f15ed1dd62bf8b9287fb02b4086849926da0ff41b78af723a22be21feca3b17262b9c5ca81212401043624c84af07fa043424c80ad06de1abc79e8d890876173c37fc6e121c61ce41d783b710921c849d2831f04de0a0c31e8ae087fb126408680ad0dfe36242e790e3075e4e9479e843b0dc21ce4424826f0c7a0a0c1fe8bac8dff02b408686af90ce2312086c10d09bb12bc24c4141884e1502086c49901e21264086891b063e05041b7929f0dc21ce442487e1118a15e418f816127ee1c8413783af0e86438c34285cf2556369c9d38ff309ba10ec39b866f0c7a083c33c8b25283e29fa0a0c499015a1abc94f8140821b126408680f181e23cf2086c6ff093202b44628579021a3f1c2c7410d8cfa23142bc936d02c204340a786db0db20594a2e88e905951bfe37f836f0dc202b439c8891093223142bc87750db6423476f92aa8eeb23142bc8711a53e04360b093650e421c4417c827b211604349ca84eb0aea060c03a8e8a8e2305849b2872102fe0be427546ff815a12643578141118a15e4141929f0db605942c7904b2749050637086ff1532050454f46ff8dc2221480f871104b21bfc97d8dc68e232ba40a08af08dff04846798ba08d5f1b84442883f0d5e0dbc6ce8a0e8d5f28f450589f5084e413a24cc027015a1264345d2d51236355a31fc5971fc5181e14e8fac893302b4384802713d212641fe84f28933009c0568709093227a4303836f06d61c240138b430dc236a439c8885101a2b4442c883f1016187c21188d9209e19f45434607815a1c240138b4313d21b8439c880d10b2202c6d48ad10c3e181c1b68a0b084613dc46c89530cfa29ca303c61f004e2b1437f842313ed12660568709004e27a433c86e109323ce432c91c91ef211946c784e913aa270c91b84271f65126638480271fd61c246d489e887fb16043c04387912221643fd930286b719e406a82f50639091e56183a1140d06f608d852e815b02b401381bd23661abc50a83a1134906f612386f1208616042bc9053015a06f40138b1706d62d8414188611b123cf43ba81c909c646ba123d053015a06f401388c50b022c5c1b5858316c102b61c3858106b6414c12383870af206f40568bc909324ba2056c0ad0c0e0d6c82983db024e0eac1238387037a1b841b5880d0e72202c42c83fd10d2455434284651db10ff62bc8b6510c250e41fe4607815a1c24123865f066d0d6e0568247070e1604013905316360d6c48d8f7c86b7009c370880d10160d6c0458116815b0e1c01390530b2a0e1c2c080ac87fb072406c40ad87fa091c1c38579037a0dac82980ad17922d2424cc9950eae362479e81610b9e10ec271875918f6036c8348bc6815b1b844068739110a202c42c883f20a6091c38483fd06d606f437580ad26b62adc545828310c21c148aa8c5302ba056423286190a4618fc06c40ad87b6049c32f926f015a28d455b897515690ff61239053070e009c2ca8581004e414c370880d10160f6c57d812714f62c6c046835b95f6108c37d4247870e15e41fe8df30f0642741fb83f106c20a4c0e98659048e0d6c0c043fd870e009c8298595070e160424c83fd037a414c1b58b49146e160a24cc3870b0212622c1d4390f3112661fe905309324b2451b8da91569126637087e710824d6c1fec02720a612641fe8afa89330e1c0de867920a61bc401386e107e224541d792530b050ff68298027116a36a458c4387918a0ff41d5839d070e28bc95b9264870f414c1ed88c507fa0eac093903510f220d443b87f710e2201441e838687fb40d443888c5004e1b841fe8607123627c21fec711206a21e441a886f1f6a21dc39d8871100a1bc4462802720a60f6c37088730572280c48d81171efa27cc0459357045642fc27c868b0d1a310424c80eb0ba20c041fe84710ffa1eb2439d03510f220d443b87f710e2201441e88e08e2340d443c8835118a06f401390530e2221cc3034711a06a21e441a88770fee21c4402883d118a06f482983db07ee23843408df30e22074c29748e1804e0e1c2b548b7804e2c0457f88b58cf22382439cafb0e5a2be481f89e4866f19f493541bd866e414c38481ed066e009c0de88c523661abe48d89ba837b0cdc3579053004e2c5c5908afd142a2c1c81a88c522ba06f219bc87320a60f6c19b8a9720a60cdc37087e7101a206c45b884120a61abc19b88b510e60f6c47a858117c21cec40488410846314c30c89f78cfa236247ac57d084e264c09386c1289d22d619b802720a60f6c45a860b0afa15aa45ac873066e414c45a88b78afe16045dd48b58dc2414c3f388410e124d6c95a433790e6414c357802707b623d4462839d0756049c81a8337123628ba19bc879106a21dc39d8871066e294c45b88b5210d23d646283ab0752182c91a89f690e7009c384905326421bc401388c5150a246c51146af804e1abc47a8aa5236626ec1f8909d1be60d841e082ad10e52a96829870911ea28c60f688c491eb414c35783db11ea28c454bc3ab0b02049a518d0530af228c451b8161152e)))) (q (q (ReplayFast.packedGroup 6 0xba41118371168601ac3718f1119023cdc20d810d06de24f450f8dcf127e0eac4b88383a36a3faa086c901021a493c6e78685056a3bf21b8c59d0231088e0539227048d04363788ac5021a088c4bd41198b8619ec2828d830e020462174c0a7048e15e406a8acb004a1c243718d570e72221438b8891107e1f5c174923706e22d0c1c1893d1e22065c20d904f22c10e0e6ab8709158a281c5619393076e063c7f584dd07050dc6375837e85d315fc123c0d5014e2b2c0128709206a21c43e7824706d60db44848a0b10e63c1c539891b0562097c1338527127e49144d787811c7248dc17e921525b635442c58f84848f029c98888c4832f19ec2e39333101e493c6e7825f0a8d029e01288ab014d03961989042814f009c82980a70e123fb2053c0d520a60394012867b004e0f6c81a887110de20847da80a7118a14a42b5860b0a36164c36c890a814f19ec158891b2182149c1518267014e26bc23a83af286a19ca074c6e306e10396013870901ca3fb401386e3206a21c4074836b14f103a637882472085039601285c3225619ec38f83f11f220fdc36590eb002a24e477e40d5804a03540cb83b30a4a159453280e50d3e069409e80b701d1065e0cb80d50de200943848027246e0ba4279868b25aa46820cbc02501aa065c29283b304ba1bac33d8e3714ca2a3c34f81a51fce03d407441ab8bb2237a0cbc02501aa065c01385bd0dc611ec0d5868b070e0dac1f4921b0c921ce444883f30b9e1da21f9c6f10e4a47c4342800716c50fa63458a1c870f009406a868b08f6009c37886e306e22b34564852b0cc638dc39c85cf11221c948f88685000e2caa1b8c0270de240d482188710cc6281c4598a6e835716f423d92430cf622ec547848f1f221b2c2aa869b0981065e2de867f07e21c7c366949b0ef10356012847b01aa1544550864f083615e42e790351f6e21c4342883d1b62130206ac02701aa1bc401287091aae48dc8d0889d09e5035601280d5032e0dac829802708f606ac550864f0af2173c81a814510f20ebc1de883507de2b8c56e820f06e106ae012819706d6414c0138709264211ec01385bd0de2051482183af1efa0fbc52b820f1bca06aa0cbc02501aa0e1c1f486830e1211ec1f98aa10c9e15e42e781451f6e0ebc34283ef098219cc0038179032e175c14c43f3804e091c32943e9804e091c1f44387804e15141f9802508f61b14012847b01aa0dac3cf85bd0de21b8c32288c50e2e1ce43eb921b0ec246841c38adb16c61654a36476195ba3f6489143f3804e1e7c1f980248ca71c2498f88c48adf1e7c4624545804e1e7c01283e9918a15e446185bd0add0ba644e802481ab03543848025004e0ba43ba84f307d2097491b43e99aae49da174c02701aa1f64012847b1e72230c3848feb05d213cc3788709234248dc3718ddf23f215e41f442e988f619fc28285452892365a06ad493004a034401280d51dfe194c1b5879f0de21c2437187e7208621041749320828b41640a2888c8d8b2a84174857924e1194e0128eff0f3e03541f9c6f10e121b8c3f3904310820ba498f40d5a92614142d3865301aa1a5c1f9435595ae2bb42d08aea81cb1b14292876106aa039245bc0a3086921ce6ab8a9c8f030ac409b47758b3a0342388c2b5135d1bbe28c8e888d3f149446a901a8d3b07bc927468b8b7a41ec2b2448f8d06170c45d871f0d9e1b2c24740d18d0616f423d80d10d9a1b2c2d787a10982081434b80bb2482499a175ce130b8614146fc92d90d9e1b2c06a8697091e0fd41758da085d3171c292847b0aa21ec420d803305d218aa322c79f140e283c4828a128b4f141433f86b48b2b1a140034593a10a23044a4456588f603b445186d70ef114a637783ab0dde0ea44fd448f856234ec74f82a30311091e34f8246804b009c01242338562279c34e813684431dd45c98425265503561108232804b14a424780d506d602b41298b4914420eac012452981aa414c531448f81aa298c06a9053091e18cc56386f5141a02b430f88b715f6243c12985a72566470480a8fc50aca0e8457b85d10836097c56c8af91ec622b2247caff0c362bec56386f5015a094c97640d581aa0dbc06a8781021b0f6c08640d58d1602b412985930b2a02b41298709091e0354279448f921202b43848711251e355c133825f1b3a48dc2c8848f0a52373c0968e4b12d603b22d4c65906c1164e34580ad04a6164c2cac3ab219d164e05690530f02191433e90530f02165405682530de2108c7e286310b26210c41e861f116a202c42c88d90b51191612980d50c89165605682531d62210443b90350b2a02b41298eb1107a216406a89751efa2c6c158914b07ee03cc86247fb9632234c5844781815a1c4612990ce8d1702b4129868b06d6287c82980d5024d1a2e05682531416414c50980d58de2108c2c08fc4815b009c05680d5074e2e5a1fed077074628521d3c02707fa0dbc06a83a707fa1b8450a8b1709ea160489943a7874e035405680f1210113761858d80895f1a1480143a787fa03541b78a15160e0e9c44143fd804e0ff224cc27b26c90ff605680d5148641dc1fe86e1210236242e780f1175640dc98243fd804e02b406a8a4320ee220c5cf42cb82c2162c0a78711031b4db42c586db0db20594165945c81ab126425780ad0d160352086c3a70319) (q (ReplayFast.packedGroup 6 0xd9e81e8a452085088622483671c260884209c945082609fc17a93a488270f3c12f91090e0e104c1b1897d248200d40324413814a172c21e83bf0e4108862248ff906ce384c43381650de21c2c43888150826094c9378653044214f46a0436788923fe40b282b906ce121c05288671d66349c625848f092a30921dfc6cf1d650d9e2248ff910ce1bc43858871107a0d9c3718739136a0cc41df4297a6ca167414b4449889200bc00e802d006233e46ab8e8b1e7a1aba224c449123613aa29ec27f052913ae27585948893058438384490a7a4fdc1b1827f051605ec91787a522951126224826702c2422c45390471abe27344a38e3907aa4e5406b90a28a7b355c8c484eb90ce112622484ad8b8e32b2224c0ad04be36ac2dd84479b123cf4271858701b246bc0ff93a5051629821b3c6311d620d9c4c389192421104e3858871107a3ac46c38367a4d22bfa0d6c3f7045a43120b2c1ad06ce1964340858b02c228640a78417110e104c05682d51f82442c95081650035105e2c582270c722984147936488271a040138267051a0a449b288130c7205221b3c1ad20a61c2432f81ad05430a0c2c58161274a4fdc7dd81652096163a0d6c1ad05420fc41e483c71c261a044238359248204121acd099015a099c146862c854306b4384865f10c20a0c383816128724e949b2815928621b3c19081c905421a0c05e832305b60f3c05189df048e1e72191c65f04ce36143ce8445231643fc09288c3045202743b342a18e12197c7e387090cbe50e40e4842f213250e40e4828326ca0c84367816128621c1c0ac8757004e02b413382911b0a46b43ce87cb088a08b415093fa84271d642a3857283931d5c0b085871e7a362406c8759088e16ec4e341ad804e14f443381c90d061c1c3228e13042609fc0d6831f06c61c8492083af292906b60e486830c8a084c14682d5079e48841478659004e384c29e81ad0d9a1b3c36580d10ac61c848d789391c461f2c8458448835b084c0e486830c8a0a3416d80a304f609fc70981ad0e42378c1ea93950dae189406b88631c4506b6322821303921a0c14682db082e14f401388671c26196414783cf082640d44378fb510e22054051816105720c8c1ac89471bfa0d9c0d694a523321f2c34281ff1bf212b431e84252302150c2758335162518f65ef908517b113ae77d8ee31d0a3bdc7248eeb05c60f7c03e8a088427072432280271c2614f4433868309d60b6c051821289d74d9419086cf0e0e05649fb826709d6172c71d80648827104c133828d0425104e30d903510ee213437881610d060b6c051821304de09fc13d863d0c7610ec34291990072104c4e64213a74a4d941d7894704264162275c707004e0a3414893a502b246b427587ca8c8b0584013853d10ce0724384865f05064abc95886cf1d6616522a3c44701b514f60e486830b8e4ccc79e8d89195a10ac21686472352196482d89468393009c32488670392151c34086590de21c2c43888150a7a0b6c16a80990ca608842df8d311b16178c49a8e4f27490886322822106de1982329c02710ce1bc43858871107a410c6c3833123861fea29ec02710ce1c2c4388815107a094c6c386450c5e1b0430d853d17791916322842524b5151e384865f0506058495783210d9e50c43838159274a4ac49e386530526151c03a89470f3a111409286568ca71c2432f8283255e0c8436794312562009c32488670e0e094c13386630ca6240c4a3879d088a04948c5465388463f1431886bb10861fe4329466395e622fa329c4f710b6117c342843b249919267fc81c9804e1c24056825304be0a3414893f70392355c43388be839305842c393f7274a3cf46c48183030207248d882c70ee6359c6d584450e3a42ba322c42508462e4a31cc6cf270518b6a1c83f11c26211c1e380db0ac61b440ac85a2817b007405e436784fe09ec013862d0072028c1b3462da11646643e586950f4a0b02305c3d5272a51da2cec075128d16566ab88c489d738d4275459387aa50322b5c91d0afa244a1eecb0b16122ba4343874307ca0f74353901722f10efe58583bf161115563858871107a3ac4a128a170742333c570453f902a20f4758862d284a1b041d583330a7e29422a3c08712fd02862e580a1239d151633d8ff50cde101404d801a84d309a433744dd88f200e2260c67b0c39123e0bb81791d71066e17486d7033511c633d85cb1bc20ba21f9c5bf23ae1b1a1f4cff900490efe81a88770e762134438883d0de2186c81e93030d0e112c31c4387a13200921c1c5cb230a077409493e486e319ec23a84db2965056e33d815a86ab04d49b142e988f64b5a123c67b0bce43fc887419b8b9611ec26088070342490c3e9410d8b9611ec0cd85b281d351bc68740d5884e2e12005d387031100061159357217e31641df85d10baa03ac172830120ca1eb4000800b0ffa222c2388c40814f1c444c14025804e029c06a87091596009427985d101d20dac1b68a0b06aa160481a8fb7111a21c434283af1e0e4f5c53940e981aa029c5658709004a13cc2e8810d0b023edc4468685075e4f5c074410d9aae4aca012c0d5014e2b2c01287090dc6091c2bc810d06d60db450589090afe48dc0358e7f15ae3c446408f37249e106c6e7893f262a25c496a838284470ebc8d2410d814e1c2401282470af2) (ReplayFast.packedGroup 6 0x47cc2bd87f5105e21648be84630bf61aa403080e707ce07ac97f40cda046143406a842f019a0ae4013800f067a151c0c9863305063c4c0b193f715e604ec101932307464c82101ce6d0fea216423186a907ca35720b1c0d5001e0cf4217850d0a8e064c0b18ffc8327197c7c54163801e035419e842f0a1a151c371887f21da033415c83450c660a0c2c78f130af208e40b093a527ee09d473583af0f221e543c590070f9241bc86383731a6644445c340f18dc61f9c4428841102e40f45f4922d164d033600780d501e2009c2c7820304de064c01380cd143214342178027017a1c4c147828d1ea224a453094ab02c61b8c3f391f91ffa210440487f3209e0b1457f86fb1649080e2c7832102c24e949b293f70da650c444a93c71bd2517409284a282c71b8c9b8939123f22ab2078c0d501e20a0c1378579004e058c0c9c7db1512092c212842304f22bda0b1c0cd0dc647e43f3939110822c248278aac81e3003c06a80f10a1a10bc1a2816106424e949b2858d27ee37a48a3833d0a8e39ac7898ea11db63cca078c0d5004e03c403a8177009e05e40b88163052a0c84136416386be07641019431085e1c1c19093650b1a056401c82150cbe111418d40f18532003c06a80270526094c078870d0cb6064c3ed8a891d622104128831f02c509463718b770fcd064e0668ffc81e30cf49948ffc81ab03540c980f101a9064e2c88321234503560c980d50b05064e0a484ad029213ac0c98ff904a204f479e85870f32101c70b80c3088e02a408b45479f524e6c5fe453f849a0b521b3cdd904d10946096813d1ace36144a3825083270a140c983668a5b1b8c3f388411d6209ec59343679ff2003c01392d5029202f623e8367017913ae0a483210a46161c2978a190ebd0d9e37187e7108211f4758836708462a9a259c41b08fb1b8c07291f9157d0d9e12c862918a62c0a0a4c5870b1d040e31586bb21c9039637192d123f22c9a066ca9b1502482405fc4fb02ad02f62118bd2801f003c05e80e5003a009c1b38c39005a02fc0a4875c817f0074017802704da30e405685c3017e15e44088f11095a129408140bf803a00bc013826d187202b445d801d005e009c1368c39015a23342e78161095a25543db400f86ce02f4072801d005e009c13680cd0196032405f8089010600c401680870e1213ac296857908fa052405690f7256a10d42598515146e003c147815488fb009c2b580852506233c38488f1023611f2296c0e5017a009c04283672506233c4624367817a039400e802f004e09b41b3852d11ae15fc46e801d005e09b404180870b163742296cf99015a0a842564367804e0d9c275c0e502530ecc06480d881cb039400c80e520a604a2247c2310c2220443ab8a611cca0fba21ecfbb042509c6138894e8793036c35a83c705f64e92177c25904f504a638482ef07924c8407283c90af202f409482ef087a112408d92b70f3e1c2423ec27b04b24ad2224c32102c21c1c87b817f00ea08741458fbb1bed10f62bc83dd8e0e05843ab912d0eb2178c2f280da879304a407280bd256e15ba177c0bd059909ee37192be8253039486980e5044a09ec2bc870702c20c843ab871502fe1d6403a83ef02521db41e4803908fa37da13dc0e51ff202f481a8871256e23144da8a91255a3aec56d40e5804e039405e82cd0dc6112496a843d054204643f383dd10820bbc2bf827b15d10f761ee88c48233162c08c43dd86de15fc1ee4367817a0d9a224c0e5017a1c2421e832102c2162c150814f044e4c6439b8a610cbe4e9c03a85e104da14f406d443d817a0b341b3c86705df23148ff8f3e81cb02f40b0832101ca4b54056825304da22fc2bc82ee81cb02f40b080e50b160a840a782270e6e4e9c2e785e101b609fc9d293f7075e2ddc87140e586ce02f41668867017a1bc44628a9b16ee3cfc9fb88d3050603949894367817a0dbc21e836686430c8424c443d82c2162c0a782a1044e1cdc9d385cf0bc2036c13f907127ee10ec5bb86fe86cf0dbc05e82cd13de0e9405e86af059b0b34142c4ad249e0c841429364859b3fe472b870701e202b41668446866f1a143c640e58e1621c441e80e51d62482446d91a1175909ee46d934b1531088632c943e82cb1704113813924ea36ba088cf5b19a902f6013822120a6059405e8283289a099c7e38a3281ab50e40e440bd84421d5c0b081650b0609eca1c836101aa1a0c05e811124de0a6c06d80751b9247bc145c707143237dc29680388223035411081650b060d84a1c825304ce0a2c19b8225201a172c0528eb907820e0c094811102b50cde378836681ab08840b2858301aa426419b40d58de250e4371825305161c2c4388ccf107a3ac43188987179a3dc406a428b8eae05842bc8a190eb2055414581810e6246b20aac16126ca1b4c44a945d27aa110c0aa43678e1621c4110853f0aa909ee13d825f052908861108705050605640b28621274a4fdc9b290f905fa0d9c06483d486cf361414b42218442162c0b08165029e0d9c3408e130d661ae426d93a7024a17f4367872086cf08840b0858b029e0d9c1138f990e6e4e9c2f080db04fe41c49d294311bb2326449a867686cf0884443843d08921bcc247904910e220f41b3448f90d646d2224ca4511b615fc9c8443d8dc6109488188db26f6231434384570f99))) (q (ReplayFast.packedGroup 6 0x56627d9023001e056459185811e3e2c7c4308a931189056681184b507b6003c128886105062a4c0ae816103923eec007834503da13ec35092b3101a40ec1ba8be7106a173c2e887c317e2427c71b815884a31a84007842b0af207b465685230e3a0942215c4fb08560ea4959826f17fd10ae55d8f1f157910662f98e9323e10fb692983e113c90f9e212841087c71b8c43f43dd97d2048453543d5a3564be21e7caaf024228121e6c3a905dd0e6e10792a686ab0e8c1b9432391e61b044bb431d813a03f2155c6e30555092e29186231b55085618f8681229634ec71c82b101320f340e3831c834f0c7c69d8e390796071c0d389c084070e6c1ce8af4838f18940ce85a31b0a027c1f1419f831e2c520adc67d02b625e412982db05aa022c14e81c71aaa3b220adc7b50f7a43b43be8ec9038e0a74045900a823b17240a191b728a902fe30f844508f202fa06ac67b02b629940cf80ae817f10ac20c402f80d6258421681430aa5004e74484330a9d003e0178355005e009c009800f2046263c1d18932805f00bc82990230026003c06a8013005e0324013800f0dfa24cc4e981c913661094125402f817e004c15080cb019200c4016801d005e33e42c581611d16164ca2e40bfa046004c00780bf01ab00c4016801d005e3a2c79e8323136502fe14180cb01924fdc1ea93a48027004c82980bf0026047406a8027001e4ca49028203042a1a042129051085e105c6839196842b004c05f811d004e003c9028227079e085406a820302c605842c5873702fe128c9d3811b26ba173c73e43cf8026414c1e740bf8026035405f82bf82aa009c8698a7682ab0a0c0ae870502c2162c3ab843c828f1a0418f86b90a06142c0a38d3a817f02fc0aa831f00261c1c0b0858b26da1c841b1814f028e1cdc2ef82270a2238e20aac3cf0026047406a8027001e0afc5f483dd161902fe00780d5002602fc1e7815507ce047434086e3174a2fa45c383b70dee36a45e08d4b221505561e78155001e004c1f3c11d004e0afe21286e323f20f9c59341558026047432f80d5001e2e945f48beb170e0edc37b868727264694352889304a613a42c5884b0a7a49bc8af82bf02a90f9e3718ffd110a0cd441f8817124902fe00780d5002602fc150811d02320cf408e802708f90f7655782978c36111a05fc013023a009c007829715ea2ca45418ae5076e0a8459386870dee02fa14bc00f0026047406a8027079e0a5c5d28be917d62abc5c383b7224d0f3e1508012817f215c99d4013817e0d54009435f8a762c321aad023001e4adc01390990517391457283ab1471084e1098a83073e2b92109c3a9073a2a52009c00f017e035400992950642084c1458323884a1b8c8fc93910af62fea14bc42508f90a2e19082130eae4a54a1c86e317d22f8c37b8da9178219fc2759241095e1ad2109c0270b5228dc072807504d9004e00780bf01aa009c81181610642004c32f8213272215e41ee8449023614b41299439053601d4145421397d22fac1af8be2802702fc00790230eae0584383834507b60dd43e380d505063eec0ae82130af24e440094279844a0d520acc42f0a1a0cf42a38e6b1a6650ac2fd413b8506058495786cf28621c1c0ac815d0f6e0c8495b9023044a0d541e783231465004e3718beb17c626b44d884fb23ee40ec3e689b903d6174c00940cd884a09e205fc00f004e02fc94a80cd0276035410192052652095c2098215052e2bd49908b0307ce470c9af93ae852f186c19983a3264643ec5cd40cd819a0a5c196c42523690a5e0668425001e02fc94a8257004e2fec1258b26850f15ec155425782c20a0c32c8a330c424ac49d2943100ea0a5c14390aa81cb19646bc40cd81aa003c05f929517c62e942aa80e5067a033414a8be909d61bdc3948897082620d452a94190422115c2fb40cda52a15540138b0d155e033412c8be909d63ac437b873c81cb003c06a80bf252a15545f18027161a2e9435080e505720a545f4861b0dee36a45e0841314aa084427587291122226444b883d0f9e1f8c41a862f07da17dc129832d04ae3b4c48d8fad170d15561d788a1279113ae2e785d110562f6a14ac2830cb228cc133829481cb4a540138aaf019a0392110c31f1a7503363828283044102fe06a800f017e033401390230947109410140cda0460332223c2591b8d0c6e27d826e819b033405f80d506350d9e02b80b68637003c18d842506cd0dce37b86870fce21744bd4367801e2f8c5f4835f89f61b8c137c6870f9903363cb8283017e033406a800f0dc64d9418d86cf06be163c7598579084a2e941378be286bf0c6c21286e3174a2f8c4e48aae863710945f540bfa04602fa13cc6e3110a205c3f388410c561b047484275a1be40f2128c16101e24aac1b3945c81e3189484140bf81aa009c00780bf02c6080c078813b963a0e8c5d740f1804e4ca415c80f1074624c409d40f1931a04ea05fc0d5004e003c1288275017e03c48da8bfa81e315ec07840bf801e2f8c05f8be884eb094406680d5001e09d437187e710824df42bc858e84eb0a0c01386e3174a2c345f184fb26022abc9b2858f077e15e4137d09314a9092e2bd824a84a3003c5fe80d517d615ec0138b2904971b8c6998335055508565db83a3164d080e5d283a31619058e5dc83a3165104ee27d8f55136e) (q (ReplayFast.packedGroup 6 0x45ac0788039004e2c7484d811b17f206c41d581111076211487687bf02522ae4341813b16ce251c24c413b85aa0a741568381171504a612c811980020ce41868b668223148c0138b1d177e106c5fc8111209e2ae2088c0f113a61a0c2e3852322d62efc2d1819706aa0a0a078c12d213503961c5832881c300d400940859ade11446b9400fa7ea0e4a000c001001e044400c800f810a0004811800f124626041b789e2810b414c07286fd0002021494180c9001e248c4b389e3138a0e740e486f101c103968298001010a4a0c007892312ce0e74000800f2046278c4e289d90de604a4070d1a1134d00060138000816b479c972408f848a14fa000c0e100021a0404780b521a6171431c858b082e4d94390814704fe182a05ac001011e038434090530b164db40b082a11432053c44383fd043e06a408c82cb031a38e2047c0e5011e000494a80e1001e02d489f8ff9052a104c2c0825120c62e5c82484f5084221c443b8879102a1fdc41a854308c64ebc08d80711221039605a808f001e03840009295052a418c844913f0b0241244388879102a20d40728b9727e64c1457785cf1b12094421085f481cb003c0009295016a023c0708295227e1604256825101a2056205ac08f01c2000434083f707e207f41e38359045a49041e4869525b1023e0478001252a003c5fc909900024a54007832101c2104c5e884f5036205742bd82952212085459f92551f1e37142e783f317e1023e0009295001e2fe4534808f176a084459184b5240a02d45e880f104a207b419e80e481e34a540078bd109ea0c6a05ac00f00024a54070829517f22ed41088b23095a09440f68121016a03445f840b587da2792047c0e100024a5400783f707e24adc10783af05162e345918a6904962f9c090815a8003023c000813b21a602d40078bb5096a3e1c59182a1074603c209dc13b011f023c00080b5001e42b42c582a10642418c15f82510d0e15fc90b88651f6d04ee00080b5011e48140078bb5096a3e1c15080f186e62ffa047c155000303c40b0808f001e1c24286813b1ff210bc00090ad172e094420a84211106064c96f8b748003023c384800f02763fe40f680f1085e06c428680e105724adc112900d075e00045fb89dd13b62f3c82c888d068213bc27a85d51e9a0c0c76240018e1207b4370903510e2000458b8f711711000620a83db057240d4809905910f2174c2ea868d106a17ec81a88770e7600043548997133241d209dc08f001e04ec89f8285256504ee047800f0e124adc1258a49146103c6190924f011e1c24070800f03da03c409d90ad227e13ec007913f0b96058480983bf0b9e174494e8d8b06c504ee0528321256e0894806827902763ae41c1876d01a903c6190924f011e1c2400781ed04ae003c0478321249e1c240f692b714922312000c4f90de21c2c809887110ee21e42e988050e7620d400040e59f264fca047c0e501e2408c0078b23176a0e8c0b08f8717f22f4427c84b501c20ae41a2850d0856057429a857b1dea10bc7358d33129a023c8bd442b801e2c8c5da83a317a212d4108831b1fd2094218dcd890b9e2202078c0e52046003c07880e117f22c8c5da83a302c212d47c383bf253a0c6c5ff40f1801e03948118321249e12d47c38bf903da13ec07843fd82c2298453a817e87db40ac3e04285a0ee0ff452140e5801e0d141ed80e5204630045fc8b2317a213e4125828514d2058411283750a1a0cf421787c31cd63b1484f94a8850b2f9c5fc83ab1fd1092ea1c824a81cb003c070902317f22c8c14294390eae4adc0f680e5014a0894806827902760e0c29580d481cb2e345f38a6901ca2fc46e488c301b6027491091df11d50d661ac836086ab15942664203840648e4572425184a22f9a12bd08920ee2312078ca6922662ed2070c0e104ae0a840078b7904ae03c4007842b20c615fc6ef4155a1a60c840aa82bf14ed03c612b80e1001e2de405a84b5164602d4007936d17e20c8415f8be70a36162c0b0814f05420d5408c8bd1067a203499e881b0a8219e4078811b0366063440980751bc50d5600780b505422ffc5da835518010afe2e08daa84af038412b82be859b18d439342578b82164424740e184ae0b34070424b8496036212bc0e1001e095c5bc927708550d8e5d3836f16210a0e2de847b0f610566844903510f220d41418fdb02b10a0e1b7812124022e9a12bc00f256e2a4c95980e082b3279458840e1a046003c0708bf88293490425b40e58242388470440e1a046003c59181492046003c55e83a902b23004373824b17ce0394007825724aa14ac070831f0e420ebc3bc8bd11fd243949a78a6881c319e4007825724aa2cfc07093611c450396811800f02b230041b18a370cb20394141805114650d8e29592b70cf203848e98e230eae178c42380da84971bac2dd824a8293408c0078b230dce10b48119329001e2fc41f681ed01b21c1c0a4836324aa2cfc92943eda046003c0ac8c012652003c5da8739105e0fb412b9254885b408c0079439085a03640f6442d801e2fc42e88abd07521b9c6db424b849632b20acc159085a0b36811800f162e2acc1d482cd146110b60ac9023001e2fe2215c00f059a09469788b9e82bb29a47fc8be682b305640ae8581001e2de4462415d82b2408c007932909f612d45da931d1579) (ReplayFast.packedGroup 6 0x146c37c83bd220a1f443ea87d7109e209c44c86190fde1194472866e825303545f980a700022dbc1ae85a117f50356053867d01aa24545f440d5814e19f45ff800116de27ac29a8219164e1bb45478bfb0df20ef40948c0304ae29ac9d1825304d604ac1318e0b01a904ae33e8bd3224a13e4352868503de258c095808b271d095e1de86f90dc60e8463c946d0fce1c5c87288910d0a21043eb85cf0702471414e8bd30fd2264a094c219164e029c33e86ed17fe1b8c0008b6f1eb229ac1d0946d10fe1a148768d590251086612b85bf17fe0e74371800116de1c5c3eb82192236441210cc39d00022dbc18a8219014d095e5ff839d0a6a1b8c0008b6f062a029c1ee871704331efc3eb833904ae0e0205ec6f9077a494a053c0a714d62afc1d68219003202f45ff42198432029c5358bff004e2afc1d684b32665086610c8bff014e0f740008b6f061a0cac5f486e514d62afc1d6937f087d029e86980a717fd066e2e891eb1182400a053cff917d22afc00c8b2707521b9c0538bfb26fe449414340a780322afc59383a90dce2fec0008b6f13d61be413a887f171e3ed40cd8bf3282e17441d790030d0a466413c80a684eb1be41de925321ca2fcc2e7847b2771095e14e822f84a61d3a10cc019164d02b62129406810b00349c240318dce3dc200ac027002900766ba82190109005695088af085e185411786152542183c38e85c504ae02b48ee88af003a14cc2dc8fe300621394384801507e209c60009236806314cc27280ad00a215fc245822f002a0fc40008fca803b007401888530862467c2994257904a4a8430a8257133e156a12bc257115e4a8413a833d231a09c4129860f0b72171430a82830462481413f81211196156a13fcffb04fd0a56515812116b50a0e90e8283280e050452f86c1075649fc317428386be09fc42287bf067200041868b5a84ff470c3498be884eb09d459142579266095a13ac8af04e2094c30785b90b8a4a8419e8a6917e22f9c1d5851b0242150440e87bf067200041868b6c84e34a84457842f0c1e171438e86150d72197419e827504fe3be413882070f0605cc16d9011032638ba13ac6b90cba0cf421782750a66467c018855a84eb3d3477b878302e60b6c6fa82751c5909fe95088af0c1e171438e86b90cba0cf4217861508a209c47a482071de61e0c0b982db1be238a413ac2c5066a2a0a138c60f0e3a1ae48cf803104af156c30a425180024202125c7490121090626c910084532bd490291ed1435087e0008f828433117422a8f6c83b3000414441c996e20e1c5b54193879e2a0a0c6c3f50452036a0adc3d52356286a0acd143091a472a0a3c3a92005031600083d0814319741b0405b906e2a32028c0f32501007e0418089096d005e0008024801b090400b8de907123b34086805b00ae003484c80011c61005e00f81470cf23fdc00b82f70cd63cb430e883107e200040504017802e007c0a386790482043402d80571c56031415b4017821a017c33c86b500a204340118241004e35f4146801f028e19e47fb87890cde1b5ca2a83f1002e02860138192803f19e42e5810d00be015c05088eb0972015c02d801f24ba077c10c82b31345014602881478b8a0434113925c80a3051c159815b004e19e47fb8241010e04345138d7d113e008c0288e2b031a1c6c2e481591e7242640e4821f13224d1c12586950cd226a40ec838f0aae22a2125c0270cf20c249fb8192843f134c27886b083931dbc27888ee832f00047f5418d8482009c44f8d7d1c56043402880230566056c043925d03be07e40c686b70d2a245a0c9c9e9246e3b849a084f2831b009c51386790f123ee44d4879b0cde135c36b86d111de05bc2bb415b810e172c0ad9241033205760ef810c82b719fc050810c82b319e4335837c828f09047bc82b6821b0904013826c81e306241c940d192be11ec0788b711e722dbc0868a2b01a22a341d6814716da186c089815908222d6c20d8525118d051e0a38b5b16da05660868a2b01a22a341d680f116e211ec79c8b6f0c36044c1f34147821a28ac0688a8d075a03c45b8847b1e722dbc2a8841b16da186c089841081a303c45b8895f01a104360788b710cf6257c85a8ad501a22a340ad889d16ce11c459a839d061e11ec0788b711e722dbc5b6861b0dee044c75d8733082220bc28c841b0a6e44ea078c6a102b228ac078814708f619ec4af9383021a1b2c2ee85db04e215120adc61d16b503c60788b6716da056c8f98b5a82b71a840ac84c1145505665b88b6d08f606c4295815d14ca38dc0ac85cf0836056c81e829d0fda2dbc30f80070e06063415882b5071e06949838a8d12e21bb40898b5b29422b545138d4e831b29940c3895f166a230c1418d47003e166456a415d8dc6257c420883f0fce36941d08a8d0aca2cd20adc40516da187c5b7827523e105665328e37040a173c23d867b12be11cc80d88eb09d203d406d907d20e62dba0aace390db203b20a7c6c30c0e1fa20a3c5bf0cf611ec174880724861b3436b85fd0a8904ee211886911f618c2094c68105ae427496c8673093e4b3208cc535263d044e12c802715a9044612c832e821b043408940f18d0a1a1c86d8b6e8053148c84d8bbf17f2046c20d8027163a044453383ab01e2094c08c80290f7504462918db881e301ac4e985c70a46))))) (q (q (q (ReplayFast.packedGroup 6 0x3182064c21b0319023e344800f9ff20004007813f050a12d404b80f7065e0074406880b09ea108c2488465001e04fc0008ff9050a025c07b832f003a00946d481970e0613d425a8885203e04b409e811b0712148c375808f076616ec39191230c9e2cec64185cf05920c2c114924b05a5023e007813f01ee007404b80011ff20a14096813d0b0e36a4064808f032d032607686d908ed023e38180010a461bac0d2854b0e3a023c1948e5901920d5c6fb40f7801e04fc04b84b500023fe4142813d0dd63c4488992e1081a4894150873910b225d40cb870301da387a016c4070871003e6408ff90002148c2c385170a5e05440168dcb0e3a003c0c2817f00a6057c009896b081a101c07b90ff0cdd03de2b692230daa0cfc1428097032e36a400ec25104fe2c8a007c52f0b0e32047fc8523001e014c07b816d002608d420381ff0ae9003e6408ff91c6a48bc820852f1b9642a428b8587005a0e24000852329720f5c0d485e7074e004c203856d24461b5419f800f050a025c0cb8da9166200721c4cff90f06161c1df80011ff21e0c0e985ad0cda04fc04b83890872101c20693811af6030c2c3818313161bac00e83930ad203b40d24393827e0a142c385231d9e359491186d5032e0e4c6d48b308713161c7888e17065e472c1ac85d109ea0e247d043bfa66214ba1d3c5870a46008c8b588ad0e3a455a0cfc19f15c90a16902802505090e8601c893f24610e3e9c092e4871b022426e421b84360fd21c5c3a9052d0b06217843500b20b021c4c38908b6115c6c843899f1211746bf402d805a498a1c1c5c9110240ec107857903c2458c045936a86fb017c3a54373801200041c3819686cf0eac7fe436380022db2016c033005a468c8b740e193ae469c07081a886c3174499c435b877a4c9a08ac00120cd035601680d481cb045407240bf8a4602fa017c5c9005d032e065835a832b00ec0ca435f8002298a13fc001249109ae07d827e8217042c13542b7856e2ca21acc0011dc10d5600093a086831bac48640af8c3e02ba0a7c3b7029d074634b84a8825707448a540c78256031a19dc73b1012210462984230c322362197c00109e50c86190902316390c863848b17063700041c384f286131b9c96942c9859222e2181c02705410ba60008b2f004e2b74811836b17150b2e61282659a26113c683425792f2000459a4087810e2a3211cc487074d0696930843882b317046d1410d852a2b5204bc00113d100ee238803b0b7a19fc72182cb08f6025c086888f25ba19fc0ac91df0961056633f91df06ce12e2094c081098e09e201dc03b012d044e38f86cf0721025e33f85bd08f609943ef8441080a19cc09481a30dae1a5c05d92410b5e025c0ac408782262db201dc47b0cfe16f438f80870cfe16f42cb84870d9a48ac2d7803b228612e428085092482393c00d82dd0d661a8432c8fdd034a32946768ce31976337c11c82571d1906960d28cc3186a33046518f430e92024a0d2c1a505d242cc61f42e984720ba43c887ad1d1a432462642e98ffa43a47a180931885069665c8caf1956133c3f5403b8d9a1e841c685bd0b5e4b5c91582cb21fa069428285010a1202dc7478e4f0036008c01d82e907e208d2174c67f0d66218c1748ca11926322c64a87f119190ba6350886305d2337460a844f19bd0ba61748cf1183634546858cc103d20204265877685d30c0c174844f181d0c0e60c8d0919fe33bc65f84cf010207a43bb42e985d2113c61342e980ce1fc42678cc3197a020413c41a58d9a4b5c37586ed0f420694a5282cb21fa0e342de80870cfe1a842cb848721c212c407980970d6a1ae411d82b500720fe41748303061242e462d845318ad0c2660f8c15182e307460d8081097e019c13c43038e7e1d1c3f2873508de338c43d8cf485d3303459e8c9a8597384c2b240d181a22d7a15fc69b13cd064607a819085530aa41e18394828b0edc0a242b79642086610c8709054300045a1409f813e0b5a117c2bf05962e7437e822f155202841508bdc845f000411783a9075a0e7c5828a4d268a2e02117cb5305d22c1418186e7045e0adc5ee42bf97c600045a9836b057d0c0e1b58be285d30b2c00c8b9c859700045a98369057f009c58241ef8b7e07ba150cbdf17c20afc1508aa8857f1b8c0138b0507520ade12c88ec85432f7c34386e30dee009c1f88b05075e14e44bd8253073a246c5c0428793fa17c498d428396520e745c8427f8c0a4eca0c8c4ab032226aa13cc87b25e61eaa13ac5971fa509ae19d91ac84c70b1424a426198be1c7a12bd0a51e8508be37e8bde843300041c341ef834220e20cec001004e48da097d1bf1651035615d8319033a37743d1812e8013002400080271fd5029e000802a801327ac05380d5171e002434083f103de4b6410c8bfb1c82140c0c44219801203545c783f1078627ac1e280a703de4b649208bd300322c9c84c8a6b075600045b786f9075e1b9c9298fe917e61cb45f441ef80121a544f580a701aa2e3c1f881890562402c07983f6831f0aa416b400980120fc2095cd3b0562149c4fc8394818f19f415893d7018e4b92004cbff01aa2e3c1e180a713d619f4158822f0012186436c8397038e00645938a6b0756371a094c1a504c1035684c80d517e6029c33e8bff0dc600045b7831514d60e840c7812917d2) (ReplayFast.packedGroup 6 0x4cc16580111d9619ba008c0df21b21d1c39a8011089e337c67880d3187e0b8c180401199de337462a8c93002230f2165c6cb0dd61c6411fd499085d07ce02380dd042e1bac6528ca705c61484655844f195210bc24d84a7195e30cc26381f318ca05bc6ca81e9191507ce65282e303e63652023c23f042e1bac124804718420a666738d0f089e340c21784a7090e098c62340478dd6093c60a8c1718360b8c033844d183210bc24d84a7090e307460284c7008e038c162888903d207dc60687b31845093e375845b08aa33f466f842f094e121c1318c3e8493303c6558455196508fe06e82170a41075e375837d2915017638d8719088251f402e81b304c1037612480dd0512309467d8d2b03ae349c22a84411fba344a0ebcceb184a085c65b82e30c1a327c0eb8dd90ac2346c63b84c906e1075e6128217196e344c11f826481bb143410b86e90e32037416d80f5094e145432f84d705950376243871b0e320a640eb81131852092410b86e90a2a197c06e80f5184a33ac65b8cfb1a56312c697806100820b8c0fb82c51ea5075e14c86cb0dd21c6461581d70936197c12782ca81bf039c06f8c368533121c12482170dd212f426b865f087a30946758cb719f634ac01e80e3058a018417181f7111109261448c250492341c132845b0ab2349a144c6e90cbd013621f8c19009a303a124c6e91fba197c10b8cb719f6344c3d9823f984a010467582e30e361bac38c8c9f03d208fc2638d1b1336102424d8c4b28420044130423f984a33ac07383d0842f094c274823f0512306410b843b09ae11bc38d86c90dd21bac376801d04e218c442187f91036117c2bc835503663154a0383591e0617640b38610842f337407386ed0d961b2437486eb04ca33f4146865f2316115465f86330d0a340c170824928520fdc64987870542007413883eb23e60cbc10b860103d63412144c6eb0dda017ca3e828918360a6444782b9085e121c2234289886e017c1448c1d07fe131c60a947d0e361b2c36486e90dd61c64376842f23be121c15e84a7111e0b5c6028c25051a462c60886851a7a0bdc150801d04e247cc197846b129e20042a644378dd610bc3768299111e0ae402f947d0d961b243748487094e125461b84551896311c146865f2316092461a863318620fac6ae429980be42f2144c6eb0812126c21b423f8dd21bac376821b07ee0fc40fe80fb08c60004a4d8299051a08fc17c82892582135c06d429988c61b2c36486e9053211bc26b918a88df414c905446388361c6c38c84db08c6119ca0a8d3c88cf1ba437586ed0435118e22490532041112637486eb0dda00741388427012d111e2538495187d110622d8d06887f010c0208ca8887b312c78e82ca88630d2c5a2442d8dd21bb4197442b8dd21bb4936441780ba425220acc11183618dc61344138dd611642298cfd016210246eb8c56880b47ec92943fd9d4a494a180c0e3058a0c02136c3252375077e0ef826c86fb15fc1be43f38b860af21f6cb8d04b22b921f3c1dd1b7a0782160d1df0581034e06983df07c23ada1d9c1f507650d0e2c0857b17b501fe0008b9f004e09c403f86fd174101fe1a18ba3004e09c45748fdf1672186c343909710b60cc412c8b9307ce01fc54c4343973e0d0c09e8ff717490d0e0788343174903c601380f086fb160411742458dd609141be8d7d0a9d0f9e233822e858f072c16342798d96525a03cc07904f10f7603c94ac87ab01e48a043d380f24bca1e8c07920110f2603c914c878f01e48b843c380f244721dfc07909f90ece03c8ee4874f01e4397439380f21d6a1c4c07921cd0dc603c887c86af01e4832433f80f2429a18dd469001106ae2dc81aa862f29a45fc85a117190b4e34d82bf23aa51aa164c725075e1a149eb42bb874628fa13fc36b16b908a627d85fa843700742128270837f187c05c41a58dca1c5a0c6c019001d03065818a1b011a2a0a03cc001031a030403c836f004e23fa0c6c07906da0302078c70904e1035633d847506e219ba060c0c10032000403c838712a20dac49040c18182009c48340c180f200041b5893a81671b8c38b407b8b7e0c5c37681a112d20aec06a82ad1c160e8496292d680f3408c10d902300f601e48118369131902be05780ec810300042eb407f8b86247a005ce9f001501f624980da801719f4158800a80f3414c811807900f7009c4984079810201f403c807b204626f403f89b10fde209c44b80c101e225b495b895d0df21c943429417075e4f5c47c807d075202ca078c08100fa01e481189bd00fe26c43f788290fae0f4c0d240c180f201ec81185d1137901fe03c807b204639d449886e7137a01f40408e15103e3fe446483ab10fd01ee81189d080f3408c00c8931031a23244e88079045203040d08471133a06fc03d89ed18b2202c18488f90562246c71c8dbf00ae24fa03dc1a10b7e01e403e808100f601fc38f925f0d9e31f46438c2f09be03c433580f50d6908a64f08019126225b41e9839d21da0f8a10dc00112b906360c681a5803224c20c6c6e70756069447c87170f5206320d2c3ab0dce086c4d88fab0349086e03e807b1db906964e8808100f61cb44f68c41133a01f403f868b1a8e25b20c6c07b00fe22944f0413d80020e1c01387090de204f4138831b0afa478209ec00107d103de62d8c510d46)) (q (ReplayFast.packedGroup 6 0x339a002c09300ca004435086c90d9a15c48bb84d700e60014021948908ce0f6c1f883f7045a0874020817501b60b7417c80fb18d232ec6288ccd03ea4f7c83f840081f7039c6ad40058022019404986c90d9a15c48bb807309ae03ec66e80e7000231b40fa89a1197e011c68482e509a20ecc00283d081f701948bb86eb1fba101c8ef852080e7135c3758ce901f6121c0398d05291e101c8ef8c4904c632d2039c6ed19d2039c35086e90dd6010c0398d2b0e8e1ab439a8d2d05ca0c1c1ed821a81f71bac2178a2d01f63412049c6c90d9a047c049857081f70fdc2244093823e308c03291770b16135c60481f50dd21bac3769489042e30340ba8fb9180e121c9ef87650ed643a483680931832086c07d83f1043a010406d8c1305f210046084093982a1baca47840723be30140498c0e842f305437486eb0dda083c1f583f702f601fc00e8425082e306208fcc2300ca1c6c37486ed023e30840d98c0701a6059c60686110bda0cba08fc16b02de0fdc08f41e9804a52ea08fc6ed0dd200743758271023e301c38d858b027a1094a5d8c19204a0782032c06503d2085c60494b11841085e00894850e321ad40f4821700ca086468e816b0162316a10cc011290a1c6435a81e9042e019436486cd08a6116410c823b1aca02c462b42199a0615840f9421798e645dc11d949c83e733f46808453183107a60f4821703e607d468f84591845085e6728459182907ce38c8011290a19640a591771bb21ad40f4919f07f200dc03186a103e6307c6118c1d01de122410b82dd05c20764608421789860e4c1df88010ba211a20f9c4591a3e345c2648161078633120f4c0110e321ad4a42814b22ee467c01b823b0cb2340460c8cdd1a0a130c0fa83c3197e058617d81d880cb1b24366857900ca052c2b8406580ca0582077d40b01de30520b0c011183e05840ebc1b318b5058638c86b5290a1b2436690cb04763592032c71b0af2183c22e8c23181201940d98c0701a7059c1fb40658bd610b2008c0d305261bac0eb8161183245bc21780110e361c6437691df00be00dc204888f096e0194a5294ae82c300440eb8c1f02c21ba437586ed0896306c612865f0c82309c35180010542087c84c8425004a2faa0ebc16101a6004437481e9198a0b840eb8d012196113c68e8d0d1a42197c3198d010086502c039873f211e09dc1a7856118e5075e00880d303d23314a05871b0dd21bac38c86ed085e45bc690865f0c66075c8ef805f006e102444784b700ca0b3ca508cd718b6434483c825a83d3058406986eb08b2114c0f48cc9197e3304217948f20d608ec2438c351946332c17286a3216507a6229845d08b2058400886e90dd61bb40eb920d0cbe18cc0f490f51a0600043208d090d460a8410f909907ee00940ba812f18a907a638d86eb0e321bb4217916f23be017c83580370812223c25b8065059e422c6688c5721a241e48b241d781a60a4a0b0c0d300221ba43758ce5182a32eca0581610e7e423c22c845319ba337c675906b0476197c6528f1923e9058622c8cdd0dd6114c66f8407291e375c86c40d382c2034c144829a838b0fdc84c92c282c3000406986cb0e32175c520867081a7004437486eb0e321bb40698161038a309460f86470c860a3460d8c2705b6303c22586a318320adc150916f00b20cd484c9490838b058415c80d300221ba437587190dda07143238643051a0b6c70c81d71a46343417284cf089e11549758d0106f60f6c1f2842f0582266c39f8271090e0fe468b87e5259611a20ebc6e90dda114c68a82e50d464bac1ed82a0838b00440698d21038a34bc3268584838b1b2c364868503ae19420b0c0d3002207140b086470c9a348469781d783ae483465b41d78d460b9437584591a0e10bca4784872166312a0b0c011038a034c2c28643051a38640b08d1508a6348a0b0c6cb0dd61c640b08d0d089e34041bd842f0e82121c8748093188a266c33741618dd21bb40b041c581a6004437486ed184a307c321828d184e303c0b0c6a3043e037610c937281a700446758ce5182a191c2298cde808303ec49c40118022085c374804101a6197c31980dd1842058460c844d0a42306a0b0cc0f1842305438d86eb0e3210bc2538487057a0b6c60281d7012613fc283874d26de43cc06d827302670be460840dd8dd2085c02080d30cbe14843758249049e0a62069cc25196e349c02e824e808f19340e2885e8083004402380d3042e1ba437586ed00020a6c1fb82930cbe0a8400e82710c86191c17c80dd1eaa0cbc3008cb519d23444696804107ae078c1ea40dd8002173c8c89176808f034c0088217184a162c374865f008e0a4c37486eb0dda191c8bb83f70b9e0a8400e82711eaa0cba023c16107ee0a4c17c91908023011c00880d382de04ca008c0470022085c607857901ba0a4c1fa86eb181a52fc03f8c1703d230541718c250dd21bb43218647184e306c2678067003a0cfc1619390802307cc02380dd042e0044069817b026703ec3d9860d0a2a135c8bb40d382ea14841fa86e90dd61bb4099821b0596337c0698cfc85970b2c66d8c8f19da31a426782f106e10b2e030837b0e7e034c6778c931a12133c1e940d38dd61bb4217916f094e52840d8837b0e8243a4020917318761d44618401183e6011c06e82170d961c640b7816b0a42) (q (ReplayFast.packedGroup 6 0x4600086e90dda004409e801d293600f2008c6eb0dd21bb40088083007a0cbc00e8271007e4ca4066403d800634f41fb8173007900fe00180750dd61bb42338d03085e10d405284a7211600f60588c5c8023000c38c8c47007a004416d403d99ce000400186e90dda00f465982c5150610ac19a83f702e6317201ec00300230a44693400580061baca3f4003800600142b38042800b010401e803f08aa116c22e8011000a14146864043808200f401f85790006004402186050305010e38c804a808300f401f84550af2000c00886c90e321b3402085730086012ea4286b50476432a021c03d007e15e400184550082060401e803f0d9215e437586e90d9a000c22a80410ae6017426c80110dda0d540c182252116218a020c1b30dd61ba437685670096315a01fc03d00221ba437586ed008200fc60480430a0a06cc603804b81a60d52021c03f181200f400186eb085e30642268567183500fe01f8041807a004438c94850d6a307c2288457183608ec60c403f829600f42bc81830002000c38d86e90dd61c64376860504d60d5498f82bd1eae0fc41a78132807b000c008803d1842010c60d803f1832112c1fd8c25183e1364356855d2912302423383f707e205d43cd8041180e0be4609804b0202304420a823c807f00f46108003007e1574604403f8dd610bc01e8c210086306c0338c1500221c6401f804d00c2129c02c899b0d6a307c21a80ef00ca01cc17082df182202046094073983a12fc60a86cb0e3201cc33a800309ce121c00886a10d961b3c23682f7007634d43d28247181a17a40f383be80e7000c00886a10e320ae491082d50712078c00d40658dd6016421a80110e3210bc25386b50e360af48b780030dda223c146809d014a0b3c60881252942304c60b8351180d0186026803d0dd610bc00886cb0e320184a4c86b480c33014375842f090e305400886a10e361c6435684b70812477c60790b305be19ac609404d807a309201fc8b5002100f6375803d007e010c6738d03085e523c2038487188e477c1318cb280871564001403f807a000c01f855919cd00fe001803d08b200fc00885591a4e1ab469482e500861a84026403f8006156468e403d8006004435086eb007a10bc132800508b2010c2278d0d19be09ac3568c951a2a0b943c940058dd610bc00282650006004435081f319ba09ac30093b30d5a324c07a8d09187a0b94091403d807a00fc2278cdf0022099422c8d0d0d5a345417286a1089e337c021804d81f60f6c233403f800a0994001801103e6337467e860101ce1ab4684855d05ca133c636905d190a31b466e80110d5a3424172848700061a8401f804d195203ec1b890b307b6324c1638c3c807f337400886ad1a120b9407380030d421bac376803f187a015c03082b9014a0c1482387af18aa43bc8ca406180ae02dc71381cc807f1c6c38c808b11c612e201ec4870dd61bb401e8d0f19be00fc2538c3f092a0ae41628d99195500fe66f80e70dd61c6438d82bd00060044a4286b51a1a1574637803f096e342c02c84bf086a00dc0308cc1228a0f0c67881e7024a03cc64a406185f6190c0ec403f8826343201ec6eb22de1c6438d82bd00c2000c0088453007e00f428286030b4e01946cb8d1707f2131c03c8073196101e601b8c9b19ca000c00886a10dda289c18e8079024a33da039cce5090e0dec39f87e508d5019664d8ce500061bac204899b1bae477c62280fd18b632c409281bb261633da01ec6eb22de114c01f84870006157401e8ce518e6019468b84091336477c6228263196101962298ce500221c6435a94850dd645bc38d82bd0006119426384b700b210d401b80730c86019466281e3078501ce672940b0d9e05846629365228a0f0c67b81e70ef604941168c9a80cb000c27380110e361b3434c85e701b600ec04d87b0807b1bac8b78453007e000c26c80110d9e00f401d8d350bcd00f625380030dd615748b7871b0dda00f411b8fd7272e46e201ec4a701be126c37580030aba45bc38c871b057a121c00886cd0b2e17943d8814903620b740328c43007a02443a690ef05a1019606f8061098e3d0c3ff880121de0e4c16890d9185a05d40f38c30807f121c00180110e361b243668d1d19ce141424d84a701ce3464623803d0ae63f542cb803b0f623d0c0d8824a800b03a422d921280070014049806500221a8438c800128e201cc00183db01a60fdc69e816f0d661964065803f036634a467382e501f5032e62a8fdd293d000e375801100ca024c0028073000610bc065816f02ce041e68181b318a9032e66e8d050e361ba437586ed192607ac1f580cb18aa05ac30883551a05032e37686e9003a0004375803f0ec606c40f4400380220194049800500e61c6c37486eb0dda1b342828355000633a466e8ce702d645bc24d84a702de16bc67181e102be0d640d4859b18fd000e37586e90dda0194008850506aa1424049800500e6047c001810702d6340c6928c9d094e52840f583eb188e06c47f8400380ca024c00286ed002201cc28485050dd61ba41aa811f000251c40af9241019600fc00184a718a9032e16e85090d421b2c3c980fb07be032c648411f81ce121c0b781fb02ce340c62e8235094e00fc8ca81b1083e311a039c46700860004a3886a107b60fdc0b7807301f60b747ab407388b6) (ReplayFast.packedGroup 6 0xe84a4680e0807b000c1bf4011a0460044013835880230004008401780063efa008c043002e408c01e8bf1008226fc0138ee9002219f41ae8bed09f61f9c3e6833b0d0a1a745e14043802e408c01e8bf10082009c58a80111562096402192d104f6106c08d91388087009c58a825914be2f0c211808d07b1010601e902317e22f6c00880cd20a62fb200dc68728d9005e811801717ea00945f74017802e009c8118ee90022006c01e8a5f16be2fc45ed830d0242414c5f6804115620d0c21285f50776207412983f70efe0e6c6f9404182423c8201fc4272546050201ec03d002d006e00b801b007b009413f401ba0462fc481188b511562f0c8118009002236a200bc02720462c540128b108023009c00883ab162200441d5801720462c52008c52914220aec0088a5f14b2006c37e8a5a8037028452e83310a7100460008a2506d62842002c62700660ad4192826d01724942001c0410022000c3758719000a1ad401f803d00a6425400d8d1308a2348201fc0050082000c22b846707ee05cc0eb403d80221c6400286b50dd21bb46808d0919ba011c35190530541001600080410af2000c37486eb0dda03e4025800509ae01341aa805d08ce09c42bf81b3008600f462a8c9302d232241f58c6d007e036c5a2834f05f232fa026c04b09ae000c07c8001008215e400886c90e321b341fb949b043a0fc4112905308de05b40c48e5d0d66218c4618df6809701042bc80030d921b34026804b0caa119a026c00300221bac029842f233210d2025c01100061ba43768cfd1a0e006c0239053051e196465f81970c6e3422023c04100061ba437586ed03660d5414f8c548083000c020817100221c6402380030d6a010437586cb02da0fdc233823f1a05011e0208003008e006c002816d02e20fdc2338d02808f01041a3800280830104693804b008231d467380111a52011c00186cf0dd2006c32f828f253a00142718cc71a060d3c233846f03921a8c68e404b802201046948ce705ca31d400187190d421acc35a829119660a3c66391bd00ea43cc3d790c9188e528c681846707b60b9c0e24041808e0044001871900821acc02580110e32000c38d8d2f18ee33ac69082e5098a05e40bb8c9f04c204041e3404b81f218047f340418096011c00880030e361bac38c801b0d421ad414881771c3a05e4147807507ee013421a8061093e078402084671951018638c80112185013600891988037004400d404b8ab2011e0258047000601340bc8d26809b004438c86b309d2000c36586c90dd21bac37683f70542119c00e807502ae341c1b990950ca1012e0018291051e0044026804b194a32e46598c65196a328c62782e502f20d3c0fa84d100c2322a026c6c900061b348b6404b8006011c03a828f009a528c025817918ea34946818c5d198e0d3c0fa846707b64282025c047000601d402694a300960a3c00886e90dda0fdc02e819708ce342465f8c6d1a0a3154649868f05ca0d3c0fa806181d60f72026c0030dd20a44025865f0d420a3c38d86eb009a05e41fb81e1008242548bb404180ba01042338c3c80bb119c66e4041802201041728f1919950106859848704720102026c6e90096197c35080111a52339c63a8d25188e0b94268806303ea35da025c003008e03e400886cb0d921b3c147929d0cb2195c21d84d7000a3cc4237800300e2011c27484610fee21dc37486eb0dda119c1388cbf18da162481a834f01a1011e00880030dd21c6437686b5008e05e40bb83f7016203dc15040478d921b342b8401b80061b24374828f04f10046342800300e21c6c37486eb0dda0004008905308ce0074138801b0afe009481a8fb7044e21dc2e787f727da184a00dc0030dda1ba4008905300ee01d4375827108ce1c6c36486cd007a011c113801b02ee05a43088125007e42542b9401b8022011c11386e90dda1bac8298271007a000c03b84670e361e1400d81710096184c26d94a3007e0bf403e404b8006006c0b88011008e089c38d81db0f0a1ba437686eb20a609c401e807708ce1b2c3008125040a00fc217899b0a89006e0088047044e1c6c0ed86e90dda1bac8298271007a000c03b87190c2205fc0928205021e006c2ec8113046d011e375800300ea1b243668047212a17e437686e90022414c0208001050a162c37686e90022414c342871b0dbe185c6c184e90f9a0a82023c0110dd21bb4375905304e200f4001807708ce1c6c66e804319260faca5d8c5502ee05a43088125007d010e02180028083000c3758467085e1e0c61e80411926010e0bc8173020d010666e80030dda1ba403a86eb07d652ec5238c55036a411c642403d8dd61c641f98f9921523c2a008c68500061b2c37486eb0dda00440bc83f7065e007413891f305424f9c37586e90022000c0b8803d22ee173c376817907ee1a1400e8271065e47cc150813d00ee01d423385790002049401f84350812010c66d8c69191e0f840208b4480871bb437482a10002010c5a28989008231bc6358c710252318a021c3df07d63242020c0030e32319c1a58353051e36d201fc0010dd233746498c6d19de0fac218403d8dda1ba4001801102f20fdc00e813d08ce05c400084e5000a011c65f8cdd192631b41f5834f1689004600080030d921ba437586ed0d9a01dc008835507e20fdca4d812522cd)))) (q (q (ReplayFast.packedGroup 6 0x1943449481035a0ac487541f387ee08741168e130175041e0ae81730b42041a0f6c36901fd00960129486803b009400e407b804a01ea009c0250025010e012804281a3009406841eb804a0fb2060c02501810436012810c83d30094141419f804a067a043c025010d079e0128256832700940c941e3804a0a5202dc02500b504be012812e8013009400441e1804a080a014c02500510776012821283b700941e74163804a058a0adc02502b50766012828a83af00948df41cd804a252a0e4c0250699071e0128546838b009420141c1804a0cf20dac025054906ce01294ba836300949ce41af804a2ea20d5c025265106a60129206834f00949024197804a267a0cac02512650646012892c831b00944ac4189804a232a0c2c02511ed060e0128376830300941ba417f804a2dea0bcc025175d05de0128bb882eb00945e04173804a2d3a0b8c025154d05be0128b0282db00945cd416b804a2f520b0c025179505760128a4a82af0094533414d804a29b20a5c025140905260128af4828b0094572413d804a2b5209cc025161904de0128b44826b00945ad4133804a2aba094c0251581048e0128ab8823f00945514113804a2ff2087c02516cd041e0128b7e820300945c840ff804a2cd207ec025170d03ee0128a8c81f300945b840f7804a291a07ac025150503c60128a1a81df009451540eb804a2952074c02517d5039e0d5801081c300943ee801281bf4ad4212825924f10366292801080c70c7c03140d7842a069a048c5c3012101a60ae806881a7208c008402580020092065c683096e22dc25840b18b5e0042056c5ab0021007604e801c81571aec208407b80024b9a00ec01d0026162c19590d325ea013e03d82270f0a061403e804e80f701ec9ba801080f7434c09c827102361b8c44288170159007600e80d7044e17142c586170c2208140ee80550322019200ec58b044e171430b861100ca089c2e285d907ce06bc07a84ab026a02aa009c0b1176a032c869807b002229a400e8013171a1b9c73f836280f701ec065c01300022db406f8317002214ac06585bd00262e341de801d073a11ec2d78fc30b69032e0008b6d01be004c18b801101962f9c5348b8d17f200741ce8fe917a1032e0098b8d003a0e743738dc28027004c00ec0271645004e06c8abd00260074534852b01622ed419580d306121df40658be7024229940ca8187223247f2065c0130656032a06cc013004e0362009c0270026037e05890991769004e0088a6901be004c5f3851b17ce2c8c0f691cc81bf02c48298bb481b301ec34580d3803a29a459183ab17a201ec5fc80cb1fd22f9a065c5870b76149400e8a6916460eac25a80b1176a275c70b916b023604b406987170efe0eac06540d38b7614942da826d12d5032e0c3903f038101ee05881ab1769007684c801c80df01ec03740b98cfe019205bc1c701d9017e37392328083161c27640139ff201047fc89e30026001492740138026009c25a40139ff229a455e83ad01722db437c8965016e00243818ff914d2161c2918bf913c6004c30f8d81064a0c6492784b517a213d402f844505e6488c0af91cb0bce0afc23f8abd1c364fea009cff914d225945fc89e30012004c1928319249e12d459183ab008202de5fc8bd109ea3fe44408eb509aa02dc600405f93c6493c5e88ff914d212144568e1b1579004e7fc8a690b0e148c4f180631b9e18948418e89130a004c90a8bd10836017c71c84f51caa2af425a89528173036472f8d88816f006459180b707e101064b28011000201045b68891062e1be41649030808300444f18ff900022db418b80b90b0e0104192924e81733fe4534818d096a192c59140b7816e426453440b7957a0ea437383c116da1be41d789e3016e2f9c87285cf119a211c4b289430902193a05bcabd07521b9c1e08b6d0df20ebc29a90e5101a206c829896503da00ec19e85f481630f6c00ec027003902962e1806480d701ac21c400380061aaa050c0032715027600193888137000c2af409380062a3a048c0030ee102360018e5a8117000c49740838006465a040c003233901f60018f9c80f3000c6fc407780063caa03ac00321ad01ce0018fce80e3000c126406b8006102a033c0031fc10196001871e80c7000c36e406188424d2202ec5bd0021012e0019382804b009c030806300ba012c032811b004a1c240ce836f06da15fc0339201002211c40a28ac280cb04f4012822700ca3ae4384819d00cf36741af406586da03c42bf836f206a29bc07f887080c7017409e802500c6250402e813d00c6012c03f8d9d113a1c24013809680c70174025801100c201fc2bf91d080c30fa402ec04b004e0942025c38720a6012c89a858121320e1c025836b14520eac462404d80063aca025c0190096414c1c38b21159e1bd402e870b10f220d419084fb12dd012e00c805d00320e1c0268a7d0dc222d458f904910e22054025895a809b00641c3892300ba22d458f904910e221e440a8835009a0c8434083f7108e083c10e85fb017613a435a405d8b02414c190404d80061a045478011070e0bac1ae8afd1b5a2c1a025c0030cf237e430e8f590b962c1c0088dad15f900ae158867d072204dc01582fd069100468118011004e42641ac404780060532021c6850d0e0c6a020d1a3006600840359317055a) (q (ReplayFast.packedGroup 6 0x1e3c211929108ca166c049819882770adc3428687027506fe15b922922421a1409dc009024a001a069c06101ea01b406982b70276083c0ad82ff0b16185427489b8827701840ad87390fc203d4a0f8001077204f2069c03d00db018407a815b01e20c84108813b037e22cc43f8a01105e207c08d80d30ba22794802806d0af21bbc09c41bf81e20c8403080f502b621b40b7413b830e04ec0df81ef80ba07a60418010837f0c8403080f501e222cc44885d103731e3c0ea41a3a36a002209dc06101ea03c419082111166056c3f38809105e061c0b780c1027613d47f7413b8642020c09d846519c1068606781d4833f165c2f340118b6200420ccc5b3002106562da8010827716dc008412588f60042076c4810021036e0d180108197120c00840c78342004205fc5310021026e2df8010813316ec00840938b720042041c52b0021020638182f280cf019c0f4406181320adc0308685010200549eb4081896a026415b8681020a052404d814501060c8409283b700261ce43f3887f21ca224442090ed0102053c0b7800f132604e2041c099056e04140a48145076e0184342809b0d0212d404180f110fe207c876808f012604e4008819f0a360e144e585a480c3026415b80610137005c0334061824a026415b8105029212d4009942500c1026605f84b50fce026400981950cfa031c078809b0c3e0cec0b785bd01b6159423d88c30f9a0514274946d2036450c065813d00b20d0204dc0bf096a1ce444888591092004c15c819100121bdc30d868704de18ec8f88f3b01361a9a063c09903de051433e84b5017e21fc87680ed00860a7406340ed813207bc0a280bf096a1ce444881f2813302fc25a887f21da19f404c8043053a0ac40a280c787020752030c06112f50266076832106ba004405f84b5002604e428d8739018e0262076c011017e12d42e88739112247c400480ed0d0a400c092c6f903a903b625a89e7028a02f40ea40bf802e02fa06dc6850d0e436c00440bf83b242640f0409b85da07dc09d83c8813322440fd402f864200bc040c5cf0ba2034a017c2b7064213ec25a9073001200bc040801106420adc0008ff9027a03c473f80988103187c23d868b1ff21c0c740402f856e0c8427d90730012187c33d802f002211ec0df852520fa29943818080805f13ec8398009096a171c33d802f0f9a010c05f87030a4601c406d402f89f641cc004861f0cf606540ad81dd000204f437c90190d0a010c8cc8007056a1194017857912ae14646fd809a81b706548e340d7828a0e7c06640c78cfa0ac400b8043284a0f8c448881f018a11942d281871c720e5418f83af264e04f2062c0ed1146187c1d79179001102660a285d1056219f400b8001008604f437c8725112250940094061912204ea00bc2b1002e0adc0828015034e228c9eb83950cce066406280991c21005e33e82b100c2069c0218001027a1be405b861f01da119400b870e816f246c12980130d42002411180c680c342640ca80d700c2119405b815481af0524448867d05620654021922901ae04f2030c195024a00444108060802f20840ca81250022005c030cff902721fbc8f581870642171441c4017904220140ca812500220ac40d380f1002e0c8470a8187037238e41ca82a918821b641e2816f1d3e0a8c06d4017900a0d7400b813900c205ba092c565024902b639285cf0ba202b20fdc14503e70d6c0eac001027904ee1d783b724520514110813c824b246c0f781d504a6004c0928d510d0a04ea0eac25300261b6430f8d3b044600220e8c2ef002504960e8817102ba04942dd8175004e05bc372871d03aa00040b941d585620eac1b486f902da04140b5804303a73a944bd41d182ba04942dd8175004e05bc09083ab0dca00040b981cb8f7205bc18683ab03590496092802702dd04960ae86e7075600040b9830d024a05d40908885203e0ce412981cb123605c20e5c17502420c341d586e7035f221480f81ac824b05cc186812502e20eac37387170f7e0eac28b811b035b0ce40c7c2590025049628b804125c210e420680ec822b0da408a40f3826a0ef407e40c5a7ce02ea053c36902e5027e03d80f480eb0c3c18680fe80df03fc1b4817e80cf078408281dc807705bc12c8170802b0054344801500570414007401585621a0416a802b00760ac400a83af270a0024009861b04a6041437b806f00ce05b403f8427082218bc0d3883b03de3ed40d7872880df186c0e68321082218bc0d3883b03de3ed486a801080cf4e14004861b04a60e8c6e3402b80760414493831900ce01bc000802a80cf0ac401d81050d0200041c7403b804e013400a803b0022041434481a7096a221440b832f00264d44138401580ce1a04025807503a2024c00b8015020a0ac416b8783013e0c7c1eb409f872e1a4490a817a80cf005c15889fe802b0414062801503fa0414033823501e6452a033ce13020a1a0403382fd05ea0f2c0c78945213a027c0ea81d30396090c46880351bb5019e7098105014e25ca00ac68100ea019c2ff8609002a1ad2082d0531c261a041f883f7108e07f4082812500020fc41fb81fd108e42640f98e130d0201940e8849d248206b460585cc824b211c84c83f11c261a0409292d90482074403241f3800207ca0fac5230b0e488a0f9c3f11ca21a041fb81f325b2) (ReplayFast.packedGroup 6 0xe041ad90d3030e0a7434281490cee00dc232814680d3022c069406580261f9c420810280c7078400581aa80ab061c06380cf028900de1a2918d10fe43b40068145019e061c01b83b10a3200442e78202806f04e48c6887f21da00340a280cf030e3ebc14e8885102e1f9c4048fb52452448434280090c3e19dc0098465025500ce08a80f68043009c2e485c5013600cc0108037231a09c408e832e806f009c2e580968067009c2e2808d01350086006802703c10036039800b0026013c84c807d0066008403293450356003401b832f02861b8c442883f15a617440a185c9101a20d49a1818700aa46dc107934d22c500de0a1801303561b8c12c803b0642174427a8382801b002c84c934503560084032804f00e6004c006803700c601a42088259015901a6371804a80c70084006934500fa426400981cd084e02140b6404b901a209c03140218016013c33c871d0066008403e9099002601cc02580c7011201a404181df00aa46dc0ca8111002203b433286330a2607c414081c703823c4c7a68ef710aa3cca025d3452132013c03e800b0cf23fe4025408d8ba20cba025c013038e1b8c0d5880d106a0cbc1aa9056806701f484c800b002600cc30f93450356012c773808d1b020ad413e825303823ff2025c04b0e3a42641cc893f013a031c05f409da1324d14005804f00961c740d5807d00261b8c442880d102e209c7fc8097065e09c4802851b0a1e0502025c00b21324d140d5804f0066187c03e807300261b8c032880d104e025c30e800d015a00dc21382590156066a019c0270066094c00980090c36426400581ab1b8d00ce004807d2132002c00986e30eaa06ac04e867907320194406882700660364006851b0dee1ccc01b90050616101201bc04f2132004c039817900960c82019c033006e189c06a40d9809e004c0399099073204c4312838b0642004c005909903560194a12889121aa239c0e7409d801642643aa81ab0012013c03e807300261b8c3f380d9013a1cec1508e671f6200ea088c1ab00121b8c44287e701b220fc39d811105fe399c12c81f682230adc0e28110805f00640174069924e0c6406380bf04da01a41cb42058a4645ac419404fa1a64d14009800b0356162c02741cf827a0ee40a441b58d0e00220a3c1ab0dc6146c406880b1036025c095c4270282383424b40d580720ad46ed867509c212ea064c369023d01ce023800b004e027a023d0d30016048c03980c9008e13d40b840c980e6002c03cc12309f604a2039c00b019201e4039817080f3002c03c8ff90266048c06a85d1084240b206acff900164ad2064c0790016048c2e8800b1ff201e433d81710cf206d40098133084e048c95a902c80f3002c03280131ff204cc33d8171084e026c03c81b5018e000407d8083002206542e784650cca12441ca87a71005021600583db00f6012e000804a80c7186435d819a809701f412c83a506d205cc21382ab003a0462006c00d0012012c031400d801a03a437b804b028d00360058133004e04e41d4918d00ca012c042822f0012174437b90e5075e0032031c61f015a019411785d1001604cc37383a910fe3ed403184650cde1a14392872b26b21be41d781871d3604d2031c00b02661b9c03283a9045e17447e685190d7a494c031813521320ee403f4085801604cc032812b00964e1479c861f045e004c82282b308ca1744042832b0752096443f87e71f9a3ed442086c10d7a1ca431783af083609c40e080d50191021600580850eaa04e2006c001026a1be40048147001a03a20a3c22f00ca174400581330d0e009c056918d028d0036004800b0266004c1c5813919a6073c0068e5482ab17448f583611e0a119419b40ad80ca01cc01381390a360c842e88155056e05bc27c8001027a1be410284190456255c004882d08ca187c7da866f0d0a02b2102c0272641058e2bd813882ab002c00980270272019428d804702de42640138321027206ac2bd92ce8257453c6dd40bf817e032c0ca411d86aa167a06cc11f052e052204ec123052e0c82032c09b00c90226a0185c9018e03640ca826d023a032c098400b813a002c04d80a08017004c371812b040a0ac40aa8e39072a022436c8319075e00546a8800b02c6044c3428360840b01f4350812b0cfa0ac40aa8e391b760e5436c831f1d3e354400584bb05fa1dec2079191223d04ae09580a083e30e5c1ca820b03e1029e053816c840737b409e41fb884a004a0fbceab056d07ce14e804328d9070e092805d1ca60654058803324e5018e383806283333ce40044159830e0042069c06d0292034c2e188de81a7018406980c102de01b40a484e902b6253446680b281a701b40a4806101a605642e1919a82b32334060816f01ea03c409c842102b608c430a86130af2024c8c08819103a20243bf92910386166c6e689371d8d034e03080f501e2083c048816f01a6004c0ac86130c2a024c2e08579027207348c088191082202494884651e7221d400441598026018404880c102de056c27484231299034e030809102de03d407882b709ee254c20d8f11016705bc210813880db02cc030815b110a205c036801301a603040b7820f02b2108c09c894d09d2184c30a88fd012502ce036801300c203d4069816f01e2056c05987e710121dfca1288910182070c0c38001027a))) (q (ReplayFast.packedGroup 6 0x12e37c83fc80830cac0ad810d01de04d402081730172017428d81191b65010607d86e7101a1df481f93348053000c00b832b02b60004014810d026a1b9c0098087101a221440d901f01be483a014c0170656000c0148369036500a600b802900f500d628d804b1f9100a600b830d0051007e00f80170002000c0eb832b02b61b9c442901f0109007e0008017003e01ec00180170656007c0ad802b021a0742015c6e70656056c442901f00060c341b481b30359007e01a80170656056c3738003003e0c24442881b203e01040c783390d7e0c3409a940700a600ac08780910381014e801897b0ba20ebc8a8810e8083007c01a83db002e0cac0ad83091036000c0c7803b8dce221480f8339061a0c44189818d026a03440c0817324f21f14214841d074d007e01a80170656056c001813301f60c3437c803b01ce007a01dc1330a361b9c40688851f92206c80f9407067218a40094035802e0cac0ad800303b6000c82980250656043437386f90056074a016c17502420572015c309104e000c34286870012004c12c92d11b8e0704360800708ca252409240298dce0cac0ad81ae803f4ad40704017804e005c0ad88b5000604e4004832d0025005e00f8017000604e4078815b01ea4634406883500520c8495b813d0df200b42bd802b0be500b68c6887f1f6a083c2f785d1006a04ec016895302dd00d688b8726805b04ec0594029a0a6005a00fc01720a6056c1908003231a203441a82b70452000c0b14017800646340a4806d0b9e04e40ad8c79001f22440dc4003801e00a42c38017001e3fe40018523020a007c096802d177e0104286871d07e20fdc458829f108e07f405a8d85040e110c49a402d803e003c001825f1c4a04142c380010a4600d434183f7053e00b40b38d8d0e8900d6001800f04be007c09689cf0836099c712810500323fe412980131ffa02bc0ec401f801e389400b801900c23fe40018253002600040a8852f01320fc420d83af0c623ff441d83ab1f6a055ca0b80ee802f0d74007c0271c4a000c12980130a4601f42c382450e06399c0044003917a005c00184e9054e38940078003038e13a42e380350d06007c999805302a100d645e8017001e000c2748e2500260a9c0e3802b00f24ccc20d92d080570c8427d82b6802f389400080171ff200a40d380130dc63ff44bb80870d76022412c80c8805338940474017801e000c712841b1e224ccc0e3400f917a097401540039c4a000c00780190eaa005c7fc813f039214bc20d8034802f4cfc538850c801f003c7fc80032666126c252825d014a4ccc2e3815120b6493c01d85c720b6493c712858700524ccc20d81510002148c6e78675056a005a007c003001e1434015ce250056004c02c841b084605bc0b881bd0799016603e8013236a22d400440359c4a004c0a8852f013209d48da8198801f389400986e30002414c007807d006a04f437c8165011100d6712800f1e22106c009801d0dc6025c03d89530065000e00185c72666054401a868326aa014e927803b8d064d541578dcf05b2128433a40358006097400185c71d523894999841b002601f433d801f249e148c37191b51ffa002406e87030f9a01c40214017802601f437181c30e723ff44488087282e021c02d83bd03d5000e00b8e251ff2000c2978041023604fc38e803b02b600d201dcff91c4a003c16d88470b5900d600986e3101a202c01d842309223bdc029803508ca03747a7878c807700ec13d816e806b19640294003804e3fe40018e2500fa246c0ec4003806a0a9c20d8e25002e000c029805903e9000e712841b00260f6c9318dcb0b0e1b8c00085230b9e000c7fe8977236a1b040048fcd26861c0c6c0805908ca15cc1948f3902be246c06e819f007626e43e684bd129a038c162820905ca06140c583568007372c2c380010132054410292e1017e000c2b4816700d603941f74035883638947fc800f00690166016823b02a21c7404c863f0f19014e0d18012806b069c0098ffd034e004c371803b20c2253441f80c1209e01ea001c5871c4a148c04c916b040a020432f800302a5005e71285231e0200d404c8ff90b0e05440208ea91f460814016841b08123e54058819508aa21446c981691b1a004c004861b12ee0cc400b807c806b00d431f85871f2a3e8c1068455081210cc0298d92806b009c7cd8ff900b2008c01a8f011c4a004c000808b0076003c01582a702c2041c33e80ae8117161c7d18ff900b200d47808e250026108c7c584071f2a11546c98783022e3fe42c38fa31f2a11546c987831c063894009852302b6030412c814b011a38f40b48d8d034501662c382051ff2444c7808e250026000438e8059130a3e2c09f84230076065c0b082d51ace0ab408340599ff23e8c8898e250a92498c2198e3d00a601646c98e0308aa3e540468157011605f42b382868117022c756859b1f4a138c0ff819e811b06ec0db8ed51d5a022e0fc9440811305240e7936100d9021603e801301ba0adc94280f880fb0774006815a805f1b8c1bc81dd0cf600bc0a483b70e2e1ce43eb8891000206840a7813d04061be418a8f6b037d00be07a837901220c8401780d70271013e027801280e70e041ad829d0085013e15b887f1f6a45e400480d30c3e013c0a281a50fae14d42e2806101ea121c000813d27a6) (q (ReplayFast.packedGroup 6 0x24000800f05d203f4006832b03b200a2000c00b06660eac00b80070cfa00341588043000a000407786f9031203ac350900b1236008c12983af078a1c9c448883d102a02dc00982d3007e0a8c0ae400b802e000400786e70e2e1efc00580110036043a005c00d0dce005c00080070d420ac433e800b03c6010c37c897b075e0102005c0170dce1c5c3df800b00370c348ac833880171b9c442881710fe207c39c8891000a005c000800707b604d40628465123647ac129803a80130014829839d001a1b9c005800110fe43b439c8891000e08bc0ab810f077a006c1ad8381005a0024342829d02c251ac01b81228023003400290530049002e373839d10fe43b439c88910bd20de400e800101e6015c09a911101063dd40c385cf00161c74008401d873a00a2006d0990009002e00380730269001e0029099001a002c829857b0026109400a8005000e04141ed9321256a049c12c8366801b001c0028105002a004c09c8133116a0e2c004400b800e00140098425020a426400a807d07b634cc0c982ab11e6012412c82550a3a147c0c883a70f8a060a003c005000e009c15b806707560ea4023814c800f001c00b800101f203a437287170f7e003448d8253004e0adc0979284800f002c08080e9000e053400781130dca21fc40f8e0900ba1ce444887170fae000407c80831eea44142e78158800f002c0268101025203a4372800f0226002c2e5804b062a0ef437c80bd06ca001c0c38030802b0064002400fa0a60012005c001000a009c07482b7001e414c089867d05721b9439c88910e2e1f5c07c830d0df200d404180150202011c48d82530015005688283811eea061c14e85cf00221d3c80583f701360142007c0e902d6001401384210026037415590530079001600a83030002007c00e800f000a047c0158136800b003c00f8001026e007407b81a90dce1c5c3eb867d000a05fc0f98380803f007400781a90dce0cac0ce801f0042001438b83690f7e01640f34021803e007400781a90dce00041b481e3110a407c00b81e6803f003c00f800100c9007e007832b003a00cc00786e7003a06a4002880d10361c5c3eb867d033a04841b48001036203fc764829d00860082007c01f003a003c01380f0801f003c0138148801f009c372801d00da173c826800e8053033400940218052004a00ec001001a00741958271002a00741958021054100c6092867b03de065436b82688043005400e832b00c601d401881b10042014c373805501f60bfc442873910fe1f9c78a901f1122207c87687531dda079402d848701a219ec0438155008a079a02dc031002a007419580630042015407d803702e501560d8836900a71b9c0bb8137023e00dc0b6802d8df200b40da897a806f4a2c009402180420282018c06f003b0074006802702890076013801c805b1be443f897b21da1a140168380800f19ec092861f000e19d4342829d059900b614e8e76803b052409e8015056e018c8c6887f21da3ebc14e873911220ec409c801d04060d6c2e78043009e19ec4f4401d8292018c010801506420adc8c680bd037e00dc0b74015804e4634016801d002a018419081ab0e7221fc44890ed006200840068145000204f405e878f00aa014a018d18d00da173c0dc4015805a0e8c013918d00d621fc876892b108200c4448801500b6027c02f801280cb0da40434015805a001400a8027005a0e8c02d918d10fe43b439c8891061e1a041d18fad053a42740098253029e104200ec02704e200b402d8027231a007403081ab00e205141db80690b9e0192038c061002d017e12c862f0cf2053a00ec02d00d60e8c02d8027231a0edc00e805f101a43b440d8f7f030e01642a094070a321af40499361002101ae0168369000203fc0028016805b004c0138149005a05fc0f0805b231a1ce443f889121da00040d88ec9053a01ac784841080d7004c1298259213a047a016c02702920014009800d005a000409b405b83f6067202cc1210065015e09a80bd045d014e2e781e88097000407c403d822615ec0744039802607041914015800207b2005c14d01f203a409783ab061a4a1c0d24005800a0054986800b056234ec1ca86db0daa0c9c01c891b007a030c0fc8201218a149c03b817a807b4f5c98680bb007a452a01cc005002a34ec005891b0006042a002c0012296012c9c0800b056219f46dd801312364b941298057000a149c49f80391c7208cc08480091c8e069c733404b801601068a5802385620e44192832727ae228c27083950cfa36ec01e804101b6008c051838c804702a401184ba80830ac41c8832711460e5433e9441024a4b9201ec2b107220c9c1ca88a301860254a2080cb127d00a6371897b0d7a487a00bc00d002d007e0138138802f007c014803d002d00b6186832b02b61b9c1b48885023e06cc80f83b4802f004c00080170656056c001802d014e01040868135010e109c02986c30821010618683690656056c08f81b300fe0964029402da0a600a600f8001002e0cac0ad8003005201040258013005a0164527813280b30cac0ad8427113609640ed8d630245014e213833924fe1ef440d803e805b0cac0ad86e7005a05c40e5815c8097005c0018001003e00a402080b900ba014c195815b0096004c13d82590245012e373804a80a70cac0ad86e7004a) (ReplayFast.packedGroup 1 0x408c00180150002075400080070d42004c0028017028a03d409c802f02de3aec44881dd231a0ef47ba85cf009e4c8401c4005800a000400c80608003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39633 : (runProg 6 (evenMask 217) (s39633,get4 s39633 0) p39633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h84 h88 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z742 71),Z4932,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),(R Z5860 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2485,Z7026,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),Z5205,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u117 Z1911 117),Z6257,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z2813 126),Z7303,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4256,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),Z5370,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2059,Z6610,Z2059,Z2059⟩,⟨(R u121 Z3048 121),(R Z7559 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4448 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1469 u61 61),Z5544,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u36 Z2259 36),(R Z6861 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3469,(R Z7801 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z794,Z4955,Z794,Z794⟩,⟨(R u36 Z1723 36),Z6014,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2547 121),Z7112,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z291,Z4056,Z291,Z291⟩,⟨Z1044,Z5244,Z1044,Z1044⟩,⟨Z1957,Z6346,Z1957,Z1957⟩,⟨Z2878,Z7372,Z2878,Z2878⟩⟩,⟨⟨Z459,(R Z4291 u114 114),Z459,Z459⟩,⟨(R u121 Z1276 121),(R Z5405 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),(R Z6682 u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u63 Z3228 63),(R Z7621 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z635,Z4560,Z635,Z635⟩,⟨(R u62 Z1510 62),Z5612,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6889,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3522,Z7843,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),Z4984,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),Z6077,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2645,Z7179,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z319 71),Z4096,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5310,Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6422,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z7457,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z483,Z4328,Z483,Z483⟩,⟨(R Z1339 u94 94),Z5438,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2161 u46 46),Z6755,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,(R Z7698 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z675 u46 46),(R Z4650 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1580,Z5715,Z1580,Z1580⟩,⟨(R u126 Z2386 126),Z6923,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),(R Z5036 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u36 Z1843 36) u52 52),Z6166,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u117 Z2746 117),Z7261,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4212,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5335,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z6509 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7510 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4370,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1389 u92 92),(R Z5488 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u107 Z2224 107),Z6813,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3415,Z7769,Z3415,Z3415⟩⟩,⟨⟨(R Z704 u94 94),(R Z4687 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1612 28),Z5771,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u107 Z2434 107),(R Z6986 u88 88),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z4938,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5962,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z7047,Z2493,Z2493⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,Z5212,Z969,Z969⟩,⟨Z1925,(R Z6286 u52 52),Z1925,Z1925⟩,⟨Z2831,Z7326,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z418 65),Z4264,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1208 u20 20),Z5377,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2072,Z6626,Z2072,Z2072⟩,⟨Z3071,Z7598,Z3071,Z3071⟩⟩,⟨⟨Z602,Z4461,Z602,Z602⟩,⟨Z1484,(R Z5566 u114 114),Z1484,Z1484⟩,⟨(R u107 Z2274 107),Z6869,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3473,Z7809,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,(R Z4960 u114 114),Z798,Z798⟩,⟨Z1730,Z6029,Z1730,Z1730⟩,⟨Z2570,Z7145,Z2570,Z2570⟩⟩,⟨⟨Z295,Z4062,Z295,Z295⟩,⟨Z1051,Z5270,Z1051,Z1051⟩,⟨Z1965,Z6370,Z1965,Z1965⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7384,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4302,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1282,Z5415,Z1282,Z1282⟩,⟨(R u121 Z2119 121),Z6698,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7639 u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,Z4570,Z647,Z647⟩,⟨(R u62 Z1518 62),Z5630,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2330,Z6894,Z2330,Z2330⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),Z5005,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),Z6090,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2655,Z7207,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z4115,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1100 u54 54),Z5317,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1992 7),(R Z6442 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z7468,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z491,Z4340,Z491,Z491⟩,⟨(R u28 Z1346 28),Z5457,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2180,Z6759,Z2180,Z2180⟩,⟨Z3372,(R Z7705 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z679,Z4655,Z679,Z679⟩,⟨Z1585,Z5735,Z1585,Z1585⟩,⟨(R u126 Z2393 126),Z6937,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3585⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R Z5045 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,(R Z6190 u88 88),Z1893,Z1893⟩,⟨(R u117 Z2758 117),Z7266,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4224,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5342,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R Z6522 u88 88),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7520 u52 52) u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4403,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1395 28),(R Z5494 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u107 Z2234 107),(R Z6834 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3427,(R Z7774 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),Z4703,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1620,Z5781,Z1620,Z1620⟩,⟨Z2454,Z7003,Z2454,Z2454⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z774,Z4944,Z774,Z774⟩,⟨(R u65 Z1700 65),Z5978,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u128 128),Z7064,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z269,Z3882,Z269,Z269⟩,⟨(R u84 Z1012 84),Z5225,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6314,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2848 u53 53),Z7339,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4274,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z5391 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u100 100),Z6642,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7606,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z615,Z4516,Z615,Z615⟩,⟨(R (R Z1495 u94 94) u125 125),Z5584,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u76 Z2281 76),Z6875,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3500,Z7819,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z803 76),Z4969,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1760 u100 100),Z6042,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7152,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z304 7),Z4072,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1058 117),Z5290,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1971,Z6382,Z1971,Z1971⟩,⟨(R Z2925 u128 128),Z7405,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z473,Z4307,Z473,Z473⟩,⟨(R u28 Z1299 28),(R Z5425 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7661,Z3322,Z3322⟩⟩,⟨⟨Z652,Z4583,Z652,Z652⟩,⟨Z1554,(R Z5638 u114 114),Z1554,Z1554⟩,⟨(R Z2344 u125 125),Z6898,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,Z5016,Z859,Z859⟩,⟨(R u36 Z1823 36),(R Z6126 u88 88),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2660,Z7221,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z328 71),Z4195,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1121,Z5322,Z1121,Z1121⟩,⟨(R u7 Z1997 7),Z6466,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z7477 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z516 u12 12) u43 43),(R Z4347 u114 114),(R (R Z516 u12 12) u43 43),(R (R Z516 u12 12) u43 43)⟩,⟨(R u28 Z1350 28),Z5465,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2187,Z6773,Z2187,Z2187⟩,⟨Z3382,(R Z7712 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z687,Z4667,Z687,Z687⟩,⟨(R Z1601 u127 127),(R Z5741 u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u63 Z2404 63),Z6955,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R Z938 u20 20),Z5194,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u53 53),Z6210,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7275,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4232 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5347,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2036 36),Z6574,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7537 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z581 76),Z4428,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),Z5506,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R u107 Z2238 107),Z6850,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3443,Z7782,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),Z4922,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5826 u114 114),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2472,Z7009,Z2472,Z2472⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z785 76),Z4949,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1706,Z5998,Z1706,Z1706⟩,⟨Z2507,Z7100,Z2507,Z2507⟩⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z5237,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6326,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2858,Z7364,Z2858,Z2858⟩⟩,⟨⟨Z436,Z4286,Z436,Z436⟩,⟨(R u121 Z1268 121),Z5398,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6658,Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z7615,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z628,(R Z4531 u114 114),Z628,Z628⟩,⟨(R Z1499 u125 125),Z5603,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2308,Z6885,Z2308,Z2308⟩,⟨Z3506,Z7833,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z4977,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6065,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2634 u52 52),Z7160,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4084,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z5296,Z1076,Z1076⟩,⟨Z1975,Z6398,Z1975,Z1975⟩,⟨(R (R Z2930 u88 88) u128 128),(R Z7438 u88 88),(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),Z4318,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1313,Z5433,Z1313,Z1313⟩,⟨Z2145,Z6741,Z2145,Z2145⟩,⟨Z3331,Z7674,Z3331,Z3331⟩⟩,⟨⟨Z660,Z4631,Z660,Z660⟩,⟨(R u63 Z1560 63),Z5650,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2377 126),Z6911,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,(R Z5030 u114 114),Z882,Z882⟩,⟨(R u36 Z1831 36),Z6146,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u84 Z2699 84),Z7257,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z332 71),Z4202,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1127 u94 94),Z5329,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),(R Z6486 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z7486 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4361,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,Z5470,Z1378,Z1378⟩,⟨(R u107 Z2220 107),Z6809,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3388,(R (R Z7721 u52 52) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R Z699 u94 94),(R Z4676 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1605 u127 127),Z5763,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2428 107),Z6976,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3606⟩⟩,⟨⟨⟨Z194,Z3863,Z194,Z194⟩,⟨Z943,Z5200,Z943,Z943⟩,⟨(R u117 Z1903 117),Z6234,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7285 u52 52),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4247,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z5365,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,Z6586,Z2044,Z2044⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7542,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z590 76),Z4443,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1447,Z5518,Z1447,Z1447⟩,⟨Z2242,Z6857,Z2242,Z2242⟩,⟨Z3451,(R Z7789 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),Z4927,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R Z5841 u114 114),Z1659,Z1659⟩,⟨(R Z2479 u64 64),Z7016,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z4934,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z5866,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2487,(R Z7029 u52 52),Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),Z5206,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1914 117),Z6258,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z2818 126),Z7304,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4260,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1204 u20 20),Z5371,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2064,Z6614,Z2064,Z2064⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7572,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4450,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1470 u61 61),(R Z5545 u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u107 Z2269 107),Z6864,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3470,Z7803,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z795 76),Z4956,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1724 36),Z6018,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2548 121),(R Z7122 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z292,Z4058,Z292,Z292⟩,⟨(R Z1046 u53 53),Z5245,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1961,Z6350,Z1961,Z1961⟩,⟨Z2888,Z7377,Z2888,Z2888⟩⟩,⟨⟨(R Z461 u12 12),(R Z4292 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5406 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6686,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u63 Z3231 63),Z7622,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z641,Z4562,Z641,Z641⟩,⟨(R u62 Z1513 62),Z5614,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6890 u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3524,(R Z7844 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z4985 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1802 107),Z6078,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2646,Z7182,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z320 71),(R Z4100 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1087,Z5313,Z1087,Z1087⟩,⟨(R u7 Z1986 7),Z6426,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z7459 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,Z4330,Z484,Z484⟩,⟨(R (R Z1340 u92 92) u94 94),Z5440,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2162 u46 46),Z6756,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3353,(R Z7699 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z676 u46 46),(R Z4651 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1581,Z5730,Z1581,Z1581⟩,⟨(R u126 Z2388 126),Z6926,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z5037,Z895,Z895⟩,⟨(R (R u36 Z1844 36) u52 52),Z6174,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u117 Z2749 117),(R Z7263 u52 52),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4215,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5337,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z6510 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7514 u88 88),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4372,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1390 u92 92),Z5489,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u107 Z2225 107),Z6823,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3422,Z7770,Z3422,Z3422⟩⟩,⟨⟨Z705,(R Z4688 u114 114),Z705,Z705⟩,⟨Z1614,Z5772,Z1614,Z1614⟩,⟨(R u107 Z2438 107),(R Z6988 u88 88),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z751 71),Z4939,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5966,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,Z7053,Z2495,Z2495⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨(R u84 Z999 84),Z5215,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,Z6294,Z1928,Z1928⟩,⟨(R u63 Z2833 63),Z7328,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4270,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5379,Z1235,Z1235⟩,⟨Z2076,Z6630,Z2076,Z2076⟩,⟨(R (R Z3092 u52 52) u64 64),Z7599,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z603,Z4462,Z603,Z603⟩,⟨Z1485,Z5570,Z1485,Z1485⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6870,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3489,(R Z7810 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z800,Z4964,Z800,Z800⟩,⟨Z1743,Z6030,Z1743,Z1743⟩,⟨(R (R Z2581 u52 52) u54 54),Z7146,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z296,Z4064,Z296,Z296⟩,⟨(R u117 Z1053 117),(R Z5271 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,Z6374,Z1966,Z1966⟩,⟨Z2905,Z7387,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z469 76),Z4303,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,Z5418,Z1288,Z1288⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6702 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7641 u52 52) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z649,Z4571,Z649,Z649⟩,⟨(R u62 Z1519 62),(R Z5632 u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2334,Z6895,Z2334,Z2334⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1819 36),(R Z6094 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2656,Z7209,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),Z4116,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1101 u54 54),Z5319,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1993 7),Z6446,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z7474,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,Z4342,Z493,Z493⟩,⟨(R u28 Z1347 28),(R Z5458 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2183,Z6764,Z2183,Z2183⟩,⟨Z3373,(R Z7706 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z680,Z4662,Z680,Z680⟩,⟨Z1590,Z5736,Z1590,Z1590⟩,⟨(R u126 Z2394 126),Z6940,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3586⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z5049,Z907,Z907⟩,⟨(R Z1894 u53 53),Z6198,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2761 117),Z7267,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4227,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5344,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2032,(R (R Z6526 u52 52) u88 88),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7531,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4414,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1398 28),(R Z5496 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u107 Z2235 107),(R Z6835 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3428,Z7776,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),Z4704,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1623 28),Z5786,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2459,Z7004,Z2459,Z2459⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u12 12),Z4945,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),Z5982,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u128 128),Z7073,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z5229 u114 114),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R Z1947 u54 54),Z6318,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u117 Z2852 117),(R Z7347 u88 88),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4276,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),Z5392,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2080,(R Z6646 u52 52),Z2080,Z2080⟩,⟨(R Z3121 u92 92),Z7607,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z620,Z4524,Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z5598,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u76 Z2284 76),(R Z6876 u52 52),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3501,Z7823,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z804,Z4972,Z804,Z804⟩,⟨(R (R Z1761 u100 100) u114 114),Z6046,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2613,Z7153,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z4080,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1064 117),(R Z5292 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,Z6386,Z1972,Z1972⟩,⟨(R (R Z2926 u88 88) u128 128),Z7417,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨Z476,Z4308,Z476,Z476⟩,⟨(R u28 Z1300 28),Z5426,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u121 Z2128 121),Z6725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7662,Z3323,Z3323⟩⟩,⟨⟨Z653,Z4584,Z653,Z653⟩,⟨Z1555,(R Z5640 u114 114),Z1555,Z1555⟩,⟨(R Z2345 u125 125),(R Z6899 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,Z5018,Z864,Z864⟩,⟨(R u36 Z1825 36),Z6133,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2661,Z7223,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z329 71),Z4196,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5324,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z1998,Z6469,Z1998,Z1998⟩,⟨(R u121 Z2956 121),Z7478,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4348 u114 114),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u28 Z1351 28),Z5466,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2188,Z6775,Z2188,Z2188⟩,⟨Z3384,(R Z7718 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z689,Z4668,Z689,Z689⟩,⟨(R Z1602 u127 127),Z5745,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u63 Z2409 63),(R Z6957 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3860,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z940 u20 20),Z5195,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,Z6214,Z1899,Z1899⟩,⟨(R (R u117 Z2769 117) u125 125),Z7278,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4235,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z5349,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,Z6577,Z2038,Z2038⟩,⟨(R u57 Z3020 57),Z7539,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4430,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),Z5511,(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨(R u107 Z2239 107),Z6851,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3445,Z7783,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),Z4923,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5830,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7010,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,Z4950,Z787,Z787⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z7101,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z288,Z3914,Z288,Z288⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),Z5240,(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨Z1951,Z6330,Z1951,Z1951⟩,⟨(R u117 Z2863 117),Z7366,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z440,Z4287,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5400,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z6666 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),Z7618,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z629,Z4535,Z629,Z629⟩,⟨(R u62 Z1504 62),Z5606,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2310,Z6886,Z2310,Z2310⟩,⟨Z3517,(R Z7835 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨(R u1 Z817 1),Z4980,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z7162,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4092,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z5298 u114 114),Z1077,Z1077⟩,⟨Z1976,(R Z6406 u88 88),Z1976,Z1976⟩,⟨(R u57 Z2939 57),Z7453,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z480 76),Z4319,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1322,Z5435,Z1322,Z1322⟩,⟨Z2151,Z6742,Z2151,Z2151⟩,⟨Z3335,Z7675,Z3335,Z3335⟩⟩,⟨⟨Z663,Z4642,Z663,Z663⟩,⟨Z1565,Z5710,Z1565,Z1565⟩,⟨(R u126 Z2380 126),Z6917,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z885 u20 20),Z5031,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1833 36),Z6150,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u84 Z2701 84),Z7258,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z333 71),Z4203,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5330,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u71 Z2013 71),(R Z6498 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z7495,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4362,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1384,Z5471,Z1384,Z1384⟩,⟨(R u107 Z2221 107),Z6810,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3390,(R Z7722 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R Z701 u94 94),(R Z4681 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1606,Z5766,Z1606,Z1606⟩,⟨Z2429,Z6977,Z2429,Z2429⟩,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),Z5201,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u117 Z1905 117),Z6245,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7288 u52 52),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4248,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),Z5366,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2047 36),(R Z6594 u52 52),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3033 57),Z7543,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4444,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1449,Z5519,Z1449,Z1449⟩,⟨(R u36 Z2253 36),Z6858,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3452,(R Z7794 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z736 71),Z4929,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z5845,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7022,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4935,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1680,Z5954,Z1680,Z1680⟩,⟨Z2489,(R Z7032 u52 52),Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,Z5208,Z958,Z958⟩,⟨Z1919,Z6262,Z1919,Z1919⟩,⟨Z2825,Z7312,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4262,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),Z5375,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2070,Z6618,Z2070,Z2070⟩,⟨(R u121 Z3059 121),(R Z7582 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4451,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1471 u61 61),Z5546,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u107 Z2271 107),Z6865,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3471,Z7804,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z796 76),Z4958,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1726 36),(R Z6022 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7139,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z293,Z4059,Z293,Z293⟩,⟨(R Z1047 u53 53),Z5258,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1962,(R Z6358 u88 88),Z1962,Z1962⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7379,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4294,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),Z5409,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z6690,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7628 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z644,Z4564,Z644,Z644⟩,⟨(R u62 Z1515 62),Z5615,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6892,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3531,(R Z7846 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),Z4986,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),Z6082,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2647,Z7193,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z321 71),Z4103,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,Z5314,Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6430,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z7463,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z485,Z4332,Z485,Z485⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨Z2171,Z6757,Z2171,Z2171⟩,⟨Z3355,(R Z7701 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R Z677 u46 46),(R Z4652 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1582,(R Z5732 u114 114),Z1582,Z1582⟩,⟨(R u126 Z2390 126),Z6928,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3582⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),Z5039,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨(R u117 Z2755 117),Z7264,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4216,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5338,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z6514 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7516 u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4384,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1391 u92 92),Z5491,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u107 Z2232 107),(R Z6831 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3424,Z7771,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),Z4699,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1617 28),(R Z5776 u114 114),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u107 Z2440 107),(R (R Z6990 u52 52) u88 88),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z754,Z4941,Z754,Z754⟩,⟨(R u65 Z1695 65),Z5970,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,Z7059,Z2498,Z2498⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨(R u84 Z1000 84),Z5220,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1931,Z6298,Z1931,Z1931⟩,⟨(R u63 Z2834 63),Z7334,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4271,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5380,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u100 100),Z6634,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3105,Z7601,Z3105,Z3105⟩⟩,⟨⟨Z605,Z4463,Z605,Z605⟩,⟨Z1487,(R Z5575 u114 114),Z1487,Z1487⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6873,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3491,(R Z7813 u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z801 76),Z4966,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1756,Z6034,Z1756,Z1756⟩,⟨(R (R Z2582 u52 52) u54 54),Z7147,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z297,Z4068,Z297,Z297⟩,⟨Z1054,Z5272,Z1054,Z1054⟩,⟨Z1968,Z6377,Z1968,Z1968⟩,⟨Z2910,(R Z7390 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u76 Z470 76),Z4305,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1290 28),Z5421,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6706,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3317,Z7654,Z3317,Z3317⟩⟩,⟨⟨Z650,Z4581,Z650,Z650⟩,⟨(R u62 Z1520 62),Z5633,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z6896,Z2336,Z2336⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z5014,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1820 36),Z6098,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2658,Z7218,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z4191,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1102 u54 54),Z5320,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1995 7),(R Z6450 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z7475,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4344,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1348 28),Z5459,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2185,Z6767,Z2185,Z2185⟩,⟨Z3375,(R Z7707 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z683,Z4664,Z683,Z683⟩,⟨Z1591,(R Z5738 u114 114),Z1591,Z1591⟩,⟨Z2396,Z6943,Z2396,Z2396⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z915 u114 114),Z5054,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1895 u53 53),Z6202,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2764 117),Z7272,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4228,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5345,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2033,(R Z6530 u88 88),Z2033,Z2033⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7533,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4415,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1401 28),(R Z5497 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u107 Z2236 107),Z6848,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3430,Z7777,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),Z4723,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1630 u64 64),Z5821,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2461,Z7005,Z2461,Z2461⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z780 u12 12),(R Z4946 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5986 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u128 128),Z7076,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z285,Z3884,Z285,Z285⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z5233,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6322,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2854 117),Z7362,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4282,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5395,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u100 100),Z6650,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7612,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z621,Z4528,Z621,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),Z5600,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u76 Z2287 76),(R Z6879 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3503,(R Z7825 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,(R Z4973 u114 114),Z808,Z808⟩,⟨(R (R Z1762 u100 100) u114 114),Z6050,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2629,Z7158,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z306 7),Z4081,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1067 117),Z5293,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z6390,Z1973,Z1973⟩,⟨(R (R Z2928 u88 88) u128 128),Z7428,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),Z4314,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1302 28),Z5429,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2136,Z6735,Z2136,Z2136⟩,⟨Z3326,Z7667,Z3326,Z3326⟩⟩,⟨⟨Z654,Z4624,Z654,Z654⟩,⟨Z1556,(R Z5641 u114 114),Z1556,Z1556⟩,⟨(R Z2346 u125 125),Z6900,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z871,Z5019,Z871,Z871⟩,⟨(R u36 Z1827 36),Z6138,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2663,Z7232,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z330 71),Z4199,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5325,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u71 Z2007 71),Z6470,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R Z7481 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4350,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1358,(R Z5467 u114 114),Z1358,Z1358⟩,⟨(R u107 Z2217 107),Z6787,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3385,(R Z7719 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z693,(R Z4674 u114 114),Z693,Z693⟩,⟨(R Z1603 u127 127),Z5750,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2411 63),Z6965,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3595⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3861,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z941 u20 20),Z5197,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1900 117),Z6218,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7279,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4243,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z5350,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2041 36),Z6578,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3022 57),Z7540,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4432,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),(R Z5515 u114 114),(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨(R u107 Z2240 107),Z6852,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3446,Z7784,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),Z4924,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5835,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7011,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),Z4952,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1717,Z6006,Z1717,Z1717⟩,⟨(R u57 Z2521 57),Z7102,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z289,Z3955,Z289,Z289⟩,⟨Z1023,(R Z5241 u114 114),Z1023,Z1023⟩,⟨Z1952,Z6334,Z1952,Z1952⟩,⟨(R u117 Z2864 117),(R Z7368 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z447,Z4288,Z447,Z447⟩,⟨(R u121 Z1271 121),Z5401,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),Z6674,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3207 126),Z7619,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z631,Z4547,Z631,Z631⟩,⟨(R u62 Z1507 62),Z5610,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2313,Z6887,Z2313,Z2313⟩,⟨Z3519,Z7837,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4981,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1771 36),Z6070,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2637 u52 52),(R Z7165 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4093,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1078,(R Z5301 u114 114),Z1078,Z1078⟩,⟨Z1977,Z6414,Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z7454,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4320,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5436,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2157 u46 46),Z6743,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,(R Z7676 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z664,Z4643,Z664,Z664⟩,⟨(R u63 Z1566 63),Z5712,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2382 126),Z6919,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z888 u20 20),Z5033,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1836 36),Z6154,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u84 Z2710 84),Z7259,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z334,Z4204,Z334,Z334⟩,⟨Z1129,Z5333,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z6502 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7506,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),Z4363,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1385,(R Z5482 u114 114),Z1385,Z1385⟩,⟨(R u107 Z2222 107),Z6811,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3412,(R Z7723 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R Z702 u94 94),(R Z4683 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1607 28),(R Z5768 u114 114),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2431,Z6978,Z2431,Z2431⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),(R Z5202 u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1908,Z6246,Z1908,Z1908⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7298,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z386 u88 88),Z4254,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u71 Z1175 71),(R Z5367 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,Z6602,Z2054,Z2054⟩,⟨(R u121 Z3046 121),Z7552,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4446 u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1461,Z5532,Z1461,Z1461⟩,⟨Z2254,Z6859,Z2254,Z2254⟩,⟨Z3456,Z7798,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z739 71),Z4930,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5850,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z7023,Z2482,Z2482⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3674,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),Z4937,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5958,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,Z7046,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z961,Z5209,Z961,Z961⟩,⟨Z1924,Z6270,Z1924,Z1924⟩,⟨(R u63 Z2830 63),Z7314,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4263,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),(R Z5376 u114 114),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2071,(R Z6622 u52 52),Z2071,Z2071⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7597,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z599,Z4458,Z599,Z599⟩,⟨(R Z1472 u61 61),Z5549,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6867 u52 52),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3472,Z7808,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z797 76),Z4959,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1729,Z6026,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7141,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z294,Z4060,Z294,Z294⟩,⟨(R Z1049 u53 53),Z5266,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1963,Z6366,Z1963,Z1963⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7383,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),Z4295,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1280 121),Z5410,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z6694 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7637 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z646,(R Z4568 u114 114),Z646,Z646⟩,⟨(R u62 Z1516 62),(R Z5626 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2325,Z6893,Z2325,Z2325⟩,⟨Z3533,(R Z7849 u52 52),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z4989,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z6086,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2649,Z7196,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z322 71),Z4114,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1090,Z5316,Z1090,Z1090⟩,⟨(R u7 Z1990 7),Z6434,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7465,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z486,Z4338,Z486,Z486⟩,⟨(R u28 Z1343 28),Z5454,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2177,Z6758,Z2177,Z2177⟩,⟨Z3357,(R (R Z7703 u52 52) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z678 u46 46),Z4654,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1584,Z5733,Z1584,Z1584⟩,⟨(R u126 Z2391 126),Z6934,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3583⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),Z5040,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1876,Z6182,Z1876,Z1876⟩,⟨(R u117 Z2757 117),Z7265,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4223,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5341,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z6518 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7518 u88 88),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4400 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1392 u92 92),Z5492,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u107 Z2233 107),(R Z6833 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3425,Z7772,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),Z4702,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1618 28),(R Z5777 u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2451 u127 127),Z7001,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,Z4942,Z758,Z758⟩,⟨(R u65 Z1698 65),Z5974,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),Z7062,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨(R u84 Z1006 84),Z5222,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1937,(R Z6306 u88 88),Z1937,Z1937⟩,⟨(R u63 Z2842 63),Z7337,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4272,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5390,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2078 u100 100),Z6638,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7605,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z609,Z4464,Z609,Z609⟩,⟨Z1490,Z5579,Z1490,Z1490⟩,⟨Z2280,Z6874,Z2280,Z2280⟩,⟨Z3498,Z7818,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z802 76),Z4968,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6038,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2585 u54 54),Z7148,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z298,Z4070,Z298,Z298⟩,⟨(R u117 Z1056 117),Z5275,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1969,Z6378,Z1969,Z1969⟩,⟨Z2916,Z7394,Z2916,Z2916⟩⟩,⟨⟨Z472,Z4306,Z472,Z472⟩,⟨(R u28 Z1291 28),Z5424,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6710 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3319,(R Z7658 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z651,Z4582,Z651,Z651⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨(R Z2342 u125 125),Z6897,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z5015 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1822 36),Z6114,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2659,Z7220,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),Z4192,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R Z5321 u114 114),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6462,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z7476,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4346 u114 114),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u28 Z1349 28),Z5462,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2186,Z6770,Z2186,Z2186⟩,⟨Z3378,(R Z7708 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z685,Z4666,Z685,Z685⟩,⟨Z1600,(R Z5740 u114 114),Z1600,Z1600⟩,⟨Z2401,Z6953,Z2401,Z2401⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z5193,Z917,Z917⟩,⟨(R Z1896 u53 53),Z6206,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7273,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4231 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5346 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2035 36),Z6570,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3018,Z7534,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z579 76),Z4416,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1407 28),Z5501,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u107 Z2237 107),Z6849,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3441,Z7778,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),Z4921,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5825 u114 114),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2463,(R Z7007 u52 52),Z2463,Z2463⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z783 u12 12),Z4947,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),Z5994,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u128 128),Z7089,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z286,Z3885,Z286,Z286⟩,⟨(R (R u84 Z1020 84) u92 92),Z5236,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6325,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2855 117),Z7363,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4284,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z5397 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2082 u100 100),Z6654,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7613,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z625,(R Z4529 u114 114),Z625,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5602 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,⟨Z3505,(R Z7828 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z4976,Z811,Z811⟩,⟨(R Z1763 u114 114),(R Z6058 u88 88),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2632,Z7159,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),Z4083,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1070,Z5295,Z1070,Z1070⟩,⟨Z1974,(R Z6394 u52 52),Z1974,Z1974⟩,⟨(R (R Z2929 u88 88) u128 128),(R Z7437 u88 88),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),Z4316,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1305,Z5432,Z1305,Z1305⟩,⟨Z2138,Z6740,Z2138,Z2138⟩,⟨Z3328,Z7673,Z3328,Z3328⟩⟩,⟨⟨Z657,(R Z4628 u114 114),Z657,Z657⟩,⟨(R u63 Z1557 63),Z5645,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2347 u125 125),Z6901,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,Z5029,Z873,Z873⟩,⟨(R u36 Z1829 36),Z6142,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2665,(R Z7242 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z4200,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5327,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u71 Z2010 71),Z6474,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),(R Z7484 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4351,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1367,Z5468,Z1367,Z1367⟩,⟨(R u107 Z2219 107),Z6800,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3386,(R Z7720 u88 88),Z3386,Z3386⟩⟩,⟨⟨Z696,(R Z4675 u114 114),Z696,Z696⟩,⟨(R Z1604 u127 127),(R Z5762 u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2415 63),Z6974,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3862,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z942 u20 20),Z5198,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,(R Z6226 u52 52),Z1902,Z1902⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7281 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4245,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),Z5363,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2042 36),Z6582,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7541,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z587 76),Z4440,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),Z5516,(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨(R u107 Z2241 107),Z6856,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3447,Z7787,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),Z4926,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z5840 u114 114),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7012,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z791 76),Z4953,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1720,Z6010,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7104,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z290,Z4055,Z290,Z290⟩,⟨Z1028,Z5242,Z1028,Z1028⟩,⟨Z1954,(R Z6342 u52 52),Z1954,Z1954⟩,⟨(R Z2876 u127 127),Z7371,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z458,(R Z4290 u114 114),Z458,Z458⟩,⟨(R u121 Z1274 121),(R Z5403 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2093 57),Z6678,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7620,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z632,Z4548,Z632,Z632⟩,⟨(R u62 Z1509 62),(R Z5611 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6888,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,(R Z7838 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z4983,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,Z6074,Z1777,Z1777⟩,⟨Z2642,Z7173,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z318 71),Z4095,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,Z5305,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6418,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z7455,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4326,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5437 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2159 u46 46),Z6752,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,Z7677,Z3351,Z3351⟩⟩,⟨⟨(R Z674 u46 46),Z4644,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1574,Z5714,Z1574,Z1574⟩,⟨(R u126 Z2384 126),Z6920,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),Z5034,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z6162 u52 52),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7260,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z335 7),Z4211,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5334 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z6506 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2965,Z7508,Z2965,Z2965⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4364,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1388 u92 92),Z5486,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u107 Z2223 107),Z6812,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3413,(R (R Z7728 u52 52) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z703 u94 94),(R Z4686 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1611 28),Z5769,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u107 Z2432 107),(R Z6980 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),Z5203,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1909 117),(R Z6250 u88 88),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 Z2812 126),Z7301,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z387,Z4255,Z387,Z387⟩,⟨Z1197,Z5368,Z1197,Z1197⟩,⟨Z2058,Z6606,Z2058,Z2058⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7553,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4447 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1464,Z5540,Z1464,Z1464⟩,⟨(R u36 Z2256 36),Z6860,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3458,Z7799,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z740 71),(R Z4931 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z5855 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2484,(R Z7025 u52 52),Z2484,Z2484⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39633 ok39633)
