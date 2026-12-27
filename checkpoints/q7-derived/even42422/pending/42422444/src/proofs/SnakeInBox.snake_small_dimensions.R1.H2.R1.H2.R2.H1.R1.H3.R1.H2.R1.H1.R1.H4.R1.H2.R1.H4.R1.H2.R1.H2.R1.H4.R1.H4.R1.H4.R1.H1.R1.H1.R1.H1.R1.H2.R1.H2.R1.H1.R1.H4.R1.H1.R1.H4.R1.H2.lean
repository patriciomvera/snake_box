import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s36924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 8412697182392592056374) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745223) (lf 1130517867088445482) (lf 57730333745223) (lf 57730333745223)) (node (lf 991337) (lf 8560036932408750424090) (lf 991337) (lf 991337))) (node (node (lf 9731907717) (lf 12214255627) (lf 9731907717) (lf 9731907717)) (node (lf 24741897609229) (lf 136353669906516) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 1103509466953613406) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040055) (lf 8560081975002093977638) (lf 2040055) (lf 2040055))) (node (node (lf 11879456905) (lf 7379517370382741323804) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 1103478675124649996) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098995421161226388) (lf 8560145008904202862600) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260685) (lf 999907975236354118) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897477251082) (lf 9150539918246993887276) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 137999044771866) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 7674728317161321299980) (lf 53332690018337) (lf 53332690018337)) (lf 3195205))) (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 8265096210403906191418) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147973) (lf 134701986283568) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693613) (lf 1044925280483049504) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 13422911560) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 137999716098084) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 8559964864919107715080) (lf 14966972615) (lf 14966972615)) (node (lf 25502318700) (lf 8560226090190170095654) (lf 25502318700) (lf 25502318700))) (node (node (lf 1220629) (lf 1035940074950852636) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 1103473178103300116) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332425) (lf 666609712812425228) (lf 53332287332425) (lf 53332287332425)) (lf 3227927)) (node (node (lf 15944730714125) (lf 12482723892) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 134704133701664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1594329250314862626) (lf 81369766297620) (lf 1594329250314862626) (lf 1594329250314862626)) (lf 3293515))) (node (node (node (lf 1409359877) (lf 1116978478823964700) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 116561655005256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1486229663507824650) (lf 1130512370872401982) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 811059) (lf 7010510435711887654948) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 14630469643) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 1130494775062216712) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322191048) (lf 6125057697579801018376) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974943) (lf 8560181059691454447664) (lf 974943) (lf 974943))) (node (node (lf 954848892909928580) (lf 136349911810076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 1103509461987557396) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350219) (lf 6125012663782550487052) (lf 122610379350219) (lf 122610379350219)) (lf 3277089)) (node (node (lf 2214846487) (lf 14630469684) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 1130507971080994852) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425541) (lf 828747003898052630) (lf 128108474425541) (lf 128108474425541)) (lf 3227993))) (node (node (node (lf 11074183301) (lf 425995) (lf 11074183301) (lf 11074183301)) (node (lf 10994520700901422022666) (lf 123158993305676) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 42336231399437) (lf 1130517868967493702) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 792723700276658212) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 136354878021752) (lf 1695919) (lf 1695919)) (node (lf 1387172460461588500) (lf 137997836812296) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794259) (lf 8560036922513145774088) (lf 1794259) (lf 1794259)) (node (lf 3318163) (lf 127555697705048) (lf 3318163) (lf 3318163))) (node (node (lf 12416376981) (lf 102266124582956) (lf 12416376981) (lf 12416376981)) (node (lf 17248542897) (lf 1130517865746268182) (lf 17248542897) (lf 17248542897)) (node (lf 15101304989) (lf 8191093036038052151308) (lf 15101304989) (lf 15101304989)) (lf 3473717)) (node (node (lf 53328528793629) (lf 7822320307239519846454) (lf 53328528793629) (lf 53328528793629)) (node (lf 127007083520195) (lf 1130511269750145062) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 8560145016600784257046) (lf 128108608413863) (lf 128108608413863)) (lf 3514795)))) (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 8412724203990356328502) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 134702523875376) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608659657) (lf 792718202718519322) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1138699) (lf 981886982677020730) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 136354072559706) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 6124949611188743929864) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023607) (lf 909828290939273254) (lf 2023607) (lf 2023607))) (node (node (lf 1543675923) (lf 1035927980322766876) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1130511268005314572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005335) (lf 882780299661443080) (lf 14967005335) (lf 14967005335)) (node (lf 3211535) (lf 1044949469739286608) (lf 3211535) (lf 3211535))) (node (node (lf 102814874558611) (lf 8412724198492798189612) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 137999849668640) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315872) (lf 8560226075896518934540) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162439))) (node (node (node (lf 1204359) (lf 85771235328007) (lf 1204359) (lf 1204359)) (node (lf 125355869642914) (lf 8412697184591615311930) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595147913) (lf 138001461477438) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906480301) (lf 882802288551657504) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136398098442) (lf 981896878281670732) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488486540) (lf 1130480481410842632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 828747002958528520) (lf 5436448841) (lf 5436448841)) (node (lf 2056381) (lf 8560081977201117233194) (lf 2056381) (lf 2056381))) (node (node (lf 46732801187861) (lf 9150539909450900865052) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 1103478675661520916) (lf 105015911211163) (lf 105015911211163)) (node (lf 1549291054346960968) (lf 6493920523659648335884) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3162395)) (node (node (lf 1279038238836817932) (lf 1026930672914726964) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342723) (lf 134705073340448) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 7674593213570546450452) (lf 15504007363) (lf 15504007363)) (lf 3490125))) (node (node (node (lf 2483134469) (lf 11543863340) (lf 2483134469) (lf 2483134469)) (node (lf 3288653861) (lf 123158724870216) (lf 3288653861) (lf 3288653861)) (node (lf 120410416455883) (lf 1130525565012131902) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056437) (lf 828755800930730020) (lf 2056437) (lf 2056437))) (node (node (lf 1187975) (lf 15033171975) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 134702523547656) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 7010501413119470108680) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018081) (lf 1044939579503476798) (lf 17249018081) (lf 17249018081))) (node (node (lf 1252030384766599174) (lf 954857684640104492) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4228309023) (lf 1103472078725873686) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 7010456379322219577356) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 4228112411) (lf 15033172020) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 1130514568150859812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307766132933) (lf 8559982887014198624278) (lf 130307766132933) (lf 130307766132933)) (lf 3391835))) (node (node (node (lf 73735) (lf 900819990092513334) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 15436709964) (lf 96218878664867) (lf 96218878664867)) (node (lf 12249124497688531386436) (lf 1103509465343000646) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 991349) (lf 7674728330355460833316) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 774704901304713244) (lf 2214731789) (lf 2214731789)) (node (lf 65425170161687) (lf 1103463281961631756) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698569875) (lf 8560054936911655288840) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 7674737355146901635140) (lf 3482023) (lf 3482023))) (node (node (lf 10067542152) (lf 109962706092076) (lf 10067542152) (lf 10067542152)) (node (lf 1153025970829459632) (lf 1130531059885998102) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1826911) (lf 8560036924712169029644) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 1297089471455674396) (lf 7822338321638029361206) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 127007486173379) (lf 1130514568285077542) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108013067185963174) (lf 747682203089240090) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 1103489672657010736) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 909828290133966874) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 614411) (lf 12482723851) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 1117019166458445920) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132620) (lf 8559919828922833928200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1693419988264583256) (lf 1044936279760633894) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403094675) (lf 7527109337371195686940) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1130525561656688652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716375) (lf 8560181037701221892104) (lf 16577716375) (lf 16577716375)) (lf 3326223)) (node (node (lf 6862900449933387776138) (lf 9150611975841031946284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 16443179040) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 6125012668180596998164) (lf 141302345490641) (lf 141302345490641)) (lf 3293511))) (node (node (node (lf 1335435) (lf 819740903416971292) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 125356808634426) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035209) (lf 138002266783818) (lf 128107132035209) (lf 128107132035209)) (node (lf 860209) (lf 127555697704992) (lf 860209) (lf 860209))) (node (node (lf 112710479093893) (lf 13691347020) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 1130485978969063432) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632368042000) (lf 693629115311538184) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2105533) (lf 101166881636400) (lf 2105533) (lf 2105533))) (node (node (lf 10182981059645083369476) (lf 8412724189696705167388) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150619963546) (lf 1130507970007253012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900407449987481672) (lf 7305577262904345001996) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3375389)) (node (node (lf 846763051944411276) (lf 1008918473160097844) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907840311491) (lf 1103473179177041956) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930162520133) (lf 1044936278552674324) (lf 59930162520133) (lf 59930162520133)) (lf 3260753))) (node (node (node (lf 4630814725) (lf 112159514787892) (lf 4630814725) (lf 4630814725)) (node (lf 7046832167) (lf 15436677192) (lf 7046832167) (lf 7046832167)) (node (lf 927853687049044106) (lf 1103496271069052996) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 7453250307880231714852) (lf 2056439) (lf 2056439))) (node (node (lf 1302667) (lf 1117015861950873696) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 1130511267736879112) (lf 12282388643) (lf 12282388643)) (node (lf 5704933443) (lf 738665111585325064) (lf 5704933443) (lf 5704933443)) (node (lf 3187075) (lf 1044942878038360132) (lf 3187075) (lf 3187075))) (node (node (lf 1237139) (lf 1116987273641361452) (lf 1237139) (lf 1237139)) (node (lf 12819325087) (lf 1130496975025029142) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 855760899175350284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244331)) (node (node (lf 6375858207) (lf 1884212) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 1103509463061299236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041039229092) (lf 738672808166719510) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162463))) (node (node (node (lf 1122439) (lf 954863185889493046) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 8412724220483030745172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 1130531063375659082) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 8560181053094384680996) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 8043555121041219354652) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 1130488178260787212) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308436063486623764) (lf 7305703361494888349704) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 909834882774548548) (lf 3178761) (lf 3178761))) (node (node (lf 12349243528) (lf 8412634126500250615852) (lf 12349243528) (lf 12349243528)) (node (lf 140750106329264) (lf 1130494776270176282) (lf 140750106329264) (lf 140750106329264)) (node (lf 15101321435) (lf 792710506137124876) (lf 15101321435) (lf 15101321435)) (lf 3391803)) (node (node (lf 2617548835) (lf 112162400469046) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1130525563401519142) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 84668301180954) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3441021) (lf 548899) (lf 548899)) (node (lf 6778363941) (lf 7822320309438543102010) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745161) (lf 1103492971191943216) (lf 57730333745161) (lf 57730333745161)) (node (lf 893029) (lf 8560181047596826542106) (lf 893029) (lf 893029))) (node (node (lf 1663115) (lf 954873081225707592) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 136354743648356) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 6493929528659879837704) (lf 14027448519) (lf 14027448519)) (node (lf 1121531563521933496) (lf 7674737338654227218470) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013723795) (lf 8265042150715703230492) (lf 12013723795) (lf 12013723795)) (node (lf 2039993) (lf 1130488178797658132) (lf 2039993) (lf 2039993)) (node (lf 135254830104726) (lf 8560226073697495678984) (lf 135254830104726) (lf 135254830104726)) (lf 3277077)) (node (node (lf 8043618172539877081226) (lf 1008906378532012084) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412161093) (lf 138001863180320) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 693635712381304852) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162443))) (node (node (node (lf 1597603) (lf 1026906486276390940) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 112163608428616) (lf 127005338427555) (lf 127005338427555)) (node (lf 1044949476249747592) (lf 16845832280) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 974947) (lf 1044957166320730144) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 14227767307) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 137997836353544) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556937) (lf 792708304429383688) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941725) (lf 7674728336952530599984) (lf 1941725) (lf 1941725))) (node (node (lf 10537312389) (lf 125354795368476) (lf 10537312389) (lf 10537312389)) (node (lf 12685107373) (lf 1103492969312894996) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275530) (lf 8191020978444014092300) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522845)) (node (node (lf 8117414155484147122316) (lf 1026937269984591924) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112713432342661) (lf 1130500274499485732) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304280612) (lf 7674755343157132083220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 123154631229492) (lf 13221568645) (lf 13221568645)) (node (lf 7046733833) (lf 116561923440716) (lf 7046733833) (lf 7046733833)) (node (lf 1679437) (lf 1103509465208782916) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 7010555471708161441828) (lf 2056419) (lf 2056419))) (node (node (lf 1433735) (lf 1117018061242564708) (lf 1433735) (lf 1433735)) (node (lf 837769598262853778) (lf 1130514566271811592) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 828753600028393480) (lf 1745107) (lf 1745107)) (node (lf 3252619) (lf 936859785516154954) (lf 3252619) (lf 3252619))) (node (node (lf 100615985488019) (lf 8264961094718503436332) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819341497) (lf 1130507970141470742) (lf 12819341497) (lf 12819341497)) (node (lf 14832853197) (lf 828752500785184780) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 12819095703) (lf 1035930181090885686) (lf 12819095703) (lf 12819095703)) (node (lf 1468213065706651654) (lf 134702523793446) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 128108608643271) (lf 792716003695263766) (lf 128108608643271) (lf 128108608643271)) (lf 3342687))) (node (node (node (lf 1122313) (lf 126456052113462) (lf 1122313) (lf 1122313)) (node (lf 837765199679471754) (lf 125358553464916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886871749) (lf 1103509466014089296) (lf 130305886871749) (lf 130305886871749)) (node (lf 991351) (lf 8560054953404329705510) (lf 991351) (lf 991351))) (node (node (lf 5436219409) (lf 900805692213329948) (lf 5436219409) (lf 5436219409)) (node (lf 135802505339063) (lf 1130493675819008012) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 891813890416492552) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 1044942872669519940) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 8043735273822407524396) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644342851) (lf 1130507970409906202) (lf 6644342851) (lf 6644342851)) (node (lf 14967070879) (lf 909828289194442764) (lf 14967070879) (lf 14967070879)) (lf 3309887)) (node (node (lf 3422904355) (lf 1035944474742259766) (lf 3422904355) (lf 3422904355)) (node (lf 40136939708425) (lf 1130507971483648042) (lf 40136939708425) (lf 40136939708425)) (node (lf 860261) (lf 738675007189975066) (lf 860261) (lf 860261)) (lf 3359091))))) (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 1035947773277192246) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 138000118513706) (lf 48933166964745) (lf 48933166964745)) (node (lf 860233) (lf 6494019610548032061466) (lf 860233) (lf 860233))) (node (node (lf 13490004101) (lf 12214951990) (lf 13490004101) (lf 13490004101)) (node (lf 59926403964965) (lf 123159932829786) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 5460866824533992112136) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 855785095410728998) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940553) (lf 7527091322972686172188) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 1130500272888872972) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 7305793433487435923464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 1044943972181147718) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 8265123224305089069100) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 1130525562596212762) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 882782498684698636) (lf 53332689952801) (lf 53332689952801)) (lf 3227973))) (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 8412670162993851039802) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1130525564072607792) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315497005) (lf 792724797103849504) (lf 7315497005) (lf 7315497005))) (node (node (lf 80999653353768227677749252) (lf 1117002667811340360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 138000521404464) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999913480378728646) (lf 6051225685288554807304) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2105595) (lf 1044926379995103270) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465171) (lf 112160655638556) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414162721943142426) (lf 1130494775867523092) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769429) (lf 6051198665889813790732) (lf 66526963769429) (lf 66526963769429)) (lf 3277079)) (node (node (lf 18143888187405) (lf 918844280247222324) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 138002668584992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 1044916484389994516) (lf 15504023779) (lf 15504023779)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 819749699241558060) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 9150539933640156676168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1486237360156401674) (lf 1130514569895690302) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 679987) (lf 7305658340891777351716) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 14630871130) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 1130496974085505032) (lf 11879686289) (lf 11879686289)) (node (lf 8265082710607389065360) (lf 6272631650169745866760) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974911) (lf 8560226095687728234544) (lf 974911) (lf 974911))) (node (node (lf 1237015) (lf 819749693805723692) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1130531059751780372) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 6272586616372495335436) (lf 122610379350171) (lf 122610379350171)) (lf 3326241)) (node (node (lf 4228128799) (lf 1117012562409111604) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 1103489671851704356) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425509) (lf 7010456384819777716246) (lf 128108474425509) (lf 128108474425509)) (lf 3277145))) (node (node (node (lf 13221666949) (lf 1138740) (lf 13221666949) (lf 13221666949)) (node (lf 1342096881098178570) (lf 9150593979034708475980) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 59928551710733) (lf 134703462678598) (lf 59928551710733) (lf 59928551710733)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 16643981319) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 1130525561388253192) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 6494019600652427411464) (lf 1728707) (lf 1728707)) (node (lf 3350935) (lf 1044957171689521246) (lf 3350935) (lf 3350935))) (node (node (lf 12416376969) (lf 7527172396562072010796) (lf 12416376969) (lf 12416376969)) (node (lf 12685090993) (lf 137998776336406) (lf 12685090993) (lf 12685090993)) (node (lf 14832804045) (lf 8560027917512914272268) (lf 14832804045) (lf 14832804045)) (lf 3506485)) (node (node (lf 53328528777233) (lf 8265042165009354391606) (lf 53328528777233) (lf 53328528777233)) (node (lf 13893181639) (lf 1103490771497566246) (lf 13893181639) (lf 13893181639)) (node (lf 127008828350631) (lf 8560172038198548529174) (lf 127008828350631) (lf 127008828350631)) (lf 3162467)))) (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 1035951071812124726) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 138001058758704) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 8560081968405024210970) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 106507) (lf 126456320548922) (lf 106507) (lf 106507)) (node (lf 11068532857727317475340) (lf 125359358771296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 6272523563778688778248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2039929) (lf 936849888703545382) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 1130512367516958732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14161600663) (lf 8560172030501967134728) (lf 14161600663) (lf 14161600663)) (node (lf 3244303) (lf 8560289163674697580624) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 123156845821996) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 138000118136864) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457250336) (lf 1044912086343942156) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211591))) (node (node (node (lf 1335431) (lf 94567060045835) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 1035947773545627706) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 134703329247300) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307430383788) (lf 1044931877552914464) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 95118293082253) (lf 1008918476045942860) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 1103463281693196296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 7010456377123196321800) (lf 6510223437) (lf 6510223437)) (node (lf 2105589) (lf 101166478983210) (lf 2105589) (lf 2105589))) (node (node (lf 46732801122309) (lf 8265123215508996046876) (lf 46732801122309) (lf 46732801122309)) (node (lf 102816351084699) (lf 1130500273425743892) (lf 102816351084699) (lf 102816351084699)) (node (lf 1549304248956297300) (lf 828743704692031500) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3195163)) (node (node (lf 86322065875085) (lf 13422362676) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 138003608223776) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 8560081965106489327636) (lf 15504007331) (lf 15504007331)) (lf 3178833))) (node (node (node (lf 4630618117) (lf 100064886702132) (lf 4630618117) (lf 4630618117)) (node (lf 2617548809) (lf 9150593976835685220424) (lf 2617548809) (lf 2617548809)) (node (lf 120410282221763) (lf 1130531062570352702) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 7010528450110397169700) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 138001058430984) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229187940496) (lf 7231862342004387381256) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105593) (lf 909834889216999492) (lf 2105593) (lf 2105593))) (node (node (lf 1252030385236402182) (lf 981879282806980652) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1432179320012849182) (lf 1130493676490096662) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 120410684874907) (lf 693631314334793740) (lf 120410684874907) (lf 120410684874907)) (lf 3457321)) (node (node (lf 6375596059) (lf 1117015860944044084) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 1103496268921569316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474179749) (lf 6272631657866327261206) (lf 128108474179749) (lf 128108474179749)) (lf 3440987))) (node (node (node (lf 188423) (lf 900819990360948790) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 136353133035596) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124497688531386380) (lf 1130517869235929162) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958565) (lf 8560172045895129923620) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 7379472334386467536924) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 1130484879725854732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 828759097586614280) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 891820484265033796) (lf 3514795) (lf 3514795))) (node (node (lf 12349259924) (lf 9150485875051465343020) (lf 12349259924) (lf 12349259924)) (node (lf 140750240579768) (lf 134700509429786) (lf 140750240579768) (lf 140750240579768)) (node (lf 6510338139) (lf 828755799320117260) (lf 6510338139) (lf 6510338139)) (lf 3424567)) (node (node (lf 1297089471455674384) (lf 8043699250522946633782) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15503777987) (lf 1103496269055787046) (lf 15503777987) (lf 15503777987)) (node (lf 1044962122311188646) (lf 765696601867157530) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 3557072931) (lf 9150611981338590085174) (lf 3557072931) (lf 3557072931)) (node (lf 57730333810761) (lf 1130511270421233712) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093896) (lf 101165405241370) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155211) (lf 12483387450) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 136354475212896) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 5682272789415183171592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693419988130267224) (lf 8560145025396877279270) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013707411) (lf 8412553052910864777244) (lf 12013707411) (lf 12013707411)) (node (lf 1515703) (lf 1103509461450686476) (lf 1515703) (lf 1515703)) (node (lf 16577519767) (lf 909801897425715208) (lf 16577519767) (lf 16577519767)) (lf 3178773)) (node (node (lf 8043492070650799079562) (lf 15436447788) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 16845832224) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564942032) (lf 6272586620770541846548) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342663))) (node (node (node (lf 1597579) (lf 954848892238331932) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 15436562490) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747652) (lf 134704134553680) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 663601) (lf 1044942872669356064) (lf 663601) (lf 663601))) (node (node (lf 112711552835717) (lf 1117004866834595916) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 1103466580228128776) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 8559982879317617229832) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007277) (lf 1044936280431722544) (lf 2007277) (lf 2007277))) (node (node (lf 10537312403) (lf 1035951070067294236) (lf 10537312403) (lf 10537312403)) (node (lf 9224218816401005428890) (lf 1103489670777962516) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 990878240020267148) (lf 1026932871938015284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 1130494776941264932) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162520101) (lf 7674728321559367811092) (lf 59930162520101) (lf 59930162520101)) (lf 3342673))) (node (node (node (lf 9463472261) (lf 116557561364532) (lf 9463472261) (lf 9463472261)) (node (lf 7046750217) (lf 136352864600136) (lf 7046750217) (lf 7046750217)) (node (lf 981897982156300426) (lf 134703328460868) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023651) (lf 765702102512386084) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 126459139121252) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 1103490769484300296) (lf 12282388627) (lf 12282388627)) (node (lf 5704933395) (lf 8560027915313891016712) (lf 5704933395) (lf 5704933395)) (node (lf 3195139) (lf 936857586492899398) (lf 3195139) (lf 3195139))) (node (node (lf 12282224791) (lf 7379517379178834346028) (lf 12282224791) (lf 12282224791)) (node (lf 12819292335) (lf 1103478675795738646) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 882782497342226444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309867)) (node (node (lf 10671579287) (lf 16643981364) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167501956) (lf 1130496976098770982) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003056068993060733092) (lf 828753600967917590) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211615))) (node (node (node (lf 1237127) (lf 981884783653765174) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 1035951073825390676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323595) (lf 134704133767248) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007269) (lf 936838888352776228) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 8412490002516081475612) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 134699569905676) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308434414017740820) (lf 7453277314084833198088) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 936856480538820676) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1035940076024594476) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1130496975293464602) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 8560081960708442816524) (lf 15101321423) (lf 15101321423)) (lf 3440955)) (node (node (lf 2885984291) (lf 8043735279319965663286) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1103509463195516966) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 6272631660065350516762) (lf 1908841) (lf 1908841)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557072901) (lf 8265042167208377647162) (lf 3557072901) (lf 3557072901)) (node (lf 99135754527527676485877828) (lf 1130514568956166192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 893005) (lf 1044919782925336602) (lf 893005) (lf 893005))) (node (node (lf 1155085) (lf 1008916274136809479) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 16644882552) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 7010438362724686807048) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410180968632) (lf 891803991590617126) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013756563) (lf 8412616103305648078876) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 137998641659924) (lf 1531963) (lf 1531963)) (node (lf 135254024700054) (lf 1044909887320686600) (lf 135254024700054) (lf 135254024700054)) (lf 3326229)) (node (node (lf 1286173) (lf 1026920777309929524) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 134703462531104) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589668560) (lf 765693303332274196) (lf 140752589668560) (lf 140752589668560)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 10469212167) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 9150503904843137646664) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 138003608961118) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 6272640672762163413028) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 14228217940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855780697969082534) (lf 1103472077786349576) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 114912724066449) (lf 882780298318970888) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941693) (lf 882802289893998640) (lf 1941693) (lf 1941693))) (node (node (lf 14295474325) (lf 9150611967044938924060) (lf 14295474325) (lf 14295474325)) (node (lf 12685107357) (lf 1130514567077117972) (lf 12685107357) (lf 12685107357)) (node (lf 1558297154224275482) (lf 8559955859918876213260) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178785)) (node (node (lf 990895282651824268) (lf 14227767348) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125908377215173) (lf 134702523777060) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678058756990325784612) (lf 8560226080294565445652) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3539285))) (node (node (node (lf 10000375941) (lf 15436144692) (lf 10000375941) (lf 10000375941)) (node (lf 7046832137) (lf 9150539935839179931724) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921925) (lf 1130531062973005892) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056403) (lf 7305703376888051138596) (lf 2056403) (lf 2056403))) (node (node (lf 1695879) (lf 1884171) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703204) (lf 1103496267042521096) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698586323) (lf 7231871349203642138632) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 1044946176573243466) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 8412535047308448284716) (lf 12282159251) (lf 12282159251)) (node (lf 12819341489) (lf 1130511268676403222) (lf 12819341489) (lf 12819341489)) (node (lf 14832853149) (lf 7453223273088327909388) (lf 14832853149) (lf 14832853149)) (lf 3375413)) (node (node (lf 14966579351) (lf 102266795671606) (lf 14966579351) (lf 14966579351)) (node (lf 179225227747334) (lf 138001058676774) (lf 179225227747334) (lf 179225227747334)) (node (lf 128108608643239) (lf 8560081966206000955414) (lf 128108608643239) (lf 128108608643239)) (lf 3408225))) (node (node (node (lf 4899020805) (lf 126456052146230) (lf 4899020805) (lf 4899020805)) (node (lf 1417261) (lf 9150611997831264501844) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 134705073340504) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 828759099599880230) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 1026906483658752028) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 1103473177566429196) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 936849886690279432) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 936857580050448454) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 8265096202707324796972) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 1130511268944838682) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708908190) (lf 936849886958714892) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3350935)) (node (node (lf 6644129827) (lf 116560447045686) (lf 6644129827) (lf 6644129827)) (node (lf 48933703852103) (lf 1130511270018580522) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 828753601236353050) (lf 66527500738633) (lf 66527500738633)) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 1130525563669954602) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 828755800259641370) (lf 8121032777) (lf 8121032777))) (node (node (lf 13490069641) (lf 1116992772206690358) (lf 13490069641) (lf 13490069641)) (node (lf 59926403964941) (lf 125358956118106) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301325) (lf 630578716770140168) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023655) (lf 882806693175001126) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 8264961085922410414108) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 138001058463756) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 7453367386077380771848) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326221) (lf 1044946171204403274) (lf 3326221) (lf 3326221))) (node (node (lf 102815008792731) (lf 8412697176895033917484) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 134701180551200) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 8560172032700990390284) (lf 53332287299617) (lf 53332287299617)) (lf 3260741))) (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 116560715481146) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 1103509463866605616) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676941) (lf 101166210138144) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 1117002668079775816) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 138001460928574) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 6272586614173472079880) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 7305703380186586021930) (lf 2056429) (lf 2056429))) (node (node (lf 46732801122323) (lf 8412670146501176623132) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276715) (lf 1103475377126588436) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865737) (lf 6124985642184786214924) (lf 66526426865737) (lf 66526426865737)) (lf 3293463)) (node (node (lf 1279039888305635348) (lf 954873077803057204) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681115941660810297348) (lf 16442392608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789635) (lf 7674584206371291693076) (lf 15369789635) (lf 15369789635)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 11543830572) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 119860189937736) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1486237360089219082) (lf 1130517868430622782) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 13651122103079349665842) (lf 747687704002871332) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1215988393138274310) (lf 1026943869403299936) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 97318457409680) (lf 1103478674856214536) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 6493992579054663139336) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 778303) (lf 1044931877553242160) (lf 778303) (lf 778303))) (node (node (lf 10256632915856606773254) (lf 900814488306352172) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228341815) (lf 1130488178931875862) (lf 4228341815) (lf 4228341815)) (node (lf 121510733373595) (lf 6493947545257412608012) (lf 121510733373595) (lf 121510733373595)) (lf 3227943)) (node (node (lf 6375612447) (lf 1026943867054456884) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 1103490771363348516) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497681093) (lf 7305604289999667413014) (lf 130307497681093) (lf 130307497681093)) (lf 3342681))) (node (node (node (lf 13221798021) (lf 136348502523956) (lf 13221798021) (lf 13221798021)) (node (lf 1342104577746755594) (lf 125358016593996) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 44535388872717) (lf 138001997561926) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 1044936279626416164) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187857) (lf 16643981323) (lf 1187857) (lf 1187857)) (node (lf 34638307680279) (lf 1103509461182251016) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728659) (lf 7305676339897124077576) (lf 1728659) (lf 1728659)) (node (lf 3416479) (lf 8560181067388035842110) (lf 3416479) (lf 3416479))) (node (node (lf 12416360585) (lf 7822320301741961707564) (lf 12416360585) (lf 12416360585)) (node (lf 17248493745) (lf 1130525562327777302) (lf 17248493745) (lf 17248493745)) (node (lf 14832803997) (lf 6494001588452941152268) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 1297054836638056464) (lf 109963377180726) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 127007486189767) (lf 1130512369261789222) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 8560181045397803286550) (lf 135805189808295) (lf 135805189808295)) (lf 3309923)))) (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 123157516910646) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 1103486374122078256) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899593) (lf 855785094605422618) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 221195) (lf 12482723847) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 9150612004428334268512) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 6493884492663606050824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13872496543863466164312) (lf 101166210547750) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812127763) (lf 9150404801462079504412) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1130514566540247052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716423) (lf 7674737322161552801800) (lf 16577716423) (lf 16577716423)) (node (lf 3260687) (lf 1044957166320730200) (lf 3260687) (lf 3260687))) (node (node (lf 120409073885339) (lf 9150593961442522431532) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 134701985955872) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401054597152) (lf 5682272796012252938260) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227975))) (node (node (node (lf 1597575) (lf 85771235524636) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 119859250413626) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455598217) (lf 134703463465030) (lf 114912455598217) (lf 114912455598217)) (node (lf 893009) (lf 104465953177632) (lf 893009) (lf 893009))) (node (node (lf 112710479126669) (lf 126457528508492) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 1130484879457419272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448785) (lf 7305604282303086018568) (lf 5436448785) (lf 5436448785)) (node (lf 2105581) (lf 1044936280029069354) (lf 2105581) (lf 2105581))) (node (node (lf 10182836931262867980292) (lf 8412697168098940895260) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150620029098) (lf 134702523645972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1549304248486494280) (lf 7010429357724455305228) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3244315)) (node (node (lf 103914386186389) (lf 1117002666804314164) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907571876035) (lf 134705744511008) (lf 125907571876035) (lf 125907571876035)) (node (lf 1035953273856082082) (lf 936849887495585812) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211601))) (node (node (node (lf 2483200005) (lf 102263909990452) (lf 2483200005) (lf 2483200005)) (node (lf 7046750245) (lf 125357748158536) (lf 7046750245) (lf 7046750245)) (node (lf 120410416439491) (lf 1103490773510832196) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007251) (lf 7231889378995314442276) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 15033171979) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 1130507969201946632) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 7305649318299359805448) (lf 1728595) (lf 1728595)) (node (lf 2105569) (lf 936856486981271620) (lf 2105569) (lf 2105569))) (node (node (lf 10256632915856606773254) (lf 1008900880973856812) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325111) (lf 1103473178237517846) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 765688905285763084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162411)) (node (node (lf 4228112407) (lf 15301640244) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 134701180977188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 6493992586751244533782) (lf 130307497435301) (lf 130307497435301)) (lf 3490139))) (node (node (node (lf 319495) (lf 918834388602028086) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 8412697198885266473044) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124496039062568972) (lf 138002265997386) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958549) (lf 7674737337554715590692) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 7527046286976412385308) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 1130485979237498892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972254741) (lf 7010555456314998652936) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 8191246189211708604484) (lf 3547567) (lf 3547567))) (node (node (lf 101165137297544) (lf 8043699245025388494892) (lf 101165137297544) (lf 101165137297544)) (node (lf 140750240579760) (lf 137999044313114) (lf 140750240579760) (lf 140750240579760)) (node (lf 6376087583) (lf 765688908372852748) (lf 6376087583) (lf 6376087583)) (lf 3522871)) (node (node (lf 1297089471455658000) (lf 8265060179407863906358) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 15503843527) (lf 1130517866820010022) (lf 15503843527) (lf 15503843527)) (node (lf 9076843046387410583718) (lf 101165404782618) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506533)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 6778298403) (lf 15436529718) (lf 6778298403) (lf 6778298403)) (node (lf 48933703852041) (lf 1103490772168654896) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080077512) (lf 1044936278955327514) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1269899) (lf 918844280247222279) (lf 1269899) (lf 1269899)) (node (lf 130303739125925) (lf 15436906596) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 6051207670890045292552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153058410315284712) (lf 7305793449980110340134) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1103464382010146836) (lf 16711622839) (lf 16711622839)) (node (lf 135254830104774) (lf 8560199052099731406856) (lf 135254830104774) (lf 135254830104774)) (lf 3195157)) (node (node (lf 8043618172539944263818) (lf 136350985551916) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 138001460477984) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 828747003763834900) (lf 123709958095056) (lf 123709958095056)) (lf 3457353))) (node (node (node (lf 1335443) (lf 981870490002604060) (lf 1335443) (lf 1335443)) (node (lf 3691307043) (lf 136351925076026) (lf 3691307043) (lf 3691307043)) (node (lf 936859236700815496) (lf 138002669437008) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047094321) (lf 1044949469739221024) (lf 7047094321) (lf 7047094321))) (node (node (lf 112711552966797) (lf 1008922873824018516) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 1130488177992351752) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 738665108095631368) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007261) (lf 8560145030894435418160) (lf 2007261) (lf 2007261))) (node (node (lf 14295408787) (lf 123155772080156) (lf 14295408787) (lf 14295408787)) (node (lf 9224227823600260169882) (lf 1130511268542185492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909840411) (lf 7674512144379207122956) (lf 52232909840411) (lf 52232909840411)) (lf 3440925)) (node (node (lf 990895282651873428) (lf 13690830900) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747322053) (lf 1130496975964553252) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139018789) (lf 8560172037099036901396) (lf 57731139018789) (lf 57731139018789)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 119856096297012) (lf 10000343173) (lf 10000343173)) (node (lf 3288637449) (lf 8043735291414593568844) (lf 3288637449) (lf 3288637449)) (node (lf 981896882577490058) (lf 138001863344196) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023635) (lf 8560054952304818077732) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 15301640203) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 1130512367248523272) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 6272640657369000624136) (lf 6107586627) (lf 6107586627)) (node (lf 3219847) (lf 108863999901766) (lf 3219847) (lf 3219847))) (node (node (lf 1302679) (lf 7822239236948668891180) (lf 1302679) (lf 1302679)) (node (lf 12819292319) (lf 1130500273559961622) (lf 12819292319) (lf 12819292319)) (node (lf 15101305051) (lf 76971719786508) (lf 15101305051) (lf 15101305051)) (lf 3326251)) (node (node (lf 12819095707) (lf 7822257256844736544822) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1103478676869480486) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 7010510428015306260502) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277151))) (node (node (node (lf 1368199) (lf 1008906381149601846) (lf 1368199) (lf 1368199)) (node (lf 837765199746654346) (lf 123159530176596) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082829) (lf 1103503968455868496) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007253) (lf 8191291207615796346916) (lf 2007253) (lf 2007253))) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 137998104789004) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308436063486509076) (lf 792708307113869320) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227913) (lf 8560226106682844512324) (lf 3227913) (lf 3227913))) (node (node (lf 50029725442067) (lf 112161729380396) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 1130500273828397082) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 855785093665898508) (lf 15101321375) (lf 15101321375)) (lf 3522875)) (node (node (lf 6644080675) (lf 8265096208204882935862) (lf 6644080675) (lf 6644080675)) (node (lf 48933166964805) (lf 1130500274902138922) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032805) (lf 6493992588950267789338) (lf 8121032805) (lf 8121032805)) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 6778429477) (lf 109963645616186) (lf 6778429477) (lf 6778429477)) (node (lf 99135754527527676485861384) (lf 1103496269726875696) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 892973) (lf 882795691481792544) (lf 892973) (lf 892973))) (node (node (lf 42334217707533) (lf 1008916274136809483) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 137998105485324) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 7305586267904576503816) (lf 13893198023) (lf 13893198023)) (node (lf 2056411) (lf 8560181054193896308774) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 109961632350236) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 1103472078591655956) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254830006422) (lf 5534689831825006821388) (lf 135254830006422) (lf 135254830006422)) (lf 3162391)) (node (node (lf 18143888236565) (lf 126456051449908) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 138001997414432) (lf 55531042054213) (lf 55531042054213)) (node (lf 140752589652176) (lf 101165002129428) (lf 140752589652176) (lf 140752589652176)) (lf 3244363))) (node (node (node (lf 1089541) (lf 10469212171) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 8265096218100487585864) (lf 127005875364007) (lf 127005875364007)) (node (lf 50032947060803) (lf 134705745166440) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 6494001601647080685604) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 1117009264881107028) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 1130493675550572552) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 74772696530952) (lf 123709085556881) (lf 123709085556881)) (node (lf 1810621) (lf 8560172052492199690288) (lf 1810621) (lf 1810621))) (node (node (lf 14295408773) (lf 15436316700) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 137998642118676) (lf 1548461) (lf 1548461)) (node (lf 1558297154224209946) (lf 5682272791614206427148) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211553)) (node (node (lf 1302559) (lf 1117009263874179124) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 138001058660388) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076771388835266596) (lf 1044916484390453268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178841))) (node (node (node (lf 11074117765) (lf 425991) (lf 11074117765) (lf 11074117765)) (node (lf 1333122667527831560) (lf 119860458373196) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 59928820162635) (lf 1130514570432561222) (lf 59928820162635) (lf 59928820162635)) (node (lf 2056371) (lf 7453277329477995986980) (lf 2056371) (lf 2056371))) (node (node (lf 1433759) (lf 1884299) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703188) (lf 1130517864806744072) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14295916739) (lf 7305658325498614562824) (lf 14295916739) (lf 14295916739)) (node (lf 3285391) (lf 114361558040656) (lf 3285391) (lf 3285391))) (node (node (lf 12282224791) (lf 100067101294636) (lf 12282224791) (lf 12282224791)) (node (lf 12819308721) (lf 1130512368188047382) (lf 12819308721) (lf 12819308721)) (node (lf 15101305045) (lf 7674584201973245181964) (lf 15101305045) (lf 15101305045)) (lf 3391797)) (node (node (lf 14966841503) (lf 9150422830154240180278) (lf 14966841503) (lf 14966841503)) (node (lf 179225160597510) (lf 1130507971215212582) (lf 179225160597510) (lf 179225160597510)) (node (lf 135805324288199) (lf 101165136805910) (lf 135805324288199) (lf 135805324288199)) (lf 3440993))) (node (node (node (lf 4899086345) (lf 12214255623) (lf 4899086345) (lf 4899086345)) (node (lf 26941055131685) (lf 15436775508) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 138003608223832) (lf 130305886871693) (lf 130305886871693)) (node (lf 974903) (lf 7305703377987562766374) (lf 974903) (lf 974903))) (node (node (lf 11879456909) (lf 10469408796) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 1130494775330652172) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 101164197281800) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195149) (lf 8191291226307494019142) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 8412670155297269645356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570650179) (lf 1130514567479771162) (lf 5570650179) (lf 5570650179)) (node (lf 1843297) (lf 1044936278015803404) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 11208532131) (lf 9150539923744552026166) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874311) (lf 1130512369530224682) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032805) (lf 7305658335394219212826) (lf 8121032805) (lf 8121032805)) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 9150566945342316298294) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 1130531061228175402) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835916005) (lf 7305703371390492999706) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 900799099506311300) (lf 1116992772475125814) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 15436824666) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 6051162634893771505672) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781943) (lf 891813892429758502) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 8412535038512355262492) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1130507969470382092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967005383) (lf 7674728314962298044424) (lf 14967005383) (lf 14967005383)) (node (lf 3162383) (lf 999913472794493008) (lf 3162383) (lf 3162383))) (node (node (lf 120407194837147) (lf 119858310889516) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 137999715434528) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315920) (lf 8560181039900245147660) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342661))) (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 94569074278532) (lf 9150539925943575281722) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614601) (lf 1130531061630828592) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 1044926379994693664) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 954875280517398604) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 138003608412254) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 6493947543058389352456) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056413) (lf 792726998811541546) (lf 2056413) (lf 2056413))) (node (node (lf 29139004465157) (lf 116558702215196) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015911276699) (lf 1130496974890811412) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769417) (lf 6272559594774731063308) (lf 66526963769417) (lf 66526963769417)) (lf 3326231)) (node (node (lf 1279039888305635340) (lf 1008916274136809524) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926681115943860034904068) (lf 16845045792) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789603) (lf 828753600833699860) (lf 15369789603) (lf 15369789603)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 11543085067) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 9150566955237920948296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 138001460691006) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023669) (lf 8560036937906308562980) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 126458870685792) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 1130500272620437512) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 828752500516749320) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 210014640521278) (lf 104465953390654) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1252017190627065862) (lf 918828887084269612) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4228341791) (lf 137998775877654) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 828747003226963980) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 2080595991) (lf 126458870366260) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 1130512369127571492) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 693636811892932630) (lf 125909316706469) (lf 125909316706469)) (lf 3359067))) (node (node (node (lf 1105927) (lf 837769595577647158) (lf 1105927) (lf 1105927)) (node (lf 1342104577679573002) (lf 9150611993433217990732) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59928551661581) (lf 1130525565549002822) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 7305793448880598712356) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 16644137080) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 1130531058946473992) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 765686709349597192) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 1044939574134636606) (lf 3449251) (lf 3449251))) (node (node (lf 101165137297544) (lf 8265042159511796252716) (lf 101165137297544) (lf 101165137297544)) (node (lf 104466222612656) (lf 1103509462121775126) (lf 104466222612656) (lf 104466222612656)) (node (lf 14832738461) (lf 828753600296828940) (lf 14832738461) (lf 14832738461)) (lf 3359031)) (node (node (lf 10625756950164884652048) (lf 9150485880549023481910) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15503794375) (lf 1103492970520854566) (lf 15503794375) (lf 15503794375)) (node (lf 1108013067185963206) (lf 1044917583902081046) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3391845)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 9150593966940080570422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 1130507971886301232) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093924) (lf 891813891624452122) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 352267) (lf 12483354682) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 15436873824) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 630578720528236552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1693419988264583272) (lf 999900283486847014) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659219) (lf 7379535384781250838556) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1130517865075179532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966907031) (lf 891787498916200456) (lf 14966907031) (lf 14966907031)) (lf 3293455)) (node (node (lf 120409073868947) (lf 125355869110316) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 138000520839200) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 8559964871516177481748) (lf 123710025212113) (lf 123710025212113)) (lf 3260743))) (node (node (node (lf 1204363) (lf 819740903148535836) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 123157785346106) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 138001998348358) (lf 128106595131529) (lf 128106595131529)) (node (lf 860241) (lf 12348751904) (lf 860241) (lf 860241))) (node (node (lf 95118293049477) (lf 13690830859) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 1103464381204840456) (lf 11879702699) (lf 11879702699)) (node (lf 6510223433) (lf 7453178234893030866952) (lf 6510223433) (lf 6510223433)) (node (lf 2105565) (lf 8191291210914331230250) (lf 2105565) (lf 2105565))) (node (node (lf 10182981046450943836164) (lf 119857237147676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 138001058529300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1549304248956297288) (lf 7231790286609372577804) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3277083)) (node (node (lf 121506572181645) (lf 981896874993221684) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289283) (lf 138004279394336) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 101165002588180) (lf 1876069) (lf 1876069)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 109960223064116) (lf 4630683653) (lf 4630683653)) (node (lf 3288653833) (lf 9150611991234194735176) (lf 3288653833) (lf 3288653833)) (node (lf 8043708269824413548682) (lf 1130512371275055172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 7305676355290286866468) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 15033524320) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 1103489669972656136) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 7453223270889304653832) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 107764488273988) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 11543150636) (lf 12282159251) (lf 12282159251)) (node (lf 12819325103) (lf 1130494776001740822) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 101164465258508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195179)) (node (node (lf 6375596055) (lf 1117018059967332404) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 1130525563267301412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229124) (lf 7305649325995941199894) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539291))) (node (node (node (lf 581639) (lf 918834388870463542) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 119860995244116) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124497688531337228) (lf 1130525565817438282) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958517) (lf 891802892078989348) (lf 958517) (lf 958517))) (node (node (lf 2214731785) (lf 7822194192156302082076) (lf 2214731785) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 1103466580496564236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308436063486623812) (lf 7231916385199915925512) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 8560181070686570725444) (lf 3383707) (lf 3383707))) (node (node (lf 12349259912) (lf 8265060173910305767468) (lf 12349259912) (lf 12349259912)) (node (lf 140750240546992) (lf 1130493676758532122) (lf 140750240546992) (lf 140750240546992)) (node (lf 1576312652513886238) (lf 8560054939110678544396) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3359035)) (node (node (lf 1335331) (lf 8412634131997808754742) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 134701315194918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108013067185733798) (lf 855768595756744730) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3539301)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 3557138469) (lf 136351656640566) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874249) (lf 1130512369932877872) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 891797394520850458) (lf 1941613) (lf 1941613))) (node (node (lf 1400971) (lf 954873077803057159) (lf 1400971) (lf 1400971)) (node (lf 103915728511141) (lf 1117019166726881380) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 6124994647185017716744) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315284664) (lf 882796792335859750) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403111059) (lf 7822320292945868685340) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 1130485979774369812) (lf 16711622839) (lf 16711622839)) (node (lf 122059885166742) (lf 936823495189987336) (lf 122059885166742) (lf 122059885166742)) (lf 3227925)) (node (node (lf 8043618171440365453450) (lf 837769590141796404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55530236715075) (lf 134703328296992) (lf 55530236715075) (lf 55530236715075)) (node (lf 140752589668572) (lf 7010456383720266088468) (lf 140752589668572) (lf 140752589668572)) (lf 3490121))) (node (node (node (lf 1597587) (lf 1008892087766876188) (lf 1597587) (lf 1597587)) (node (lf 1324087979878400006) (lf 7822338331533634011208) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1044945627757707400) (lf 16443179096) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657384043480219696) (lf 127550328864800) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 6346382602072256233604) (lf 126458065379412) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 134699301470216) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 747672307484590088) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007229) (lf 7305793455477668479024) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670547) (lf 9150593952646429409308) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548475) (lf 1130512368053829652) (lf 1548475) (lf 1548475)) (node (lf 50033349713947) (lf 666609716570521612) (lf 50033349713947) (lf 50033349713947)) (lf 3490077)) (node (node (lf 990895282651873420) (lf 1008922871206674484) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125907840344261) (lf 1103478676735262756) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280644) (lf 7674737328758622568468) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 123154362794036) (lf 11074084997) (lf 11074084997)) (node (lf 7046832165) (lf 8265096220299510841420) (lf 7046832165) (lf 7046832165)) (node (lf 981897982089117834) (lf 1130525565414785092) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 828759099465662500) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 1117018060974129252) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 1103492968507588616) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 6494001586253917896712) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 1044943977549987910) (lf 3227907) (lf 3227907))) (node (node (lf 1499287) (lf 8043600165833586163756) (lf 1499287) (lf 1499287)) (node (lf 860289795624386718) (lf 138001058545686) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853205) (lf 1044912086343483404) (lf 14832853205) (lf 14832853205)) (lf 3391789)) (node (node (lf 14966579355) (lf 8412553067204515938358) (lf 14966579355) (lf 14966579355)) (node (lf 1468213065706651654) (lf 1130500274633703462) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 9003074085041038983332) (lf 7305703369191469744150) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3318163))) (node (node (node (lf 1630343) (lf 1008906381418037302) (lf 1630343) (lf 1630343)) (node (lf 837764100167843978) (lf 9150593983432754987092) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121509793849541) (lf 1130525566220091472) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 9150359765465805717532) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 1103472078054785036) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330785989) (lf 8560081958509419560968) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260681) (lf 999906875724726340) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 9150503889449974857772) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 138001058578458) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 882806691430170636) (lf 14967070927) (lf 14967070927)) (lf 3277119)) (node (node (lf 2886000675) (lf 8412670160794827784246) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 138001058709546) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258185) (lf 7305649328194964455450) (lf 7047258185) (lf 7047258185)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 112162668904506) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455614661) (lf 1130517867491098672) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693645) (lf 999889283538255904) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217674757) (lf 126457260073032) (lf 42334217674757) (lf 42334217674757)) (node (lf 103915460010125) (lf 137999045009434) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 675614716802023432) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 936839987864404006) (lf 2056379) (lf 2056379))) (node (node (lf 7748434236364146507923) (lf 9150485866255372320796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 1130493676355878932) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568218308758) (lf 5682263784414951669772) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3211543)) (node (node (lf 18143888236557) (lf 12214255668) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 138002265882656) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 855765297221861396) (lf 1859683) (lf 1859683)) (lf 3260747))) (node (node (node (lf 872488965) (lf 10470121500) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 8412670170690432434248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256454401242972170) (lf 1130511271360757822) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 811091) (lf 828753601907441700) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 14630469639) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 401453) (lf 1103473177297993736) (lf 401453) (lf 401453)) (node (lf 123709085524113) (lf 1044909887320227848) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445858999802391134396) (lf 891809489148756016) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 117108525670533) (lf 1117019161895043100) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548445) (lf 1130525562193559572) (lf 1548445) (lf 1548445)) (node (lf 1558295504352788506) (lf 6051225687487578062860) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244321)) (node (node (lf 2214846491) (lf 1026940568519524404) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 1103486373316771876) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304034852) (lf 693636808134836246) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211609))) (node (node (node (lf 13221601413) (lf 1105972) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8412724216084984234060) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1103496271203270726) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 7674638258362913259556) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 136354877988984) (lf 1695903) (lf 1695903)) (node (lf 11363716796102272647188) (lf 134699301928968) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14295916691) (lf 747672310840082440) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 1044949475108126800) (lf 3293443) (lf 3293443))) (node (node (lf 10134659209) (lf 8412553061706957799468) (lf 10134659209) (lf 10134659209)) (node (lf 17248542905) (lf 1130514567211335702) (lf 17248542905) (lf 17248542905)) (node (lf 15101305037) (lf 738667310608580620) (lf 15101305037) (lf 15101305037)) (lf 3424565)) (node (node (lf 999903581552459926) (lf 7527172402059630149686) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490512067) (lf 1103489671985922086) (lf 13490512067) (lf 13490512067)) (node (lf 135805324288167) (lf 1044936278686892054) (lf 135805324288167) (lf 135805324288167)) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 12214919222) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 1117019165653139540) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 134705744511064) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130791) (lf 792724799788285990) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940557) (lf 6863008536317934354460) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 1130496974353940492) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269653364884) (lf 1044936277747367944) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244301) (lf 8560226107782356140102) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 116559775957036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644392003) (lf 1103496268250480666) (lf 6644392003) (lf 6644392003)) (node (lf 53332690018385) (lf 7305793435686459179020) (lf 53332690018385) (lf 53332690018385)) (lf 3178821)) (node (node (lf 11476967587) (lf 8265123229802647207990) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 1130514568553513002) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032777) (lf 747682206444732442) (lf 8121032777) (lf 8121032777)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p36924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x360069027205140ce02b8f52a057026424b80e2a04f40547f482b900ea1aa4353869f0d3a0bd41ab823f01a2037c0de81dd03aa00e40f781fd036e115c813902b171e2dd45818bb917ea308c60d819f0a6a0a04478502b80d640bc8159037206609f413f8af8a06f2e7c81b8b7ca0571aa435381b70d3a2bfc5da8b7317162ffc6028287033e14d4478502783b203447f4902b16a1003615c8075001a07f48139028a07740ec062503d8ffe1c8281dc7210ffe1c2a81cc4270bcd40c6062870b0db21c840a6502f811a023c5b9500d81f203c456e500b80ba089a006c00d20610f865ba81c716a90ea6407871c801b003435486a50572024c81282a500ea1a9c32d86590c92032c0de81d903aa40340479039047e090417a902f00a6021c05d80b7036a04cc01d83a907c217541c9847516ee40ec13e900b171e03dc60f503b931e08744a7500b84fa402c5aa503997722d2c5b78b87206f03d481ac06b1ff13f860628fe10de140b615c8075204f0bd411f500d857201d411f82f517ed003635486a50572024c81282a50d4e1a74011803500723fc481880cb01be06f40ee80bb016e115c0da8459033600340ec9026801b00d47f881ef0d521a9415c9025054a023c816806b001a40d45ba8c231836043429a8443201a05fa81ac25504fa40cc618816515b140ce047869d130e098c3a786d50e12031407a8b6d0a6a2eaa006cbb916de2e1c5e78bc9021a03d400650318d520ae4351869f06ae0bd41b8502f98160954565502d8d521a9415c9025054a1a7c815835705ea0c145ab502b806a3fc401c869d01be07740ec845716aa2d2c5a28b5f16ca09f429a8986a04f409c5a850298d521a8c1b8502797162fd45b98c0517fe03d4046810d001b14d400650258d3e081413c5023883e0f32810c1630a351b7636e87230289407e0e38144a03b0ae4186501b8c1208b280cc6d10e3a051a80bc8110e55405635486a50d3e0aa41568097056e4042809c2ad202307fc13c4789901e1e22807c0c50e161b643c683d68f3f1cac397c8110e1100360bf872b0e5e1b5436e87090f3e0314006843ea01b1cbc3f8879ea01701ac0478ff8a0131cec0f3500781ea40127e5c6a90d463f2a802c1e5200703147f0873aa0031a7c34e8fff812a06527fec6a90d461a7c7fdc35705660dc27eec65d0ca201cc03a830d1fb93fe60868ff7818a1c2c7fac6d90e42051a7f9c05d01261aa435380fb044e02dc01a8165036a3fc60ea8fc28e8f1c8c3f887469fdf1c7440786f09fdb1cf47f5c8110e293fa634f8fe7812e3f9a7afc47508a51d2604c8f5e8dc31b843a44fe38d3e1a747f14fe7856e09d2114c229004608c27f2c0951fc7045c0cc4fe1901e1c1a7efc05b016d3f7634f80d701b20d5a7edc35703ba07647ecc65b1e8d3f5e34f8fd581963f4e06683569fa301d47e7c2b91f9b07f411f47f580ea0ae40fe82408dd31ba43fa4fcb82020dc27e4c6a50cb2192402b80590ba93f1e0128039044d3cf602c8f3c9f8b2084377881390261a827e1c69f0d3a3f0604a81989f7f3d142bd4fbd8cb6194428d4fbb8d120c4c0ab82d106153e3629384af0bfe3e323b6c675076a158c27e46ed8dda1db27cfcf9f0edd3ee633a86969f6f081c10486649f2f0cfc2b38f968dd71bac4054fb582ae0c327d9c0ad09293ec640086ef10423ebe33c86c69f5b200c7d5c8170eb93e8e350858b1f4620527d4c20300751b963e486e5104a3e9e33e86c68ecf208c3b34fa58b0e1ed47d1c8170fb53e8633a84d90aca04ec27f4f9f90461d6a7b1c2dd0ebf1a847b1875e9f3b19a43484f9b8d961ff6338868106321a5a3e3c7fd0c891ede40387b68ed7208c3e346e78dce1dac17647358e6a3e66403875e9f2f02b40db4f95867e1afa7c9c2b704e13e4615a82729f1f158c31283c109153e363468f8b8b0e132e40288070fb9130626080cf09953e2633985cf0d7213f27c3c021006e0f2a7c2c20103fe3df27c1c32f1efa025c0ff82b704e53d261c48f489f03026424e838908ad3dfe7bf8d1707fa343a34dc6c90d353dfe7bb8d1908023432199c69f06720cca7bec69f06653dee06580cf0af53de619e86be9eef104c1fd8d109eeb01dc34283ee9ee70024002800107f60f5c0a38f718f1e3dbe3f887229edb01dc24e85dd87de17642ee86649ed7035406d803a9ed318647b3c66b0b7e3d9635087e91ec7201c40c42038402080c33245178d0a145c03b849d07dd3d8604c8ae31ebf127c22b4f5d8d021a527adc6530cbe14627acc6cb0d353d5e33f86988fa3203c3e84f558abe12527a9c0710862021a7a8c6290d7d3d3e24d84c89e9b01c408080869e9701c421780869e93026424e844e9e8f194428c451d8a3a195428b4f458d461a9c2ce4f438b22163c35f4f4195b214d45714f3781320e0c79b4f3f893201dc20f838107dd3cd624c8f349e7b01c40818f3b885a021a79cc0710932109c1f74f3788e2125c2274f35884e1322799c56706821afa798c5670d7d3cbe35087c71e5b208c4094f2b840a09c2794c6690d1e16e4793c8030fcf205c3f34f258cb61934791c6291e43157c35f4f1f896e12fc0714f1d90023c6e41188209e3304740c94f178cbe19542f34f158cd219ec3484f1389ba137c01d4f11840a0ad412344698c3611a2346c6690d193c3e25484af14c5) (ReplayFast.packedGroup 6 0x2c640da82b10996245411f8b6f0ada04a4011821d01fa289451880b90782140a3aec6a90d460daa172c69f01860d0c35486a305ca28d418c836a85cb030c34f89db05ce0b940a1867d111e224c1a186a90d3a1a8c334875d1e76289409d81350ede065c3b28b7716e21df40b2880d156a0db47fe84cb04b22dba79dc69f0ca2196c2928a1d0a360f9c519475d8cd21a4440188170eba1dbe090869f05ba2682375c6eb0f71132e1588fcc8333132c2c440c38ede030c84f8b790d3a1a7c449814315e22cc47a381990042065444786a90d4e1924351865b188e13fc51284ed187e3e7c51781bb02d2167407d8f3a9f3f192432886a30d3e196c2918521146a287434a84210a353d1e0a1865b10412bc632d81111f8620860eb8f4681872bc434f876f1342224c44780c31f3e07541ab82b91fc619bc32c8651146617a42f9869f0cb60c644108a349f3f1a7c35486a70c92196c58c81b5122a04a427f8a2481871aa43528baf16ee0d745ba8f9f16de085c12480c316e20a9415c90249f3f2ebc1ae8b751f9e2dc41278165156920867fe8801104620847d788ef8ad23d1a3b7d0a10ede0844118899e8edf423c34f90a10ede23bc0ea8357056e0d7435486a5054a267c4ae866f0596085c7cf48ef86ba3f5c4418b7521320adc15c8b73214a07dc12488ef16dd4266328869f0cb6413c1ab81dd0a311dbe850899f21420b2c190876f10461d6c40090a92132285a854c66f0c92196435286790d1e0b6c2f985fd04221744508508f985242844cf8aa52142192432c86a505960c843b788230eb6200416d8211043a28442e885f31ffa0c6450b4ffd8cf21a3a578cffd03aa2dda3a8cff50ea123be35486a716da2dd45b980f5049e2ad44778057211e059413d827f036a02dc57850a7812a1a7434f8199032a1aa435380350042044411382990375429636c8bd6a147205c3e450a1a142428c3b450a1859a19f4176814321423e9c41290a3902e1dc482e50a18ca2196c2b48518900b201c402470f8e1e031284fcb791fc62d6284ec31306d5426e5ab8fe316ed1ed640b87b4a133192432886a30d2d425e33782cb05b942561658320a12709e45fc509185960b6a835c1d506ad3f8e0e98fe2a0bb0b341a283208e2b1c5440886f29e833d0455a502781860af4814414d80d6301481381cf0299413e34f81d905ee0d5a7f9c25517653f7e07d905c975f04447f840c381860af436c4aad83fa089a36ec0cb01a23f7a2b6c56d0dba2bac0ce8af08dbb068c0cf8b188adb2c6c5b681a115e908c6337856c8187030c11881bd0d3a1a7c4c38961049205e436e88ef82c608d236ec69f12c20d0c7e180350042089c550894f0adb0b2c7cf40c38462030c0de806d1fd21a7434f898712c2093c128907d02f215b45618ae7156a07dc7e18263006a008401b810702221d441158f61155a1ffc2e58ad90dae2b441bb804f003508d68358b45037e2d1a118c251049e09247f48baf0462421c5614231849209445d782350da201b47f4816504622ed45a58b1f011e042436e908884633fa4118808f01163fcc57f423180ae1924353865b02ca13fc827824904a22ebc11a86d100da1aa434e869f1fe608c411381bb006200d40cb90890fe21c8c8488b6916c62c5c2e58b5b09da2bb40d188eea123051408681091631422603690758e1a0312827c24904a22ebc12782350da201b47f486a90d4e1a7434f8b4717162ae483a8b87011e059458d8109028a1c747f98227101e2bd40dd8031006a1bec0238197014606845b64baf81ca41bc07c80f5175e2e8c8198b86846b0b8c7eb8fe90492093c12882352112423c5618bb5180e40cc827508f80da4236047826321170314397874e8e9b203c3a6508981d641bc07a8af51fe62e1a843c06d0dab023c06287090daa1d3c0fb8262a10b1a745ff8f8117f9420e34e845320e21164840c03f014941fe3ff8744a0fb09241278abca0eb015c1248b868da31a7c0ec82f706ae038415b86d102c641ba368cfe3205e1b4259ec73f0deb1ffc37a46d19fc61b440b1824f15691b460b1816120ea1b4439d8b3d049e2ae259ec69d03ca07ac0ce857d167a15ec2c08b3ea0eb01b4821c7070189401634e8ad91f022b5236cc00d20ea410c36c81d91fc62dc45c481bf02c605845608b2300d2067480246d9801a410c83a8b4f0db207045c450438d3e0224046808f16e22f4c0ea9042a0eb03d45c446d9801a2d3c03580c50e161b64390907520f701ac0a3507980d640c283ac107021a41d27cfc2db1f3e0c8283bc8230edd403607880eb201a3d7c55450759fe22dc2839c0df06ad41c634e80991f02114c585847518c141be07a80f1157141b67d6868ea0d707040e38b6c8dfb204437e4f2d8c8a1a8479687f89f8b3f1436350698cd23f147d746ef8dde2084363506798c2143c63b506580ba02da831c8110e9d41860df819f018a029482fc707101e1bea82ec09300a602da82dc69f1465416635486a720af057c0da50558d521a9c029805503713d7e24b8f5e8dc71e4c06286e30e21414e36c90518e160312827c633180141361ba900ea0971ffc3c6504980da01bc5f2504783de09e27afc0930d3a3d7a822c37b07b9410e7e182b7006a09e2820cc1b1f02305a81fc37b0a6a11127f1c0951fc540de7c08c66a04f041c0868ff116e5)) (q (ReplayFast.packedGroup 6 0x12947af90cb00f62c2c0cf908280f7023403483d900f60fe48308b08a19701a45ce90bf173142e606880df0d3a3f640ec81bd00d20234062870910221d3c3cd908b08ae0dcc7c0870b0ffe1e3485c8ba3173a43261ff83d8a1733f64068869d01be07640de8069011a031438488110e9e1e6c845845308b23e04383880f0f561b146228c410b060ffc258508b811a1a7434f86c517ba42045528c430a6a23be51682630886111418f86c111dd422634e869f21122e525b6cfd903b21c8c85b80dd0d3a1a7c07780f101ce03cc5b68b9517562e3c57a8ba321663d7c5c59089973e0c7429a8a2c9fb31c8c7ec48ef8c460df41bf8f2c8e471c8c0ed8b4f049e2d5485b8b4503ba2d641258b4b213e2d4418e88ef011a2d1c0778b1b837a01a4845826691df0374068869f03de07dc13c8b508e471c8c47790c9216e2db4125824f05ce06f40468b8f163642e418e834b0eee1fc484450c98e462e5439188ef049e2e4c1ae8b8ea12707745ca47fb902e1fec322501983fe0ab27fcc1f7063a2e0613d826091df1c8c5c447518d8a2f72391c7510e4623bc5bac35d17b523be3a887230db32f5c36c90288e4703bc85b81bd00d223bc39187410fe21c345ba472391de2e0439187f10e1a03bc85b81bd00d22dd61278b75011a03125c0c1bd01de07ac0ee90b700d23fe45c1858117013fe60de8ff3821a051a591c27b0db923be1ae90b716ee023407781bd00d23fe23a8c751174e06f40778069011a40ec8324751a16e06f406e806911de2dc45ee808d021a406457e90930336067459186dd04f63fcc5e9831d218e0b945d981f30ea20982863c6a90d460db27f9d0b305263fca849d01915fa42dc5b881bd01ba0344034869f1fea0c745e98279216607fc7f9cff317ad406685b8b71011a03bc0de80dd01a201a434f819f03ca3fd43a0831d0fe22f4c380827504f600fc0514ff5821a02347fa48efa16e03bc0de806905ce2de40869019033623ba80cc2e702861c7480c803f00862c1c5e082e5049e404280cd0b716f2043407781bd00d201fc80c86f0a1030374068869f03de07dc849471d87e24204622871d187e103c6235081882a311a38ed0b716f2043404680ef037a037c0658069028e1c7440786fb0e76431c0f3857d098611642419081160d431e06580d1033a067c5988b0700b6431624180b89feb05f47fa872ca18700fc0cf80a2a063001481850c180d20114208807ea17f0fe41ec50bd80d2052a85dc6c5180942e65c5909f170d2c6e06580dd01de039c5c38b1b15e942de0b98ba6a023303c1738b548e5f006c062872f0da51d4e3eb875297731a7c5dc8bf5012e404284fc1ff213d1e0e3ff8782a16b07fc15447938ef61e4a859c0930d3e0a3c13a505fa0be0312858c05d052642be0ff8226a15b2044855c70901891e7e18e80c50f3e05f2854c04100d203bc0ce807f0e2a04b2800c1bd200208d2853cbf5063a303a850c09704352c160cd819f05ca2c1284fc69f012e0a3413b509b83fa40b284cc06115592cae03480e721312c7e01f8041163e2bac1728b2aa133028c03f908f8dea1bfa832c10d0289409618e82609ffb01d42654fcf811e09827e6c6691ff93e7e7e1811103753d1e1578278974f030c3e4807906262e9a10dc69f04353cee0908168974f3f8c32e865102ce2ebc1854771902e1dc25b7c06901de07040f28145163340f439f487d8f661dec38247038ea61f5c38147c981860c4c5bb476f8cf21a462b58f8c85cb024c07e829920c9086e10282b504f106565b8824f16e9030e17280c3068a1aa435387c9032a06d458c86490cb6242c4cf812909fe27ea0cac76f03ae3f0c08380950d3a1a7c0ca819b01860b943e4869104360d1443e8fe30386194432d81450e3a203c39d81e90afa2d6e2bd84a10a351dbe7f18fd884370d147f1821b0ede1a8c3548343214e0db210dc69d140a220443e8fe3012a1a8c354834306da1a9c34f8b4b133e084c10d821712ba2d6c0ca8fc3037602d401b8107051e27c422a8b5116be098c21e8b638ea6006c3eb86de96b73f8c3b74b1b85320b12578c2b1047d2a7e3478a1d8d42200c40b881491df07947fa873e8e971d843fb874a8d23030c17283450d21223e328865b0a291a463e480c306861aa4351836b16da3f8c4478ab916361a9c32486a30cb60c6450b84ff174e27ec27685230a4a2e64506869113c9223e3e4807902d11f263e48fe315e11f2606183430d521a8c1b680c306861d7455a812105ca223c5bb83190f91223e1a2887e8f932a7c17287c9133e285c16582dd0eca1df44068ffd04b2094c5b784cb16e11f26172834501851d7635486a302ca0daa172c0c306860b943ae8b450f921aa4351882182c20daa3e4c75d16321a7c41087c91449208635486a70d3e06d448a812913411f2635386490cb613fa3aec2e50d3e224c061869d1fc61d743b781948ebb3f8c17280c30eba04447e1876f83ae1b145b2475d9f423f8c1728b170d3e1a9c3518a2521360c6451a8b630a4614942768169145e28745ad8691885a1672172c69f13b619f434e8a2d01860d0c32d81430eba0c644d08a350cde0b943b78fa1144a133c79d86911006205c3e488ef0a751dbe34f88930d3a196c410819485cb1a8c35480c306860b9434f889313b60db44d082e7111e1a9c324865b16e2) (q (ReplayFast.packedGroup 6 0x2f3c220826508b2028413d80bd15e92c5e0ba81770336076c3a890b700f6428481781bd033a067c86a8b1715da0b9486f46dd83362e740ce819f166e2c2c17286dd17022f1a58fd0b700f6428481781bd00d2031438587ff0e421c1c407873b000e1d4406e80d717fa2d4486882e520ca2ed41718259048a17846034261a16e01ec850902f037a01a40628707101e1cec1308b1f03ca2eaa58fc07b214242dc5b6902f037a1a7429a8b1f1f0240d45af4b1f800e42dc03d90a1205e06f481a8b5c84c342dc03d90a1205e001c0de8069163e031438488110e9e066c0bb8b3f02ee066c85b807b214240bc00381bd00d22c7c5b680c50e161ffc390870910221d3c34e853517f63e045cf819d033e2cec58682610db92fee0ba81bd21aa2d725b6c07b000e428458f90b7205e06f403481d9164e0c740628b6d0e122044395874f16f705f400a826696db066c03d90a1000e2c7c0ec8b27063a42dc81781bd00d2031438488110e9e2db459fcbab033a067c59f8b110dba09ec1324b6d8d8a2c9e34e8c4118923e0429a8c42963f421429a8c04800f2e9c34e869f163e28b458f8b6d000e06f40348b2716f607747fa8b5896f742dc03d90a1205e06f403480c516f62c9e0ba8b26963f2c7c85b807b214240bc0de806917f603145b680070ea242dc03d90a1205e06f438488110e5605fc08690b916b12fee58f90b700f6428481781bd00d205ec0628007037a1c2c3ff872116f615a40ee8723a1aa1c8a5bdc707101e1cec5b68751216e06f40ef835d03ca2e4a5b6c007216e01ec850902f037a01a40a181d90e46031438488110f362db481f8c4296db42dc03d90a1205e06f40348007018a037c068869d166b115c8658383187d2c7e58f81dd163e07648674b27963e07643a8807b06ba42dc591d0a1205e06f403480c50e161ffc39090d516ad2c7e0cd80070ea242dc03d90a1205e06f40348b95033a067c0628b31160e1c2417286dd10222f0413d874f16d9098613d90b700f642848178264800f2e9c85b807b214240bc0de8069018a1c1c407873b000e0984584d0d31715098600390b700f6428481781bd00d2031438488110e9e1cac3a880cb01ba0c740be801504c21dde13d82c4842b11642294007a16e01ec850902f037a01a4062870910221d3c39580cb01a2066c00382150ada1ddc18e90d7030600540858261166a09ec02f80b68eef2e2c0ce8b26842b001c0cd8215216e01ec850902f037a01a4062870d0fe21ddc38488110e9e1cac06580d1163e0c745bd8183218a005c00a8b0904c209ec05b90d907fe2c3a58fc19b042a42dc03d90a1205e06f403480c50e0e203c378875118022e2c1ff819f15fe0b945da804300fd001e0cd90b700f6428481781bd00d2031438687f10eee1c24408874f0ea20af40bb8b7b218a2fec0038043163e2ed457c8b2304c12fee03d90a1216e40bc0de8069018a1c24408874f02ee1c2c3ff870d0fe21ddc5bd90c502ea066c3908bfb03b643848718147168d438e0ce90d5162d438685b807b214240bc0de90d521bf2d445768b4b0dba2e060f98b80a1ab01a40a350c5833e2e2c5c381f3050209825fdd0b700f6428481781bd00d2031410a817702ea066c38488110e9e1b4c1a180df01ae034435386490d3a1a9432d81df17f606740cf90d5021e2c2486290dd09fa0ebc22b803b092207bc36e801b04f60dec1308bfea1bb043c0a050d58d8a2cfa862c0df0196034434e845301722c3429a8b10961301ec85090b7205e06f4031805b21ae2c225fdc07b21420d0c85b902f037a037c068869d17162eac86b908917320e0c22b4b7b80f606f406e80d703fa435210ad0b700f6428481781bd00d20314383880f0e762dec5d390dd17fe2e2c86890d306f61c24408879b0da61c1c407877f0ea242dc03d90a1205e032c0688069033606741728b27176a016c02190c501722fec22c83f9087e0e8c0ba8215003543765d390b700f6428481781bd00d2031438488110e9e0c7486f826104f6437286fcba7063a42dc03d90a1205e06f403480c50e1a1fc43bb80dd01ae07bc86ad0d5047d43763a890db8196037416250d9a16e01ec850902f037a01a480750d780d2031438587ff0f1a0fe41ba83d8a1ab0b8c1a550c58196034486250d3837a0792868c07b21422e2c85b8b73037a2bfc0cf81e496f7037c068869d08a6115c2388f5f08b242dc03d90a1205e06f403480c521962dec584803f20c22e62867c3d5219b194432d851ea1971c2c3ff878d06e601a485f50c385c608fa61dc35d187542e61ae8b56a06f1bd43d74fd983f607e43118f2c979f0c7400cc01904cd2ee637183da96db01ec8508bf9216e40bc0f982628ea301ec00690c68e4731240ed8b58832b3d7c621407b96da3f640ec8723216e01ec5f88c4917060654602831d0ea12c6e81b8c6e8ea3065460281f7216e2e0c0468b1a832b0374068869f04f207fc1258bce80f73f640ec90b900f61d4406e824f04962ee203dd0b9216e01ec0ca50b9974e3f640ec90b90d8a2e5285ccb6d037a01a404680c500f61c1c40786fb1fb20764362808d01ba034434f8bf904ea42cc13d90c3160d422e3628bf880f72db40de8069011a031438587ff0f1a1c24408879b0e9e1c1c40786fb1fb2076406f80d10d3a422c7c0845308ae11641b990b90706) (ReplayFast.packedGroup 6 0x25c0468069018a01ec003869f055e427c603827504f209ec01581ef029a2be40ca8c5c95f31a9c34e86a3094215ec07181050b39065638488110da61c1c40786fb011a01a45e38b0b008606520a6c08d00d2031438488110da61c1c40786fb15f2010c1258be915fa0dec0a64af98e1220443698707101e1bec046806917922be41bd803f029b05340514aa7811a072403480c50e161ffc3c68bff17a630ec5fe850f154d30ee0349044954f2d4410ac10d05ce41e203dc07b042a1b746248aa718751b7636e808d0392315a36ec0e701e61b7262bc69d1f02315c03480c50e161ffc3c68c6700d20f6a62bc69d1f02319c1fc83ff18ae3cdc63b421580f608540778baaa16719643288ff58d3e3f662f88a32980f0abc859421580f631bc10a8c49180e30ee5f88c3b0019301e03d8aa79876301a10ac07b011a01a40e480c50e1220443a7879b042a42845538c04842b01ec04681c900d2031438488110e9e2fc410a8c05063a07dc133421580f62fc404681c900d2031410a8c07849e308a581c0c50e161ffc3c69044842b025c38488110da61c1c40786fb00f60234034869f055e42cc13a8279162209ec0f7803f032b4314051843d029b05d400d407b800e3fd458186c500f603bc07380f3032a0ae4603800c80f701ec7fa8b030d8a02640e5808d00d21a740628707101e1bec0a6800d181e18cc62282150329053604681cb1fea2c0c3628069018a1c2c3ff878d0e0e203c3d5800705622c8c0a68be1988a0d7461a421584fe125c10a90c496073fd45f086c51fb203c407380f3032a0acc5814fd99fea2f8436280990d3a038422b838306e63e040e5808d00d2031438587ff0f1a42dc1598fd917f542de0348b27217e30fa5f0cff5000e2f8407780f101e62c0c603cb2317452f8603d86c50d3a3fd47c080990396023403480c50e161ffc3a290b717f6432c6038f37092e115c1b98be0a19702340e580692193031438587ff0f1a2e0285bc08d039601ec3628069018a1c2c3ff87450f1a1c1c40787ab1fea001c5918c07029b1a747c0814d20a731041ae8c2e96eb2dd45ee504f85c60d5a591c0990d3a2c8a603c00700d21a7c5f68c4503ee0d5c17182369647125c0828b2308ad053603483ff01321a742b583d709620dcc22c845480f71a747fa8f81000e194434f865b0d8a01ec8508bf905720d5c182851e80f71b140a6807b056e0abc5ee824f181d01ee0a68ff500f61a7404c869f04f200e422a845903fe09d413d86511f0219642f881cb011a01a40628707101e1bec86290b7016a2fde82d8177127905363628ff5039602340348bf917ee01ec829814c97ef1b145fc82b3180d053639080070d3e0d5c171814d16a2413c5fb4b0396063d7c60f407b8132001c34f80e501e2039c079807b04f200ac0718497183e42cc58750c5807e029a85bcafd04962be27fac5351fea1b1462182b905662e1a7fac5350396023400380690d3e1b14621835705c64314062870b0ffe1c847fa90b6a18b03bc5cf50b98c66306a85bcbe90d8a310c1278c3106ba306a844c069207f0dec864500b80d243227fac30520ca2c5a7ecc06920a62f82581c0f101ce2c0a5f0c0690f1a0f641fc8be1049e304a603cbf5049e2f4a5fdcbe51733093c60b4b879836093c5f44b098d3e025c13c802b0d521a9434f809704ea09e407181ff16112e0603483ff07b52d8e00b83d6964700b40714b1f84fa409a584c0ff05591d461258bc8800f001c5d3471d821a435236ecb111ebe31da0cacc49188a2c1c29a819480f7301457f8c010a6a3d7c5ff4007800e03c40778b8f00f609861ae8b9280f7001c07780e715ea03cc5d18f5f173e01ec8508b8b0d3a1a7c5ca8261063a0ddc5168b99087a120c50f4261800e03bc0738af501e62e8c7af807b21422e2c0788b8f216e40bc5ca9089063a2eac0ed8b47021a09845c381fd0532402a130c069008607cc5b18266800f001c5d34181863a060a003c261216e01ec850902f037a01a459181dd03b6001c36e8181215a1caa0c0c17f0302043418e8b588dbb01ec85b90a1205e06f40348b090189001e0cd8b1f00f6001c59181dd03b609843a890b7214240bc0de80690d3a03143838709101e2044378872b0e9e1e6c36e8f81170204340c1831d172a310c38e8445176b002403f4b8196b22d7c5bdcbcf08891b76620831d0db92c7e59181db163d2cc61ae8bf6964701ec3a8800704c242dc850902f037a01a40628b3106ba076485b807b214240bc0de8069018a1c24408879b04c21a745bd8f811646005c086844516bd2c8e85b8b2300f52dee0038c2e96631c24408879b0e5640bc0de869d166206040bf8017167e0c746208f81088a310a598c0cb01a21a740cd8b3f16da31045ca8f81033a067c6218b31160e016c221845901712db634e869f16cb0c745164b3fa1762fe2388c71101892cee3628c6e954f0c7429a8537179e09941338441154e1b0c7ec4b1796ca14d45af47238d8a319a130cb17216e01ec850902f037a01a4062870910221cac3a78b0916f6098458b8b090e161ffc39081dd0ad206f40bd831d0e452c26383880f0e7601ec8508b08966f1ffc36b4b1784c2076c0bb819b000e1d4485b807b214240bc0de80cb01a201a434e80c50e121c2c40887ff0e9e1e6c3908b1f0dba3e0458b9093173e)))) (q (q (ReplayFast.packedGroup 6 0x196432883d516ab17c45434af58f162a9e408879a8307065425280070d4e1a7435181830b3a15ea3a8c097055e038a229c09908a5060e0e48195011a01a4250849f018a1c2c3ff878d03062f948448be8830702340e48069018a1c24408879b0e9e127c250801903060ffc62e8b550885060e04681c900d2031438488110f361d3c250849f0032060c62e8b5515ea10fa0c1c08d039201a4062870b0ffe1e3438488110e5600643a8831d16c6060a3a8c08d039201a4062870b0ffe1e34553909f21121d420cac4a500320234034869d032a2dd46248bdd1882072c7c08c43018a1c24408872b0f3630bc2224b75832a1c8c04681c900d203145da870910221cac383880f0de2072400c808d00d22dd45e7831d0306001403f4bcf8d3a3e0438488110f3600640468bce987f03f40714c2f8d3a3e046218019011a1a9c3528373002e0ddc0bf8c3f04a6092c0cd8c4b178210842e5806505ca12441e64bcf8d8a31bc602843f180e117c5884bb5882a1b1463e4ba38d8a2fc25bac707101e1bc40348bb496ab033c06a808d08b2116c22f8c4f1616301c02f8bfd1ff202ea57ac08d179e2ff4125909f178d1b465e98c0715f906561ff808d00d2065462481cb177108d65838c0717f106560468069039243220a6c3ff00f701a40ca4019800e01ec00c814d01ca03bc07880e701e62e545c78af50566024c5d1835d09362dd20a6c14d046a00346234235829a001c03c869f0562311c1ae8357060a05ba0a6c14d00f605cc623903f0da2143c11a9029214a023403480c50e161ffc390824f0e3a2d52368c6510cb62f945ce8c170a3606fc3688c2ea07f311c003865d0ca21a7c159835706ba3ed2623c14d00f60064046806902eb31042878b59021a071c7fb414d80320234034814d02ea00346238b95080606fc7f9c0c50e0e1c2c40787ff0de21e340cac07f00120f5a0a6c3d50d3a01ec003814d0af6006404680690ca21a7c32d817517320ac480580c5032a3fcc621500b82e61a7c0df8235172a3fd61828356832b0dec03481949fe70d5c182851a9fbb03f46324175829a02340348be10f1a1ffc38580c502f205d25f0c069210a0dcc1bd8b9f0d860f6a5cfc69d08af026422b4b759fba038a0bdc7ff0f1a0f6a0a6c07b09420534630817b166318cc60b417b803201ec2509053029b006403d849b029a31140bd8c1f001a093c5f6417b803201ec24d8be1029b00640a6817b001a18cc607417b80f62cc40a6c01900f6127c7f9817b029a033c070808d21121e2c162881104f61d3c132417b96ea01ec24f80e10032001c34f817702f63fd4621835705c60c145cf8b6f16bd3fd6046806902f230ee062870b0ffe1e3481f4b7596ea30ea7f9cc4306ba30c261dc07b0ca2128432c8ff496eb006403d814d093e0384046800700d21a7c0bc80c50e161ffc3c6874516ea07dc8448237209e310a0a6c019029a30ec850800d17f130ee03d814d1663127c25086590ca217c4598817920b52cc661d90b8829b00640a690a11661053603d84a10cb219442f8814d20b52e1e35386a50136117c248869f143d053600c808d02f205dc7f98b87029a301c598cb3117f1053603d849f029a2bfa7f9c07b093e05345ff4b87807e0dec22f80a50dfe1ffc3c6900a803301ec003865d0ca21a7c1a1801901ca03bc07880e701e62e3c62a831d15ea024c5c38c6118ca2e745c4850f06222d1c636c2e713b5318624d84a118c12e1e00c80ef01ce2bd404980f1171e315418e80e5000e2e1c0ba8c6580ea0ac40714b8780f6127c5c34c559716301c57a4b0f961e301c6004b87803203cc07380f100f601a424d8c6b183e2c3c1bd8c07180207e4408878b154301f41eb41f98e561d3c3cd81f882eb0f5485940198d3a01ec0038019093e15ec2be809908ae0e0c1b9845308b23e045c381c9011a01a406287070e16203c3ff86fb0f561e343908aa1189e01140ba8c671732305c5fd907104fe029a5fdc40b09612e6604c869d08ae0e0c01684530d4a0ac459180e301fa3d520bac01901321a7403d849f08ae0e0c7c080070af6114c22c8373170e02340e48069018a1c1c40787ab0e161ffc3c68aa1189e011438488110da61bec2be81f7003605d48418c65082a12c2550c06907ae100c1fc8c5480332e1c0e4807b011a01a406287090e1620443ff872b0e9e1e6c390801903f231742878ff316bd2a768338b60842b0724046821480332e1c04681c900d2031438587ff0f1a1c24408879b0e9e1cac18e81f90d8600641eb46c3880631b200cc74f011a006229bc0cf03f7038416241f9863a0724046869f0a6e2f3c22082671126099422c8623002a07cc0fd81f904f61b0c0be819b01423cb454e8aa100ba02fa5c3c1c900f602345c3869d093e026422b837300723e04034869f1732086c13c82af018a1c2c3ff878d17f6421603483dc97331a7424f809908ae0dcc21d8069210a1b8c5cc4b87839201ec0468069018a1c2c3ff878d0e422e1c8508bff202242de5fe850f1fe62d42808d0a106f62e6603483d70806300a5c3c1c900f62a9c0a68b8700f607240468069018a1c2c3ff87211732319e0348be50a1e3fcc5a74b9980d2031438587ff0e420d0c5cc850f049e315e034901102962d525c3c1c9170e30ee046837b00d22f2606281958e161ffc3c683dc829b) (ReplayFast.packedGroup 6 0x184621886111f92021a38cc0070d3a1964328869f159a0c745168f410a1e3f62385cc4501ee2e5236cc007157203dc56e43d997fe2f4c03680071586040481786a90d4e1a745c583d90db2031407480f715fe300404980530e0e422c602857b0972415c05c470780a6040403980868db32f4c036870b0ffe1e3459f850f208a2ff21eccb8b17fe2f4c03683d9018a03dc600849b167d0f665e9806d0e161ffc3c6908b180a1d1424d837b18020f641fd8c02888b1fc438c43e180d20314034870b0ffe1c848618144800f001c5d3426185ce051210dc6c5170505d63c486f0803301a40488c3a800f05d407780f1171e001c0ba80ef04c1001e0ba80f101de2e3c046801902ea0f840798007088a0ac403a8a2b0d8603c4073821b1646310c582879d0ffe1e341bd806915410f861f0831d000e00640ba80f101ce03cc10d80e5088a1a7c34e888918ca126424d888e888b00642228bdd032a00640ba80f101ce03cc10d869d00fa094c5228425189511161f0801916d90f860ba80f101de2e3c0ba80e701de315210dc69d0d3e307c6228b65161d060634e8b1a82eb05d40c083e1001a086a1f0c175218d0df60e481bf17290c7e22c84c4830306040ba8019000e1a7434f8c1f15460df40068bd707c2305c24c844517ea28b418f82530496302c18c89c115120b6c33c906c888b0adc58443e1801a2d8a1bec175003202340348c0f03920314384870b10221ffc3a7879b0e420f8460b837d088a42845bd8bf4888b303c0e4870717ad0f860ba8c0f0392023403480c50e161ffc3c68181183e1c8c24d8be086fb1a7482041818c66060210dc24f0db106060c0817504360034598808d02e601a45eb837d018a072c1f0850f18450df638488110f361a747c08c1b00320234222844306ee094c2548c13184e1084522421b8c6605d40c08019011a01a46078c1706fa072404b821b018a2f5c38587ff0e421c1e383850f18ad1c8e60787078d8a308a0c0c01902ea0604850800d0c660df634e869f214e28b20c0c3d50e4505ee18e905a82eb05d4158800706fa05ec0ba82b100ea0064046800700d21a7434f818111de0d5c1718305166a031438587ff0e421c1c5854b35811a01a4062870b0ffe1c84585849916a92c2e034906516c123be0c0817b02ea0ac48508075003202340038069154a031438587ff0e4228ac36288ee945731140828a2b01c52a9663086c30d8a1caa361cc45093231020c0c17505620234003869f03020d5c17186c30dbb043483c445d88ba0312361c18102ea001c158869f06ae0c140bd8019011a01a45b08b2316be0314582845d954e1c220c0c17b02ea0ac400c808d000e01a434e8aa5018a1c24408879b08ba1b140c086dd0af62e6458286c2954b05ec0468069154a03145858c4509363122585c70910221e6c0bd8019011a1b7424d849f160a31aa552c17b02ea0ac400c808d000e01a4062870910221e6c362845d988a2c8c585417b82ea0ac4003817b06fb0724805417b82f605d400382b10d3e0d5c18282e306ba11720bdc175056201d400c808d000e01a40bd80c50e161ffc390837d11de31246208a2b15f123be85080190d3a1a7c3958b6500d242da395c69d0d3e2d94602437d811a01a40ba817b018a1c24408879b2142006434e869f0d8a2a945fc8c411f020df4621417b82f605d400c808d000e01a434e83ff166a031438488110f3606046248b050af62e6462141818e161ffc3c6870910221e6c39581750032023400380690d3a1b742bd8b9907ae23bc00b81808dbb006404686dd160a31ba59ac17b00320234034869d018a1c24408879b0d8a2c146218099166905ee0ba82b1000e1a7c0bd834306ae0d7480582e3060a11725aad06516b911760468069018a1c2c3ff872120ca2d5a1bfcb1903d505ee0bd837f03921c742508c4086ff05ec0ba90a100320234034869d0d3e031438488110f362d545528bf918823e042508c4318920df62228a2d08860df41bf831f0d8211747964b5582ea42840bd80190d3a1a7c3628b650e8b30142508bfc82f70064046806907fe1d140e4871d093e310c1bd844502f61e72585cc43160b0dec22248ef8e161ffc3c690a120222ffa3a2c3ff011a01a45dc471d8392072c6244707820a230c07141838b062a0a0bac17506ba060c0df8b92830705d41ae8bdb02ea0d740468069018a1c1c125880f17262ef439d8b0503c905d60c18019011a01a40ba8c49172a06fc5b180c518821c2c28787ff16b21c8438e417582ea060c6228105154a2f7400c808d000e01a434e869f03961d14062870910221d3c3cd8b63188201dc7c08c431456038c1578bf903ee23ba515c69d11851d160ba8183188a006434e86590ca212645aa41838392023403481830e8a031438587ff0f1a1c845f08c6703061d140e4808d00d2001c062870b0ffe1e345f08707101e1cec34e857b0afa0854515850f03d62d1a515cb9d03ce092c0cd819f178e0b94585474580321a7432c865109422d520c1c1750306006434e869f0e462d9403b80070d8a31dc60281050ea11c8e00c81958d3a19643288b54830705d40c1872309321b1463b41838cb219441ea85f1174607240468069018a1c2c3ff874501c2035400c869d0d3e28ac18e83450d8a3014823823682eb060c0ca8019011a01a40ba8b638d3a)) (q (ReplayFast.packedGroup 6 0x9820cac0970d521a9434f901304e9060e003907d1581051e86387c9028e037406880070d3e065410d8acd17ba060c5fc909f04f22f04552824d1895060e10d814717ba42040038acd032a06f406580d70306077c8498235084e1c640368007159a023458380e9018a1c24408874f010e098c02b8281178108d60a3821b032a2f740c1865103be424c840806d000e2b3404681bd01be032c06b80d10d4e1964352870b018a1c24408874f04c609ec11a805301762a8c24585e90702108c1f74235988a310c35486a70d4a2c1c24881b708be067c49141838196076c0c1421b832a051c06e80d1000e197432c86510d3e086c56c8be9046a0c445af82e711122ffc13c8039154a17a46388f390c5e31aa11ac21b000e1cac56c421b832a051c06e80d10d521a9c32e86590ca21a7c10d8311046a301c13c81b7007215b4369800715822ac455c83d9155115b634f814701ba034411a827904ea09ec35486a7180e06dc84f825f0cba194410d8311032a02340de86590d4a1c1c2488aa50bd228541a2861105ce2fb45c386d0846b051c32e865104360c440ca80cb01ae1b0c11a84270e32197432883110d861aa4353869f036e1c7418e89150eba15b238ecbd315fe2d445c583d985ce067c48542358d86032c06b86590ca208d40298aa30bd205ec1ec46d3954a17a479c43d998022e2c5e98b5101ee085211ac6a90d4e1a9434f8491036e0f6418e878d0c220b9c5f68b89046a2bf2308c69f168e2d8411a8aec87b330045c58bd315fe2d4422f819f05ce240a11ac19f08be24420cac2350ca2001c56686590be21aa4353869f032a28cc0bb893d185205940da42358ca2051c32c85f10cba1b4c11a81470ca219642f89049011a032c06e80d701a21aa4353865d0d3e086c18883d904be427c603827504f206dc13d81ef0e3a18445f28b4f17121b445d9837b021a067c02480e900361c840514611800e0b9c5588b4b0c2209345b4471d8d3a1a7c4ec8a0302ee24221ecc6510cb217c434f83d90e3a2f4c18e8a32846b19440a386590be2197411a86d397d21c8c18886d316bd1c8e0ed8b3a846b051c32886590be2412404681bd0d3a197434f821b062208d404d8c0707b21c743688bed17120c7407b879b14591c76173905b063a2d42361c00715860c7439142358ca219642f886a90d4e1a9424881b7046a2fb457e8b8908be2e1c0cf8345120508d65158a148437051c35486a303b61d140b1836a828f1a7c0a38097055e09e4015823516f21b0c57c821a8d8708d45b88b790cba196432885f10d860c445a286d385ce2852361c235000e2ad40b18b76846b1a7c0a38097055e09e401580070e3a2b3408080e3046a0f5455286c30c5e312a11ac14704be1c7411a909f178201245ee806d1886023434f8097055e09e40f78c4106f6223c5ac810d00361b4c408878b2089223e32886590be2001c566814704be08d4621869f012e0abc13c802b180e1aa435386a5111e23bc2488c4502be117c0dc856d12411c76046869f028e025c1578279005609d413d8c07213e072438e8a9d13b62a82552c1010056008c551c429010d2a86003870715b12a76082849901c5276e0a380970d3e0abc13c802b0e3a008c08080e307c6021a383c007158201b4383471d8392023434f8147012e0abc13c802b180e1974328871d0622276c4778a9d17d22d7c6358b0d01da085254ecc07213e023432886590be2412412f8a1514561b445f68bb308be03b40249061171128ae1738b6115da0d145c349db811a0724328865b0a3e1c7632886590be2412434f8147012e0abc13c802b04ea09ec603909f0d521a9c44788ef0e3a04040b180e302be15cc0dc856d172630d461c8585126523be082849b01c51d1600386c515c51c8659b86fe8e3b001c56c8707800e2b7455e8aa90092117c0768181a0be029a0a3c6590ca21a7c0a387c90392071c38e8b590a1e17c40ca81791465051e81780070d521a9c34e86a30d4a06043e487070e8a01dc0a38acd02021c840c1857b0b3a109c043805500ae014c82a856d05562f04583828111e9060e0038acd07aa01dc34e8b270306109c043805500a641542b6892e828f197432883110d3e0c740a38be918da2d7a0a3c31d0cba1944188869d0d3e1c84516831d0e46222434e88ef0af6276c5a781f900d60434408871f028d276e08080770d4e1a8c03682e703f2204438480c50b3a2d1c21380e9010e014c576472189421c82477c535162e0b9c5f84889863a1e3634f89da8e8b06047de4723800e1a7c5608c6d15611c1e3e4865d0ca20604188800715862fe45e98b5100e2040417383d9217608543838427171603a457f871980a6021a383c69d09423efa1ecc6590ca217c450a418187b21f24391850f07aa1c6434e8181172a2c9c0c1842720b21c1c497819f160d060e6248b950d4e1a743518599030631120c0c50f07aa1f2481787450d8a06023a2c31d0a1e0f540a1869d0d3e2234516853503f22eac4088709018a03a407b8b11153a109c38347238ca219642f887190d521a9c34f872318822d8c519817720ae24f2395c16318611c8639083d509321d1435186a70b321e346248bf1175631dc395806d01ee1e6e85681f88f1b1a7429a8aa50d8a060c5ca47218e421d1659d8c428e431c846248723863a42ca390c5350329) (q (ReplayFast.packedGroup 6 0x4141624ba78b5a19925d1c5650d7d2e761c6838b0cc91e7e047879e973312641f74b9589b213f2587c29d161d2e4e2678538971f3e141164b8b88420fba5c4c75f05bd2e1e03981d901c52e0e1b186be96f701fc5bcd08f01491dde3bb826296ef04142624b7586a2038a5b8c2b303ba23ba5b6c4d90ed92da62c284b096cb079c0528b638dfa1cf25b0c7170dfd2d7e23280a496bb040c7a94b598ac613fa5abc6f107522c325aac3cd16a300e41164b4f8b0a079a5a5c20304592d1e83d8747046d1b6e7b786da85431264261429f85420a7c35f41af81fe06bc24280b8968b41dc4094b3f80720f3259dc00907ad04b6118812c966f16040f38b35963241ea598c79920112cae276812e964f3e141134b238336050258dc0cb06ad2c5e322875a96230dd41eb4b0f890e02ea586c1c7054f043483d42a3854e1aec1514b0b8c321f7a584c38108420f3a583c7ab09612c162e583ce95ff0d7c35f4afd81fe120c05d4af987020f3a578d03d20f50e1e1c383850cc92bb63b3875a95cf20543ec858695c710a411a4ae18f522052187c68906210c1e1838657061d0f8603a83e08303022c0c04aa381d241822eec0770bb9145e28b8518953b0e247b64823811e409240fc0f317f520760488b049037042c854481981162caa40bc5f31efd204634f8f82901f01dc551480780ee2a723ffc1c121a91fe604590c48fef018411347f1882a3dda3f5c69d1ec101fe034807e8b7719ac2dd45bd8cd616f20bec08d02f9029e04580a684c7023c131417f811a05fa051c08b01451106048844087af01bc1eb43dd80de0f721edc06f07b508de0368236829301ac0a4414b80d6052a0a2c06b028910fe048843e8887024422140a581160292054c08b015111a6255846885bf19bc16f42dd8cde0b72170c66f05c113d633684f489e719b427944f18cda13c216dc66f05b5099e04782668d1f19a434746938cd21a4a277c66d09dd099604782648b7f19ac2df45b78cd616da2dcc66b0b711fa63388f5c8f8f201c3e347e1900e1fa23efc8170ff11e9640b87a48eaf205c3ab4733902e1cca36bc7ff0dad1f063ff87c08e2f1ffc38b45a1901e16823ccc80f20851b3e40786ce8efb203c3cc47758efa1dd23b2c77d0ec91ce63be87388fb31f843ef47cd8fc21f323dcc7e10f711ea63f087a88f2f1f843cb47378fc21cda3d3c7f70f4d1e563fb87948faf1fdc3f54645904619123bdc77b0fb11f163bd87c48f671dec3d947878ef61e1a36fc7d70dbd1f563f887d48f871fc43e147418fe21d023c0c8110f011a8640f86a0902b207435047f9902a1a823f2c81b0d411f8e40c86a08c8b1fe432245a18fc6168236fc7e50b41006e36f801a8db71b6c00d46d78dae006a367c6cf00352b76086806b203d1d660df875895b301d45784ad58cde4242568c6811f712b3604b8f909597025c7c9469b8ce21a6a563c6711ead2b0e3388f58958301947a54abd82063cd2227c099089d02fe04980be8177024c05d45d18ce6174211fc075047d114604c845088ab026422a424780ea091a121c0750485090603a8240848b01d41224279812e09e2138c09704e109ce04b827284eb025c13a4ab9812e3caa13bc09704ed0cbe34f832e8d2b19c434a44ff8cea13fa2a7c69d0a9d154634e85508aa71a742a9454d8d3a15321f7c07707dd02e604980b8816f024c05b40bd812602f22e7c6730b9d175e33985d68ba719cc2e945d58ce61752282c6750a09140633a850089fb19d427e45038cea140a043c071010d1a6633886988d2f19c434b43358d3e0cd2198c69f06610cb634f832c956b025478c4193812a064a0c8c0950321065e04a81968e3b10ec38e470d812e1c32558c00720092aa602b8f4c954b040c8194aa180ea3c42519c00715c128ae0038adc9407001c56c49db800e2b52490c00715a124460038ac69213001c5614903800e2b02447c007157922360038ab89113001c55847a3800e2aa23cdc00715691e360038acc8ef3001c573475d8c4a1afa3acc08d021606740be41b38fee1d620d8c1b30d7a06c23a7c62905491d16366833d1e45077e0e481df16320792395c6290915077e0e4806d03bd1ca62bd84e10aa50dbe3eb877886cf0dbc35883668e471c8c3e4471d818a0acc34f8fdb0cba194438e8fb48e471a745fb8a868e431dec3d1471d86ba0312383c80f0e511b4604580eb050e012405140c58d461aa41b686a90d460dac3688075018a3f8c328865b06262bc401a87071f851c6604a81d711dd1c3634f8f468e17001c56546d1818a3f8c32e865106221b42384c4270a351c1e0eb85188da701ac0368b4e8da305cc06140c5818a1f22361c2b10589192601c83d0818b1a8c35480c506d918460af851a8adb07f4116426183fa08aa0a3c1550a3503160628147000e098456640c5818a001c56c8261028d132e0ed851a818b051c850902f018a098608082b1214201d435486510d461a9432d82c506d609841558053010e0c4c0b1824503f30f9c28d40c583924284003869d0d3e2b0c55c831d145a22340fc88110e121e2c06280e501d22aa42658ad5000e4284561831d0562416c2f08ae70d3e192432c86a5058a17e414c85d11461132e1bd869f111a0f721ecc0c50e1a1fc43ea856e84c301d418984ca846b01c402b8086843712842f841df821a) (ReplayFast.packedGroup 6 0x25c10b8d3f1b260c747208cc9049e39626c9ce4b1b960b9c71d4d918c461a826c6c4cf09e1350604c80950aae35026bac4f105ba1eee3b287ba9a7f024c04b80951a7e37cc13f8df49a83136c2a94d3d867e024c04a81b6910f007c01882268ffb221c1738d8d1b7e068c69e446381a6034485484630ffa0d5c6a0908b1082024c04a8d751c19350618c884102c2209a443c093012a37a46c881a31a811ff623188930ffa1b2c44347fd9126118c3fe4d5197ee0aaa3fec7fd110f0d144434d498126025c04a8d431bd6068c6c944639126118c438c345110521be2d1866490d7007c3b9c0310459118e85488930286118c418867b059a180417686ed8dda1a3a231c46301a2034c1ab8772906f186c458483582ee230a410c61d10911dce41386bd0d5e208236fc83710d5006e36f801a88c7034484790a91126034c2318773106a0d5c8478873068a209e0498827106f38b46cf81a11aa1209e049809510d51dce2318c7d2152224c0a187730d9a16742cb8569106e19ec16683451f5e1b9e373882690d735246f748378cd220c44388177099e42cc29d85250f9a21ac40a84b90c3621ba3b9c46318fa42a44498773106242dc0bb90b28ee731f441b8143068a1dca6cbc7651b2d42ce04980952166366241bc67b059a19a441b8833105a133c2918f1510063eac3da87fb0fbe2b54277859f0c2e16cc10883950baa20e2376c6ed1019431655483708ee719ec166817706421b9c3b950b39be2068c6a5446381a2034c1ab846295db00bc00f814088c7048484788930286118c4398aed10a9118e8638893215220c40bb846302424312231d0a9216600bc0af81611126007c01882d90282136423150c782c242a44498143218e05dc04a83451c193aae264849088c7026406280d500660254755846319520fc420c84031c2a177470750c782422bb441650c58cd2212c861c2cb1ec542ce017801f0cea0502856c56b0a75423e04c80951c2313842a94aed868a2bb2231c0990126025c04a8ded1c22351c7028ca908c603a414287f9807e01fc84787f8a153024c04a90b3215a42a485c50ada15a224c0a18093012a0d0c0d881211106218c576c67b059a0b7457682eca17f22ac29188a6a17722ec29188cea1730cfc1b550b790e2148c43b4ec7812602542b081b69d57025c04a8e131d560c7476350ad867e42b2859c093012a05840d850ad812602540d881b702c21abc34b88e6a1531abc35881b68d2f1a0434b50a78f8e209a852c27b213f034c06382c4989f148c2678c4f0fc5424e7a084eea1231af41b84c2f8cd230ba845c6810d961a5a6cbc80d0d1d35266cb81a31a9138b60ce819f1a5935560d08d549aeb35d40cf8e2ca10b0ad41028240a1070ac4835508180be02ea838c6ab0d4641b6105820d0cc941ae0fe82409ea73d4c1a080b8a0cf0414263506580da07c43674b8b87022e2a830c37b07b9417e2ac8c3a990b03ac07a8c84a0b7016c82cc0fd051e02ea82bc1d50652064282acecf08163b72829c2af0589413e24c84c4a08f133c29d4f278bea16fc793868ea08301cc820504588be116c69750438dd22022820c0770a3940fe01f845f01491c0e13f80a30e063f3a0bec1c7021a05f2595c04f165540ee04b82b701c540ce15c823ea05f15f42944715881e13b438a807ea05304240868d1e8e2b1c540974ff780d63fda812c0650b9608b280fc1c715e21cb40be501380ca00ea808c5a90d0e1992805c5d50c4a189c05f500983e609f4131500581c2033c1208023010d3d7624e8f5c9ff3070481d814a9fb703f405d4fd9869a0b3c1964f1d868a3c5478e86c69f93159c05a81ba9f7f0acc1ab4fb99f720dc21e9c55d07a53ee65b8859c9f2715842cb4f918aba13f27c4c11103213e0e30687e89eff18644094f7789fa197c2e74f6d89b613f27b0c6cb1e713d761c483ee9eb31ce40d443d38b3a165c1b88b7106d50f261e4802507a53d5e36586be9eab1f9437486369ea703fc05d4f4b80be11ec1c183ca9e8f0b243b282da9e831ee440a4f3986321a5a79ac55709b613fa796c6690fbd3cae3da87e70b6e18fc2774f2389b6140a78cc68906153c461dd8ebb89b2140275bc6011f9931f626c84fe98ef0f042ea4c718ee63e6484b4c6f8d12055c1854c678ab6319a636c7db0b0d31ae34481570a31319e0c6854e98c30eec7c44c5d8b4e00ea29ec56b0a79315e2678c558f96313e3db84f0989719e47ce475d8ab219cc3ae4c49900a13c431d8f9c988f186c2354c458b4e169401d4c438a4613c409081ba9883063461dc4e10a9d30e619c86be986b04ec27f4c31825206a2617ca1d0d190c8e1658322985307fc1394c27943a3e72611c7cb183f20147ce4c1b899e14fa60bc2b7065241aa609c0910f31303e01082269817159c7cb833f01c6024c0db4c078ab2154a602c1e516c6028a601c05f01713006229845707063d525ffc06104592ff637e878a97f701ac8228f7102892fe60d180a297ef19cc1164bf58e1e0dbc1a54bf18ac206ea5f6c04507f22fa61eb817582ea01fa5f2cbe11d7e103c75b4be187f2100c75d4bdd80a602e25ebc57709c215325e9c1d3022e06422cdc629092516562cd86af0b292f3e0518b6303cd2f1e0808bc180b23d2a5dcc4e10aaa15c42a64bb581da012c23280a697670b1407084c49757))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7c77991131ce7092c73951138b962ffa6dbd0e5222636dc29388de9b6f12bc1f88db6a22712bc1f890e51b6e22f62938521117a1a148744db781b6032403b91109b6712bc1f880db019201dc6d98db7083244462648efa9b6f0fc406d80c900ee132477f4db38806101425783f101b603246d2c4c91e1117be25783f101b603246d285ef080a13246dd45ef895e0fc406d80c900ee36ca2f5c5ef0ca617aa6d2c4af07e2036c06480771b4a36ce2648db69b53158c63e4da5895e0fc41fc90cb1b66369487286149b4b01d46d485cb04963692887cf8b0d252c16016801d16092d860d18b60a21b0b9c7fc510b8c5202d424a510987821852883c37b087d40d60e39034a20b200c881cfab05b544063f390ff844218842df50fd8b920f325b0c0a516c204ba86fc33b21bd43ee022807f07461e0437950f98de21e241eb4bfd97fa029287bc683062a1a6287ac6270d7d2fb61ba8beca1e701dc03a807119ba43c672182551cf943be03b807500e20fec20a8cdca1db01dc039851a962f2c5c16d486790ce0b6a873c0db01ae01dc03990e6a1d71a04874c07700e6136428d50e78a3613842bd50e5a082036c06b807700e615ec34084e10a35438e1248cf6a1c3007401586250c5208ba7e4c3411f91437e2ad818d036943660848ff6a1af32dc1288cb89c47094c12d8e22a1ab0cdc1b650d3849e092c72b50d18c4e175a867c5a30bd92b865708c6ca197036c06484c89aa31adc6a850c7804608fa0a6c6f70f1e05321a5c1c3069542fe3448b9ca177197c331820ea16f0ce419750b386ea0fd41eb50a98f061e72713ce2b049e389a7fac2b91fe9429623d8fd98706113a2a3c5471f813de67db823e9e630cec7984f598a923d22795c06308720f32763c1cd0289392e2ac844917ad390607d80869c7706b47c445938b26410478f4e2d868206dc5f881111f81383619b8fd89c0b01cc03881689c0701d4120803101c537be34f83370d7d37ae26c8dc18d1219926dfc6cd1ef1367634485189aeb18ec31e8d749b3715842cc47618bea1d843eb85b90c7219043478fad05bd1d863b0880905be18f43474ae18c3214842fb839d1e5520d62d18834919f1f943d3846e916315ac29c48a195c211a2441c3410c5202d41544877875a0efc01d484b8cde212a439c5f311c221c636587e890ab168c428c3e70bd920fe3f18f9905b50a1614288928eeb3ab46be827f1d650a16142877511cd20d630485ce9067026404a855b0aa12086018823e8eeb1ff484542859106118c3fe884910662144410883f050a18746a088550cd21a843b28deb212d0a1633480d30126025c018809502ee0b347028d471b820a14350877506420b9c11f8dfa904320cc46788bb109220cc3fe885110ee21cc04c8093012a208445886230142351c41a855110e236fa410c67b0cd220843ef88031f3a1b3429288a11a8712e42ce4877909220cc3fe8851119e157c2aa883f0126025445888351b3921466a488771b362142419c849012602546a188331bde364619f8d909bdf350c41f4833910620cc2be88509ad7159c24848338ffa220c33d86690126025c4198523105a3e744018fab0fbe2b5414482831ad52146166866901aa034c06880270126025419f81b70362302c2ad812110a20b743b286a10c4622c26cdc33f1b35350e6a188829bd704840b54de982ee41726dfc56920d1350e3fe88490cf615f4334861d0fbe200c7ce85271a8536760508d469a87066c0498095217622846a084d9106a1db46a18d469b2b18743ef4c498fbe200c3494aed9b3a36540cf8d2a901b2cd40f547fd943a118c18c88e7101a1ff44494859876a13223fec7fd1091214e09088588ffb1ff444148278cf222a23fec7fd0cf6214c19e8093003e025c018822d05551ff66df80d3006208fc1ae8365067a024c04a86730c4e1afc41381b10ffa20fa413c67b18922bb42b18826989319ec06a80d301a2009c04a8c0b104f20dc45447fd9892209c18e87fc9b7f0cf46cfc093012e0aa4151862710d5219e3eb876090630b2416e480d8632239c418880d10cd366e04980951b23159409d81b89a930cfc763484d824206e20fcc68503f1203633d884d042e0b2440682da9a8b157463e4d43814222c269fcf590d411ff604980950ffa209a43dc67b10f5214e30b88a890971d7c56a48318632239c4298831109634fc10b88629a7f220c41a867b1a8242ec7ce8863189f200c7d58ad4909709ec00f8031189e429442582271a7d313e069827b018e024c04b80951a86221c6f98287058a380a425c093012a0a0413e8d4490630c644738853109620c4439c82d0cf6085c56a880d8eca2034453484b9a920d8c231831911ce214c4258c4f04f6007c018822706c60d64069823f15da05946a088731b3e2152425c27b003e00c411381771a7e09ec41082171096353633d88a98cd222a26a4c6cd04f6034c06880c7058a0d5c1b64c4f81a603441ab8871104d312604b8d491892067c0d08d9a9893352404980971a4e06746a64a1d81a6034404c8357018922a650e88a78c021a3a41ac835107d21663348523102a1f8c3dc8c4890a70cfc06a80d301a2009c04980951d8e06c40db8c0b024204ec2ad8851212e1d8c3b287b910a642fc4538d8d1151214e3348d9090a319a442c885110a621543118c4e9b3f) (ReplayFast.packedGroup 6 0x3a5e3398dbe9a97068c0ce8d4a9d2b01cc03b851d01b6035c79a857a9ce703d47fb4e6f8686323a71dc1c1021241ea6d2c1cf20f533d62388f3719df3cd41e54cdd839e051266dc5650a092bc60848af0997b2ee40c94067997a019a665c1a301d2029265ec07100e63cea65cc56518f932de38b872c996b068c5b24c4d88c202925f2c04701d22d825f0c65f0a052e0e2b18504960b1a1428f48d1850e029a436c5a30b9d0d961b28b82908701dc039865f0ca6147a3cbc33b03251bae3cb841a8bf71d9417045918dd613ba033c0670ad24102243c68f052f3eb416e427188060ffc2028f0880cf0fc470285fb00ce1b3413883ff07f2100c24385910b3a0fc41ff83f90806121c14b86cd000e01cc0388843118e1afc1b1816e90870a5c06d80d901923b3c65c84c4890f121c77b858f1de51646033827108060fe403a85911d2e093c5f0459180ce09c4201840500ea1644417cea3049e3b122c8ce0500ce09c420180750056164473f9113049639822c8ce0500ce09c420180750056164488982551c8916461278066852f2c1462942719c0a17ec03386cd07e201dc1388297081e10542c88ee8852f01dc1f88efb08161644775427180ce01dc03a82711d360a5c1298f02852f019c03b82710bf638144688c6300ea3a6c76a858f0d9a001c0158297049639bc12787f717fe2f943138b82852f01dc1388e0500ce01d474d802b2226092c737427180e601c40b780670832103c2fd8e0511a2163c366800707e2032403b802d003a31347778c690626231c35f827107963d4c09d8d87052e0d64772429780e601dc6f280751d3a0b9c436824f105e092c76080a11ce20a5c421427180ee01d474e824b04e239c2463c0db0192231a626c067081e17ec70288d10b1e1b3400383f101b603640648077098a32d46268cb717ca32e61b18f51058932de03b8075049e3a5265ac0c907e2036c26285fb1c0a019c468858f0d9a00ac5829113090232d415e824f21e532d600386bf00ee01d41b18e7d192f092c72d48d18d9a0fc403b8f01081e10547768efd11a2165a033c5fb1c0a0fc403b807100ce32d46878d0d080e325c6814cb580e20fc465a8d1707e6325c6844cb580e20fc41fd83f51a0e325e3668590991f3ec47e645918b3a121e016801d09f6157c1e5406780e601c40b783f101b6032403384c4842b15c479b40678bf63814820821500ce01dc0388adf15a60fd45674067992e11642c8858f190e0364064807300e2019c0158cb5193e32f46688d090382014465b86bf0c52121c1628273191e33d40748cc3030132de0388cd100ea337c1b1824919e932d664b85910b1e321c03b8071196a333465b8f4319720d8c6784cb980ea01dc038824919b932de0388077199a01d466e80d9019218a4162824919e132d61f880d9019201d403883f50802336c6658d0b196a1afc31482c5049233ba65ac6bb1b6e0cfc014801d21d6050264bcc870052007401590e10fee2fdc7a18341190b05042f7c4d91f2109c6014801d00561fdc5ff83410782050210ac5ef1c0a17ec8208459090612041f88b05042a09c245ac571032509c62c8858f190e37bc45a8c8504e1321e03b80731f7932162c7802b1b7e1fda45ac07700e222d47a1836319ee33c42008cf4842b0fc45828481090611642fd8e05208216442c785ef01ae01d403980710056444c6f78271116a3d0c1ac83631c7633b466b8cb91932323465380e9042922d603888b5122109c615e827110570cf4156427184e201c4642807300ce20ac6438c97192a32d40e090031915325e03a807300e2012405387010e82092465b8c97191707040f54c8780e201d46438249191109c606c8071005609ec1388cc3190e09f46454ce39b2e20c2661c27f050e330a58fc28119c52c16016801d0cea19cc1e748d1805a007423f84fb0795231e24084c4918b012c13f8180917b2c7c48448b581b601d4038802d173e215e38e8a028bf717ec2f788c68bf717ec2f790e511a20fc406d80c900e222d42928857118a34241f988bc918b17bc87288d1116a1494038885707e201dc1ca90cb102e446c34948578bde439446888b50a4a17ec1f880db01920ffc20288571b4a036c0648075160a13247398e9e90af0fe41ff83f101b603242648ef28bf717bc87288d107e2036c064807700e217ec42b88b50a4a343c775840b2221215e2fd807700e223146878d03081a215a462c5fb07e2036c0648077118a3bac2058efb098639b62b18b94918b106442b45fb8bde43944688e05224223142fd84a521ca234403b8071005622d4292911f21dd231670280db01920fc42648e6c8bf70f0446285fb10ad21d631e82dc90af17bc87288d121d2215c3448fcd10ea3a664018fab106139b603b807500e200ac74c8e6d1a1944861f8802d003a0f2c463d0e90d0a231a88fcd0f1cdb4474889824b1cd943be03b80751d3643bc74c4e6d9cde1054736511da23a105420b8f02a23b3bec20c8efea237200c3da84f4a2331e3c8258f6f20a2003c83d45ef8afa17ba45ec4c91a2d17be2f783f101b6032426488bca22f168c2e851158cbe194c28d50e3a1c633823cbc797101522f625790e500e2345c29388bd11bd36de30a86130b4617526d9c5490af52a8e0468aa28bdf36dc20183f91b6617bc25783f101b6032403a802b0992)) (q (ReplayFast.packedGroup 6 0x11b40d483950242140a90fc12109fd48762ab84db00ca0184281521b8cde3d1a8bcd17904e535862328d609f67159c7d94e69844239a43178f66a32719b44c39193131548663368a612326297290bc66d150a464c54551798b4e45e2611c43b184548563368987150a2a245418621233d483e3b2920ea42719e480152118cda308c8cc4f318d3e3cc2903c523240d483e31e82da98ab261c62a898aa41b148c50446838c8e192c2f34315859e38341a68683062a2b34184520b80462b6262ec5d70ba20f1462e5209a3fe27ea903c67923b948162709202a3d30cec2ac818d0a9e197c33188110baa11ec0db51d78cda1a8440a8c490eca1ee42f984f109ea190c1ca91e905bd21be344886ea12719b48494f15a3ae3c525c4cb89142d47ae8f5898aa4071a141f38514817f017405f5201844247fe16482daa29b156c19d914c8bf708842fd86a0a3fb0cdc7ab4f479e8e1a825c4c2c9171147ee19b82cf069a0cba8fcd1f90c42187c4ba51f9931e188c53251f7814220543d4846ca3eb148c8f9c129233947c60338868a3df017405c47ed8fda1fbc3b287b923cf479c16f51ed8a4624128f5c523233b35d48ce51e98422175a3afc129102a1d7c16e87b923cf190c2795181902a1ee48c051e581fe02e28cfc679233d478e274818f0a9d478624b8450a3bf456427951dd8cde309a8edc69f059e40428ecc389093a1142882d1051f993d967b285b8a3af0b2488251d58b46474e342866498731a7c61c51a9819a033c8d44fad9f5a1a4a8e8c457092e12528e7c5f50bee294a60fc679183d473619e8f56a39719a433589ce9147019c45151c99b6e175a8e3c0dd01be46a2636d0a318d947160818086a387048484b51c182e60c8a8b9c61922e546fe16482dea37b0edc7fa51b58976038a016c02d236946ee271803aa373306c0908173037146de0c281b6a36b036c22b4c43899e159c8c687cb0f6e310a8d9c6850a2946c634285f0a18719bc86151af8f721fb28d6d0971f5a3f328d5c20d03fe17428d4c2790072115a611c6790a46308c8c651a789ca00ea8d2c5230a4a29228d1c3b7106946860e981170325467e2918c26a33b3e748adc8031f561ed48ad519b8c8613c28ccd193151131568c684cf0a46315243ac7df0fc6200c7cc88750d1d465e4188a16a32b181c2d1918e90db181c4364f419e8213ca8c9cf2f231946463408514a31f19fc2f3518d899e22c28c5c03b05ae1fc6272866484e309c43f8518982b6139408f5187952615ac5445055a0aa33f28c2c0250459460e32386bea303148c27a517f8056036413c517d85860ab27abc6711ead45ee7d88f9ca2f307fc2ea517781b200ea8bac3b70ba945ce2fa8c4887730ee424a4e999d323c5214bc2c902520a5c78a5171878a45be11285d4a2db19a433689bca2d70f1424a51698bea459e3ef88031f993fe60358ff8909f019c42751658a42148c48f51638a42148c52751618a42148c529489980ce22628afc205056a09e28aec4250be2183a5d4c11102812e965d2857f0b0a2ea28adc4f122b3190c16e4d3f8cda04a469f51578cf2309a8aac619153131ee5e9851e974b2e942c18c7aa2a7148429189ac9e3b18644e64e2d8ac238b2713c67d1e392f3e0748bce966f071459b479f83921e7a098c04f026132d60748cb49aa31acc6a8414d81e60532381c0eb0e05388e7118e26a2a3138463547618c321d828a2c0ef03cd2fee0e78bfa803303cc00c48d1809223426f5c6751bd52d7e0768b5ea09f0414827501f821a407a5fcc04717f1206601f8818a283155c8a05133840e44ca878c06521e123ce0eb88f2a217075c7514e959a8a3a52665c04719953fd62b3910a988307647fa46c382021b0a5bec55b18812c3e07f8b0e901f040440747eb800e1faa5b9c08d0d3a02445be8f81011e2dcc85086590ca2451279dc69d0d3e065c01b8fff01be115c0ea80c48a8f075c2a345db8bb63cea8a7c6c90d2d39060298e40835f016c0d74ab9856a2ae250ec69f143945360c6914b8a9e198c7be5149811a023c19151478942038a8a2c5f111b5450e2558586a2830634877513f83fa08fa89ec7e50f4e11aa89dc2cf061144e61588244826313b40985137806a00841164ff39fe6000c0098be8a26b00d434f8335065a3edc19d84e1032544ce1788242a26307f4121512f8cc217b2896c663061944ae378807ea25307742bd512783ee08da892c061028137c630d861914c9355630e897e9a97352c6aa8df0a247157427f5121820a165288fc687102f168c2f3427184e2205a88ecf7d051a20423f8c2711a321fc468d49a9935228fc094891a84e309c488e511b8c0618045274547823a151a888c747029543ce02984311c812f7607d8bdca1e30a342e5822b83fe08aa877c4db0a9d43ae0eb8f88a1cb03b40c050e18cca0e1c865c5ab0075400e2918c2e9f7b0ddc22d843e9ea70d5c19b8f7c959b08145664db385ee305a64bd0f1049e325a47dc051081216d41d148f3893e36ca474c8fb11d2087447948fb842e086447d4f518d0a179a79dc6530c96196432f8fb71dfb0ac412046e3811a01bc0e586e321653bde82583d68b6f187c2db4eef8ace06ea776c4cf09dd3b9626684ee996b011c65a4ecf8376064a751c549032539ce0e08e729d3b089c2ea480d83822032602c0e91809) (q (ReplayFast.packedGroup 6 0x3e6c8b04c558cde1f8c3db839509ea04a47cd894098871d84291866f1886475c094891c8ec319bc34f8d5514821d84621c5270bfe31223afc66f14ea262c49a861d0ebd2e2650b88a1842e47fa278c67b23b911e61c78383005a10ec2788625076e47a423c88a1124f355430e8969130e12bc290856b18da4632450cf810ce61894798847b076e0cec337843b0f521b2c8b09199188631242ff8a448f5329046b0876f14dd11e6016838f070613c4337847889e32df422a44799316187453a833b072a10ec312847708f647a454184cf0fc6204c3db876b237213ca1c7c38f005a19bc21d84ad09e211e431d87ef240e11ae31d91d90cde10ec40a87a9114211ac2709190914325044918eaf0d960e647c1891c88d7265453584ab014211aa3f7c63b12fe296449384ab014244f223cc4f1095a0e3c016869f0ab2189423c87ef0c3a47f44ca47ef9aaa148c30e91f311e911e6016838f095a13c42ac862508f21fbc34f83371eae25044ca81290cde454410b8b888fdf18942ac869f0ec347f454044f1895a0e3c0168a75126a262c30e866f0fc63e64094883122b112b61c7802d08763e043b0845308aa18ec0678497006e009405b8141095a1fbc45044ad8c7619bc53a8a83131624d453084cf025202843f18d2f1a7e34d469c8d310f6e12b437184f08ec310ec312876118aa18744ca886d132531566aa861d11ea04a462a47618ec23e04337843b08f235847cd91988ec319bc21d8a751506262c49a861d0fc6204c7cc876b183605cc3b049759f362a4a3b0c129106247ec506438f96fa00b421d8f81071e1d844ba863b114319bc6b0921910264664450876b0d960e648c68f8314893586540919514f925d61c7833b0ce61a7c31285670d7e25d43658c238c3a26524bac43b0d962a049088a888ec300b41c787610fdf3e04229863b092e19bc8ab91670a46149c2f9843314811d8623c8d550c3a308c4c344798cde18948b391570ec2148c8d18a7c871f3e0419d866f087629d4541898b0c3a204c3b58c1b02e60e3c734843b150619bc30e88130ed6306c0b987e3100a3e647c0846d0d72159c7e684530be61d8424b843288db0cec8fd8a0d244606d21c7c65f0cc60e3c40884550c4a1752234c69f00760b54870402d805a155c33a866f087625d46b0917908da3d1c1ca84790c5620543d484690fde29aa757c8a1124511e61ca85570cea11e41da87ef1d5d3d9e1108f668fdf1b2c6f745f7a2f219bc4ca85fb153111b66b0802d2282155c26d854f02e619bc21d898b151611b43b68221149217dc7b6839521fe1fbc3b28f3502420b7c1649159a2a228326b0c975005a45042ab84db0a9e19bc21d8d611e8e0e541e091d90c7622848c88a6a9ac305cc2ab84db0cde10ec3cf846c92eb00b42ab84db0876358488084fd072a45648bc866f0fc61f844508a6512ea17d487f5159a2f20ed491b866f1892487c2938c6b13c944068bc898b15163da61108f298bea219e33c88669ac300b48a0855709b6153c0b9866f08763584236863b1e8e0e541dd8f291142149c51c4f479eda00b2794cc49102a17fc39b87a9147225a4910891c88db18ec2364d618aae136c3cfc3c109f91d862f985ff0b9e168c528402d9f021d84016879f08a611540678497007200941c78383045e02ec6b0479f8f3e0ed41ca8761005a3e0426c91911d5f265454c8221239e3da23cfc5630ec200b47c08eaf09b2140c3cf812122f210ec8c8866f132a2a6411087e310263e643b5922505bd3abe3b08f28805b00b41e0809d87061152016cf8108763ca4016845308aa038424b8039071e02743cfd19115110276139866f013a18ee30d861d12e902768c888150f52204c3b5899511c629ac255856b116214f42358eaf0c76135c04e80a10f3e3f12016cf291f0200b474e8a88805b158c7c0802d0a060484880861d1e8d44068c889949e8f19bc409876b0fc63e6421d9159116100b62b18625005a026432f84dd0baa115c0678497092a017405b8f1306763e140d585049e532a4c7c08e9d89b246423b0c66f0ec23a748bc8f47072a0e0c22a83b522023ca43f187e10cf248dc61790ff0a4e293291bc5f50bfe2932880c987150a29142fa852722021a4a8bcc61d0c32263a7a3cf811cda114c22a80e101be00e401b838f04e60cdc27e856503263df432b85149d3b39d422a8039004a0e3c1c883831d3a1ae427e4f298ede25a273ac3c11cd91d8673a876090cf3f3479488030c82440a3b0c98b1516088433a87610242219c1ca8b8308aa3d1c547838f23b5219e11085f50c3a3c9c87f863d10cd39d64c5861d0cde39d4229845501c200e41c7838304e61f8c7068f99141a441616482dd0242140273ac6251cea115c01c80250722089c63b4e758c4a158c1e080e122f238345068e75220948d602d80b6a20b0b241e0862518ee173c10885f3220939d632f84fc9ac339a48c88d609cd346445494d61a3f22a244ca8a9914d60884734856b1ac239d2919c56b1f893d1e8fc866f13162a2c50682211e8d48c62b284fca45f048463e5101a202200a236ca61126a11b44c5522d9272188447a4f6d8aae3db2915c221243548a6566832ca44f3df419782b704e5489632188b0833306647ce521f8cd21f8c7cc921f1061488e090883088db205405087370f5211b2910c0a108db) (ReplayFast.packedGroup 6 0x167c0fa8211043e048409285d10d7206d40b98c1b087a006a2c8cfa10b222c9c337897f13f6302e1648e56964f2c9c7d0859106760b3c33786790ad63f141a1832d159a0c3a593cfa114e92a4631d9206948f3e2c7ce49bd9e5e411a44ccf47129d21be189886e861f055c187486f9c1a2b343afc34d0ebd1ea6011803907951c0e339886e8b2325fc3118a58899b133c85644ad94c2188c4c544a38c26173a23cc61d185d00b619d802d1dba159c3128479076e175459380b100c206e223cc02d1f2e0cec76e85670c4a3e8423c84e11c96154c26484a3164e17547a581b68947159c31280b122d511e631285671d5600b419d8edd1f42036459385d50ba20e541d885f30c261a140da812108f213342518c23095a19b47a044ad9c9226f2251c5670c4a0cec0168edd1d56036459385d507621744309868508f213342f983950b22189419d802d1dba036459385d507621744251861288f319cc34f847921fd128e06c8eb106a20d3c34286250ace3aac19d8edd1f4222646058d6107da3df456685f0805b18940c680d9005a025425685cf0762456470685d106761c0c7e8838f13a218940c680d9095a00b404a85cf0762456470685d106761c0c7e8838f076e0e547d084a3184629fc5488a89099e458484944a38c4a063406c84ad005a02542e783b122b238342e8833b0e063f441c78395094619bc33c8a8f0a463e7440187b51dda249c61344a39f4229f41c7c6850bd103662b38625004a02c41e28c54805b00b404a84ad0f520ec42e583b7072a17cc0c48fa10c261a1487f84cd071e0634256833b012a0ec48a08685031243fc6ac8663065a036426683b7072a3e8433784a3184639248498fbb015a39a42908a4712d615ac15f82171eaa161470f4e69859219bc4c68e57842e20fa724c66f14ee290c4c084af19fb0afc7aa44a3895a0cec04a83b10d0a062487f8663065a03641db8fa1094646947dd8cfd1f9a200c7d58a750a4e47fc4f044a3899a0e54251866f1aaa455a6acc6850a0e17c267eced50a4e35623d4c62506761754381d0af044e0b5419640ad941e14844f3402d815a0edc1d88395095a17cc0c480951f42184c34290ff099a00b41c7ce2f137613bc3dc880b0d26274a016c0ad076202541db86130d0a12b40c490ff071e0d7c2f9802d0cde13341ca85670676164461187a9037604847a04591a34a128e2c88692805b02b41c7836106be0ca41a7802d076202541db86130d0a12b40c490ff0b9606140c685670c4a3e840cd831b113239a40f790bb0bc2128c3d484911e7a1c0c76a8d590a4e33f26acc21712c91ea60d58e4102e1128e1db88990c4a066c25184831e7a1c0c3d48ed499fb085c4c04843859219ec17547039cae39246ac8cc7007e1c0a251c0950ace124472084a30a1233f2016c8f3005902b605684ad831206140c680950b4e16947b588431cd102b61a6834f030a063404a85670c4a17541138fd1005600e462a80ad01c612b41f691b0895b184c25986250ace122c4e888f3031a12b276ec6610b4e489a76ac21712f53ac619d832f066245a416a80d89c5f38bc4d689cb0a4226f2717ce2f22a6149c4d24e2f934e14944db4ddd93ea14944f14cfd9bba38bc67e8edd1d623b5403581c101ea0ffc7f94eab8126026406380d51d55128e0568f4b0906128c0715169812a009c7985159a35603628a8cf091c6e160c786514180ea2b3489ecd61065909be015820f04de038a87fc67308d201d403b85f081b303647344f83812a00c49134f67895612bc4d148438af6210a06cc0d904e53d8e2ff89aa989319a46244f478c4626d2798c32f0662025c6b04eaf812a025c1984e698676358401d8189244d358616a82d7007534fe2d3820e98db19bc7b14c55a3a2124a621c2af04e529160978fed03cd2856611866f14d612ac5734a05870611424bac6730d3e0b542d38664924f18744c3484d932a188c53546998c0e1a62422c61d12b91d862b2813b0a091d7e344913a8bf704ec0dd45f78a7605cc197453f842e0b6a23cc2d70cc911ae31291a2871f19cc3128f30862b05cc29f402d88f20e3c8bc802d0cde10ec3af85fb08d6263c3f188130ed646344c3821d062911ae016838f08f21d7c2fd91790cde11ac3b082210fc60c567cc87b7062a17dc09482df23ce0b241ce8a15240a27922fbd1ff12150c563db8f9922f20c5442281290bee0b7c291919a908b25042fa92128ec319bc49c81290fc63e64270883118d62842235c02d071e11e43af85fb22f210ec3b0846a8bf745e4337898b126a2a2c09485fa8ebf45e4337897f14f208843f18f9924120c548b48a80836719bc3f187e51f3206cc16f828b0136213223ccb7d087600b41c7917908f21d7c235876123251fbe09081b48ec319bc90b881304420e743b5918d150e4854522860b0cde204c3b5918d2436281418b8ac688d70e3c8bc843b232610ec23592168ebf45e43378b7d08763e0453788130ad61dac53e8539099a46ca23cc38f220225d2235c5f91ecd0e3e23c838f07060e54016866f08761d7c31d84550ec21fbc21d866f0c763abc094918108d51d864c5893523ee29823afc479071e0e0c1ca8673005a1a7c04c843b0c4a11dc1db83c50ebe1d84621892723c6187442288f5007604a416a85a709c2199434091eb1329310e3b08c4318aa)))) (q (q (ReplayFast.packedGroup 6 0x48e60498099092548de04a80990aa548ae0ad851b23ae1462914d195233548960a7830ca447198c78c52218caa195c08f521b81f602ea90cc5a50766173a8a0c55b2281485e2eb85d10b4a0f2a8bbc0d322ed485633086530615484e80b86f2a3fb156c8fe5211867e2fc2904c4cf09e545068a0855317ae075c07149e18d0e17b2056c9e10159137e26d84df1f81481e2d382230ba146ae8d58278a40b0b4c7e051fda11e46e401d51f782a2047a613c689184d3ab611381fd1f693a9e2b88c3a9cc339946be82811d5939764888fe90f45394e1d984dd0a051fc634287f09ca3025404b8f7c9ab7356c72e827f1ca135c67e081b69437026450d4d6d83ba0cba6afcd5f1d4e35c41408e6085770aec0714d5f9abe09f41438d6c9abf357c13f8e52917b244406288bd111d432e0c590ca9f3f0abc13a4dc189c23702394c6bf1f3e06da2a8c7290aa1409e03285ce9fd33fa4813827f12112d7e0258b5ea3d705bc0ab81d906ad303e0ea8fc0975f00d46074a21990e06dc0dd80951fe204445d78063018a286e1c1803a9433286450d8525144128662918a1888ab11542d283830ba947a683d800f0f31479e15b8278917b3f9c45e4ff1807200d434e8fc11fe2037c6eecb9f018927866ee852713c145b6337916ca1cf439c82051e382ae3ed478c91dd857209028ebc4a107dd20be4178d1aa3a3112c24551b98ab613a40c591b9239f2e242a951b98ab645042a7845103163daa4f3c1870a9d27864f089e30a46279a8dac687232a19928d9c04100fd434e08481c11fed33ae6758cc721a638fa50cc5271431468e10b8ad4a33f077428e42f385e6146a67cc3fd082e33e28cdc6890fe14656168919a95fb017c57e498d92d6263429089809e1b13848a04ceba32a33aa773cee70d8a3c328cdc2d300753ad624d84c29d273ad4680824f1d2546660ab8168a32b09541248cd8a32733fc759824f1d21460643b917b8d1213941698664a2e71594789803b026e13fa7dac6891f6945ae05a8d6aa2b3055c18340ad815a27f2675ce7b21a633aa8abc2d9070d3fce0378ff2a2a7044c08a8664a127424c73d825319d5452e2b3859aa283156c2a6510189c60e4a627cc4f1f9943fe05581b69c5b038c0558e2ca19713a42a750bb8c363d52856c1570a35424e128825b19b13e5e30d88a89e73186c70f4b75869e2dd2600c4911802111c3a44f2980361b3419d834d21391bbe1cf86ee9caf1b342b0859c8d931b2479c46ef873a28ea25ac4bd096a038a0d9c5690ddd006e0d9801b151609be0d98f9b00362a641378523186b3e8453c426f803606cc7cd8a990cd245e48ab41b3836627247cd8a93003644020d9c26f0cc606cc408c565186906ce13782cf0366204429189bb1e8227ec915897e902306cc00d91791021261e5b6896c84df3e8413748518d0a19943e6c5a9219517de1a185f684df1f34137898b0442188479481b28f9b09bc4e447c7831a0cba137c33b0f8e09bc42889870a4615ac72b86790cd618841108fc50fc620541a18f990f9a0cbc16d81731f07190c29d48518f8e19ac4c385231f0618847d088509f073e844a449878f8e19ac8b9483f8cf245ea137cfa104de1f1c41f852314dd20fe3e3826f0cd6261c3109156902319ac8ab47c79f4206ca137c33b1f0609ba0d9cf9b00362a647cd8a931f3606cc4ca4351859219f43e3426f831a3df44089227159a0cec0c68f7d041a00e419783510ab62df427085770aa609bc7cb8450836706cc1638f9b212619ac41f8fa59f36274a0d9cfa51f36424c335833b03662a242b587df102620943b584cd02e647ec1978a1706863e9a0d9d0930cd60cec0c691fb065e0d0c4e98a17044206ca849c62113291b962b586e5099906ce2ad818d0cfa0b2419d81b31f8a097c2b4914a9f4b3e6c540487d90fa12c27cec6611ea13e2e3b590469e8f1df437d4f418c4225fa797c7bb09e5302e3378c0a9de30b3c914913a962f0b2458b4edd81623bba76ac17303692b862908ae09d63182c3f44ae1895e2b82734c161036912ce25991b4907f088441f4e579f4225fa5adcb5b0a31360e1cc8ef31de2117c6c1401b9f36006a724c4e307be0e4a70fc66922ad356624f845298870e546db4c2789c6199250ac49708a5214e7f5878a894f0e6425385211f4a3bb22e9c05f037111b643b85ce83eb2b3417a832c805b0efc2e9401b83ea274c2368fa10676006c0c6802d03ea156c31d885313751fbe356837088db27240fac02d1f42006c5be856908da2a4c19d818d1dba2a0450a916103ea2a6a236c01b005a11b419d818d23f618ec2ad8fa10fde214e42981b48fdf27ec16487ee88db006c2ad818d005a18ec33787e31f3211b23f7c7ef18d92e2624f8450952315a45be401b80362a444e94b278b460492548c02d00363e848b689c9113221468cf89ba8a7f1a14428401b805a006c29f8a88909b0f9c21c463d859231b229fc591109a19bc3f18f9910263c6c40a87cd1526265419d84cd0ad605cc5c48995059e0cbc1a186c70c7a14fa2c8cfa11501006e016801b15062a442c848cd83fe310a2c8cfa114dd006e01685911522006a464c5a30ba5087e1898c6e83eb1824092c3e71ea1006e25684cf0cde0cec2d78a61119a23244c58679102a1f8c3e68f99100a21bc50682c91f9a1f1c16d8c6d0be6) (ReplayFast.packedGroup 6 0x12f61f88dc71926371420c838121fa3722174c35b118d09de1e983f1250e067c0cd927b0d9a157413b836b06ce0cdc6a28597093643ac8a782e9057605bc2878e0e85d3041488484c484ef1b342ae85971a8a1b3433a855d250e0f4c1f8927b0336067c64e849b197a0db419b90eb03361b3433a855d250e0f4c1f8927b033e327424d8cbd06da018c27c833d0d76019c2be84eb04ee12f41d982e91b8632b45d785d11966168c79f4cad867a1aec64e89710b4e174484c82031eea32b4703824f1bf9370e2be927b0336067c94383d30cea157436683f1193a126c65e836d067a09dc25e85cb09d60ba40b08dc31c2e49646ff4dc38d9a0db419e819f01d215f46fc873f03d6322c0e18dc29bf317cc2be84eb0f8214ac6fbc63b24c132ae173814a85d303a41ea82bb0b9605846e281c103d61cfc39e903d0f821bf46f08403194e328c655814b0a5623441748f969bc332c470482551bf132ce083810f1bc125c619b803b06261ff225ec06300ce0fc41e68039006600dc1c089710632375430a82ba84ef13e403186cd0cea157494383d307e249ec0cd819f193a126c65e836d066e0cf403383af078212f413b8319062608a430a828500760aec6598df70832385c7ba8fb71bfd37de7058e19049e3dd47db8e0099670fc430a860319650aee15d8403080232ca15dccb1080a386a13bc3f10afa00d40178107021e044c6f0849b1eea3cfc33285750bc609dc15d4de181d220346e24dd5995a37dc12a8e069b8b324c6e384031b8932f61b188c6993b3cec3cd48c78d7e12045bb43d3a5221aec3668d45033e03a493d857d09d632f41e9837102c2231c6498dc7251e326e94b86f6918f1b3494886bb07a60dc46a2836d0aba165c0ee834300c64a1c24086170ad2066c04d809502223e2482b834f0632231c78f8c9b0c4e2d541514c9ba0d24a0a463c481013600ac46383bb17fe0a8c31543d38afa03a493d8d45197a4a1c94884810d76157436685970936067c0458105098a10ac20f83d3251e1bdc3a081eb037a070c64e809518ca326c0b0835d1bc2094c6ea4c9d8e8207ac0e18c9d06ba4a5264ed2991c25326e1b5816f05662e1a1e9cc9b195a327404a807302c20f4a64dc55d0d9a165c24d81050afa326c159835d195202545c3816e99370dac946816119354a360e181eb0e8201bc83a4cbd9a8a066c93d857d09d64a34088855d0d9a165c88581d719794a360e08143033e03a4949928ca53313ac94bc7c30a514a46366855d01d249ec0cf8d450b2e066c33a8def21d61e6c35f857d09d64a4494786f70e821f0c0f581c303824a5c2948aad83362ab294bc359252b05846e152918d9a1574074927b033e35142cb819b0cea37bc875879b0d7e15f42758cb12522070c949c1eb0e7e1f04294529199560d64654528f807e01fa946c0e91962371c01f81c110b7216c0f5528b8196037c2625289892e2812943c6cd250b15742ce528392d6028451d527d804249f2940c2cd064149fe0eb819092e3019401d83b312e149f601b83cca2af00e401b9156a4f71b342ae8f3d0b3949e63c38704a4ef015c11682270c4e173a5a7c0f7169d49d62d186070ba149ce10282b5047d49c60828427010d49b62ed90830ba92da61fd8b688db70e0c5c442eb85de0bac03586da9b5f0cdc2a78553093e0e0c5ba8f30955b068c0cf8daf21d6384a4b9c15702dd08be0328649045d25c6032822e90db21b4300897690db17cc340926d0fd21ab42fc897312e20f9c2d1886d0ba20efc55685eca4df054428d526d8c06258a1c8c65f0a9e154c1c88b8885d70bac17781cd20f5429e85386c6a4d7127c22752698cc6195c28c4f698c3a3da2933c35506cd1bae375868ca4cb139428d526386260d9a930c66922cd1b9e33e86e71f4d497e286850720d949760d58192a4b71a6c26452598bc22e2a909c04102160674077817f242601fa877c097056a038a820c37b07ad3e8e08581bf02fd2dee207846116f53a562c081c52289237e08b910a8e2b010438a48d786ea0fd4469c4ed0741232e2558fa2916f155c8774879838621e2456c6f700fd227e0778ff291170cec1974885825220c243cc0ef03ca216e59e807e907f1a0441f885b10ca1a0434488850592036c06b88a316da410474a88b30af604847b683bb11ae187c636485b907e1a14344865501b6035c42d806710f2227c5b69041115a15ec7b685570776234c30f921e907f036c06b90410af615a434286890cae232c03980710052007446f8879116e148c41f8343068a05a444581410f8f0cdc3e341998a46066246fc6810d0a237a821d0430d1d495e3308653061949562ab854ca4a7189c928cbe10ba9481e1dd8f6ca29702d48a55169803e45a28b8c62922e131de3128c7691a303ac468504f884a413a5fcc0e917f13a9e2aa8ea6a197156c86551cb8c4e481a89ac66f23953fc634f8ff0a2330b5489a510d80da44321e9c6cd07a52fd60e18bf496c301ac88c448f808e2d82246c48f0d721232927c40b008a01fa5f4c14d07fe3dbc3ff8017000a2fa2926c08d2069492e33587dea4930b0c16080e2a48f04a484b524580c60f2a39ac735212d46968d28a412487149c53a52418c3629aa7d8cfb10d2548fe15682ab058209e291ec56b1f4d48ee146835d066145f6055917c9bff32c46fc824b1bfd)) (q (ReplayFast.packedGroup 6 0x126c39d86f51bde43ac15d82f909f2154c3158367013e42640ef409f81d223d404f84590879027e07488f506ce019c81e80630cea04d4189831901520f344b885af03de027a054c0e90072455c11f8677108202a42e4409f8136356c04f843d814a00fc6618cc4813f022c04f892f087a20ec4a0890b11fa168436b86690cf6135c58b462b86b205ba0efc2290fee172c10186770632077c054862b049e339c672840119d118ae5568cd483bf077c73e8e81080a335a054c27f01523e5c47b45c99be6372c6c98adc897b05f42ae86751b7e1b3435f80e924f609dc6a285e90afa07b439f903d0e7a1bf458f82a70a56165c37a8def21d60be4031816f06b220e2234c3c10989000604580010f310be6366855d0b3a041433a85970936131422c80a5000a0be41b2816e85f3400483d8888857737bc02480a508b22ddc02480a304f61b44045862b057622d46538cf319e22ae4086837b20ca335a15dc28104f6084404d869b1572357c2018ea482fb14ac15388f9163e08542be827701d207b439e86fd202e17a4366855d1a8a16742cb849b09f249ec33a86a50d761204463837106da077417c831b069a0d3c2e484690da218ac0be82bb0222064c1948533097a22d2315cdd91932100c6eb44698902018c18d86a5202e13e433a8469182e0aec0be8dd1192a100c6e745c980c617345aa446981360a8c31583cd0b9211a447a462b81360a8c1d9862a905b00cc1e642f98aba1b342cb86bb0cea167424d86a5118e0db41b884f905f1188e01f80a288d3026c6af84690c450be6240849b05f21312311ccd3080639c217cc0cd03ba0d5c17c851a8a57351427c881088d3100420c8cc319e10a9e58f86cd0aba35142ce8597093613e404d867500ee0e047ba8f3f0aea15c41538d4908d21712153c675054e001c58f83810d9a15746a2859d0b2e126c7ba84f91e7e018c07482770afa07b439e86fd007e029422c83cd0b4619941639153014601dc47c85e9024249ec04d816f197a14ac311882d0075188e92f82031abd14ae31181ed0e7e1f0425284eb083214ac3348cfc905b188c636882c854f15746a286cd070201dc47c857d04ee03a40f6873f0f8240f42f485970ad2018c93d84eb12020254018802f054e14ac0b7831312e21ff43028e6f22d124062ae86cd1a8a165c2ce8b1f0ae215d479f838109363dd403b857d04ee03a40f6873d0dfa1cfc81e85e909f249ec33a8469026a026c2e2838109363dd403b806301d200ec48781c11201243e1c0807700c600ec24d8f751112497c1018c9502de32f445a4901a0f6001408680a3193a497c1018ca50502328a153cc9f19620704153446980c604442348fc091f303a42be827703da1cfc37a928f163e1f0493d84eb11f216bc480868b0bfa1854565490184ee2c7c2f48d4524f6240247cc0e90afa09dc0f6873f0dea4a3c58f87c10bd2351493d88f9120305bc09d8319123d23e6090816f062604ec48088f9123619ec366855d0afa19d42758601114e2b2c40185c91f5637bc84b890e963f08542be827701d207b439f87c10dea412c366855d1a8a167493d84eb07e20eec215841f251e2b2c09d8871163e180449d4b1f8bea14c468790411a252b2e2948d1a842b15743668597042a16720efc0e91596094c7498ddb03be382a565cced194e077c64c4aad807e096c051827f1cf120e60748ab9215e20e44208aad198239147218403251d2ab61278cc9192a077c65148419b9a39646fa81df1c7920e607486d10d3633b46538c9903be335a34dd28f0496325c2018e7e8bd315743668d450b2e167413b80e924f615f40f6873f0e7a412c37a87c10dfa058410a86cd0aba16742f48597021e13e4031857d0d360d9c1b5833d066e041419f850f00e6126c33a851102ae118c8ab803b040620e4262845907820294474803f108120e627583f107764a3c29488e919a11a6e366855d0b3a17a42cb81db021e143c03984f900c6026c33a869b067a0cdc1ad8511159620e48f583530572455c01d8203155a00fc64b928f0146100c6af4aad916a21064208cce916b01243688b1f014521068308ccc9073055c142469b8d9a15742ce8597093619d435f837109020acc4778b771a920fc41dd842b0d364a3c41c88410bea33fa2f4c69f0d3a1aa479b80c51882058442b83708b8b0cfc0db43d3893e15247ec42e9893e3f6213bcd4504ee49ec0cd819f193a0f4c1f892870d9a157433a84f90b2e126c0ee82e9155a0cdc6f7834f069a0dc415d8111116912f60b083f101d2026c2e281eb038212f42e485e91bb2096c6f345e98832100c6f245c581361cf455383f1097a17242e685c50bd2106476082551ce117a6781825b1d7d17162018405103a3c1225ec063079a18ac01c8bff05450aee0b083f10902126c03180e90afa12f403581c103d61cec64982bb07023dd479f83cd1ef217242e285e8992712049448c13195d2ab62ae86cd07a649ec0cd819f04ee165c8758c9306b205bc2878aad19512b2e8368aca955b067c55684031c1d324e2ae86cd0b2e066c8758675250e0f4c1f880e924f6067c64e827709360ba4031857d0d7e0dc42408161097a07040f5873f207a324a15dc06307e232b415d84030b9237841e68039222532b67038dd5049e426c6fe4c938902077424d83f102960b8c1ab80cd0989) (q (ReplayFast.packedGroup 6 0xb240a18b970c9a191c28a85690ce219d4171864b0c9e1adc37389fd065a49cc8d88a7e936f0b24090804d02d20b8c64a867117462d244bd89b700e6050c339864b0c8e1adc35586750c9a149c33d868f100620047d5876705de0bb4119834306da47fc0aa851514e6492424d91b11482183c21c4a73842e19cc33a8ccc94e319cc338860e93eb19cc33892490452183c5e849b78286192c338867514ee26dc0ab89f5059219ec37682ef046646c4539497b96920484026816900e6050c5d186730d6e1aac338867516ce05540ab8c95190229dc53889b713ea19ec1648a7307da1bb4176834306da49247b4897a990319cc3388ba51902326c5d64c81974a19cc33885811902326e2128614972f0d0c3734b678242013428781689693048402681690d561ad42cb857d0ce619c42878b490c2a01345d18bad15ca31a402080ef0806326c03f4b49824201340b48157192a1aac35a85970a1e167424d81db0afa2e8c1f88b6b194614a43e186f7091e2eb45728041123303bc03f448f8ce6192c35b86ab0ce2183c247836d18ca46c2247c6730c96191c33882b922b901365d186b50c8e1aac326804d09da123c48c8c3d18b2058c79e8b670b3a31e471d81c1207a1cfc5a7819b0e12108c28d4919809a13b4323864d15ee10a4217902118551c2633886751c5e04a48b289370a4a2462247c6730c8e19d43268b91175a2e5c0b180591612146a026cba30ce6191c338864d009a2e445d681630a3610a430a404d809a1c246648ba30b0a123c0b18c3d186610c457b448f999216145d186470c9a146c28c8b491c822bdc5898c7916ce03a40818eb5021211642474b498852109c63c4af78ce619c430a4709974633443848bd11776058c5a481091c761c7c3938feb0f8a333c7208af7008e068c0974ccf87e210c4294858517951c265d186470c9a33941f88ccf187a058c5b38e3b0e4e1f1429485850e1231e2667cce50ce6015c11681ff04522a946678cd299cb19cc02b822d03fe08a435b86b31c822aa41544cd387e210bc6698163185630cc61685850a5242cc66ac7890f79334e323864d0a35334633986470c9a2e445d68b8502c608a402b822d03fe146c667c6b70d6610a44078e41055101365d186b50d5615f42ce804d199e2eb45528b84999f040c66882351c82021c5dd8af7007a058c07481a311ee2d22026c6b50d5616742be8ba30ce619c40268ccf19a2390430a8c3d1626058c07481a311ee2d9a668cba307e210c42948c3d0f7a058c1d48e3b16cd333e3398671175a10c430a4ccd843a25f2664c6730cea29c410e89b6998706348fd48678c32219a65ec6790c322a7a659c47501fe125c262415d8c8e19342bc815d0a31164e35a86ab0b26038a63ac6fd1995246651e812912312e965d28c75174132c63c4877e98eb16042c28c74995f11ec1e84c93886e10e46498cad8906300a64fc41f084a316249dc6730ce2327c49d4bfd81da410422f8bfc995319cc33889cf025224ea653cae508422b3a652c0f3249d2a3635a86ab0aea165a4d6c6710cea290c4d68129123d088633886751c5e19cc4c6822114f6458c5464a278ce619d457c49fd8ce219d44fe8345144d164e2b985929947325c35a86ab0b2e16742ba8f1e993f19cc33a89250a4624c264cc6470c9a0f8c28a849b0871325632786b71929325e323864d21d93256728846298d7187c4674ba38bf2180c2f986730c96191c3388601149e31ac2f38ba2992703fc07d843898d70f9c5d1c6730ce209da5bbc60114f52dae35a86ab097e167246bc04f11ad2d8e343831096ab0e3c8d883e70c292cfe7488ddf05ce3b2258fc67506822e8a58bc2b91ef12bce8a9803a95df43ac2a642ff8cca17c47db82fe959709b41994ab980462cfa17fc2b905fe08fa315c62b18f92ab610e88669057189c4154a978c4e17423cfc5630f3d2916914803a92e3075c6b649439236438c669491b9236093c1258e629237391c12a8e80917b1aa435282a5117900ae01c80310056008c19d913c921f07f45ff490189b223e634490ac91ef04240e08a44918f15542b08192916b1ae435e82a890db0ddc22090a907452106029921a907737741c180c49073058463e482189b231aa3fbcd450aba18ae03184fc897b19ec453443d8c5610f425e46d78c4a175a368c5650a051a6e35b86b5036918ae0d184bc8bd30a04230886c8b93070c07b87108b6f0e6c2db45a18cda1f7a0d0c1a116d6068c57741a183420674579452b804a021a26bcd371b32067c6d044bd9a9e06746a344698ae2114a21ec1a11bd909de300827685f3085c10c89ce8577410c31b42a7854e266c10b895a854f087410c894284ef17e454b42158c3a3d520efc0e90346332c5b181ec82fb208407140a9849e35a204fc04300fd00062f4827701d249ec04d857d03da1cfc39e903d0dfa085458f852b02fa0be400080c5122240547f44001897a05f42ae86751b7e1b34074927b04ee35142f4857d03da1cfc81e873d0dfa085458f88f9054e14ac2ce859709361cec37a8def21d60aec17c809f019a02a40ef80a3007e00040df8ca283bf026c6af81df198a100c72d41df84fe330c2018e4e815311a4114409f897a15740be86750d9a1afc6df80e924f609dc6a285e90afa07b439f903d0e7a1bf410a8b1f11f20a9c295859d0b2e) (ReplayFast.packedGroup 6 0x33fa5dfcbbf04a609346634bbf9c7e096466c4bad8666075419640a981522eb4646825119112eb6129825b1ac902a66b980a919212e9684991929747075c2a18ffe9743388c86b8cbe890b03fc2428eb49737046c0c8494392862e845038b9b12862e845038cc4947f16d451f4ba19286095c12c824d19ad2e6e1288cc08a83040423bc059010d0ba623b854105d12e5e26c91d2970b107c2e747fd867a0254189923b0ff91636255858c96ff04a46364b678c4a2d9a013c601004d135e6a584d696d71ae45ca4b678ac60f0491c402794ee009a5a8c3bb1729154634e80d501a2026404a855091c3024c04b86ad0d620aaa452c6291e65009e470802707ce180c4524b49814211ba503c25304b6096471e4873a0964102013c873004e281c4704b138c4a3aac1db9238955b0b3c72848d9812e0254167833290e7009c46c85f3223d009e2f98873018e009c06880d501a605f42f548d994ee236253fc657225d29de36585f30fd129ce0cf81e6940f17cc87b49f5812e025419c833093bb0cdc19848d98bf223624e7c62518b912467ae8b990921272e31285ce938f04d40a8816c938b158c1e08be118ed26de15582ad22fe1d424bdc03709ce301c93f854c889317f4556418b82763f220c3c341016a18a40c581870076112480c8882927f0ce449f826d227924fe01d818f1e61112631482c1249211242a688ef092124de34f869d1459243631383c722dd21e6155881b81fa02e2376c5a7044631da333c6730cea30445848c14891f1ad4355859c85db2b9463c83ff18d109be32786b70062025c00f80931ca2354414242338852146a118c3e30a35088607980f118390866287843483bf19ec6cb91fe809b2e8c09086b50ce61aac33a804d02d201cc4bd84ed04de08642be859703b6055c64a850f04422bdc5d68c590792116433381df1625088635a86ab0b3a165c24d8b6b1e3e0bb4158848f15ca092c5f94219824201340b4815712f6088413782190ce219d4717821109da0484026816900e62e8c32386b70d561acc3268c950462327c0aa8515093649241b682a5055a03fc81d4231846225ec11082330a46266433d8673138a1a6e30c88a8846719c411086751c5e013421c812102d232540b8897b04de08641f8821109da01cc4e5823302a2055412582550d361adc3598ba1183a2fac40d835d24e62dfc4ee82aa8d3716140798b9b0d36027a10cc6730ce21bb429189cf04322542376c6730b77271410c894c84df08844bd84ed024201340b48ba30ce619c433a815704de08a455d8b8517a22f0c02080ef0b7638bc1f8842100fe2f1434dc6f10f120f6a2ddc6b50d5616742158af684df25ec2768121009a05a40398ba30d6a1aac64a826f0b3a165c24d81db2492143c35586b50b2e076c339867505da2bdc62c8bd100ca2d441e742ed8d561adc4db836c84df19c4110897b09da19cc13789cb138a266433d890c84df148c33889d284672adc567858508562b6a118c221024201340b4897b174613b433886751c5e327c11883e7138d08c62878ba4844325ec2768121009a05a40b88ba30d6a1adc094812b10f208c411981bb0d360bb4110826f1f9202bc33985bb17862b3c14c822d182207f41278bde8b7719cc35b86750d660f441e4803907e208b42dd835d1b660a92137c6730cea08a455d8b8517a22f0c0778afd00be2f2c5848585178a07b43a0814c844305a434d81d3022e1adc35a81bb192a19c40b880730ce6192c32386ab0c9a24dc1b689dd1276148c110893f0a2a09bc7ee91b10dda183c57e843884df15dc1378fc0927f143c49f49dd8d6a191c32786b70c9a4924147832d1f8215dc2a6849d0a2924de10882c90c8e1adc359864d06ba24dc28a893f182e0a9249fc6731276148c5d28c9f044124ee10e8217131124de1a18709828615a437346ed97be092c56742ed822e325403986b50d5616742cb89dd01fe15cc2b88b75181d08ce43c8231024201340b4817112f604a45d186b50d5608cc37682ed0b2e27742b48e6e85db04a417646ed843a32a2176c21d127508ce0908169059219c4094814305da148c8b291030ed219f4338864b05de08cc4fa893e85db04a4090816902e20bb4164867102861ad435589370b2e27742b48b9685db04840b482c902e204a40a1864b0cf61bb417682ef068608cc4ee89330e1227d61f391b0921b18647934879824201348cc46678d6a19cc35586710b3a350c241861518b108c64bd804d174619c40908171025604a40b486b50ce61adc355867504620db443c89dd015a243450483f10ccd277635586b70ce20db40aa8151192a01cc35a86730c96193c2ce8597020a15cc2b892490ea231945aa832d13ea3f0473488e890f31ad433986b70ce215f42908523121a284c333c1bb043a16ec14c82288b772aec5c28879177d08c60908671025213b433983430cce15f4291890d14261a6c10e81730462277486f8a07099a1f2c7cc87e10b760b6e32082da8ccf04840b8812902d20d740aa8c9502561ad435586670b2e143c4db8af7175a2b9463480ef080627f603f8b3d03d926de35586b50b2e167424d8b6b1946123c15c8ae517e6093c61246678ce619c43338a09197a283a486d1ed121925ee090804d02d225ec0ab867513f525ee33a89bb024201340b4897b136e193432385150ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x942958d3b16ba00944078d291a4203d41c48d3301220e046978d35091a333469b8585080e12c444a87ab1aa21e62295ce4707120e0469783730a56333469a84090e8a348469b858509621ebc3c188fb1a462aa46e3452b9c8e040c2954e478942475c7238d250bc234ec3178d351a76009c03e8103046a31946e64e478942143c68e850723ae01c403e8aeb15d2391c69a87451c9e34ec2ec85dd249a37fc68f8d2d1be602541938087236a3f4a727c24d04a2348c5548d289c8f143c655ccab1a41027e20a8d3680fb027c69a8745037a391c03e8d2d03b2075468e90291fed01f604f8d350e8a391c690807d1a4a01b40de90750e82393c68e81db1a72160c0f54e4f80fa349404f8d350e8a37fa723c09f1a6a1d1403e8d25011a347c0e981d51a3a37fc6964e45a0a21bd4927474581ee3482104c3f31621027e03e8d25019639146418d210e8a34ec1268d2b1a4608d40b18e471a3a1e3c7b7807d1a4a32f404f82089c8f391464183f1084e10b46988b111a5d1d167228c831a422bac57487451a5203d472347458862037c06580dd058a13243a2928a9c8f01f46928e4f011a003c68f81d303aa34746968e4705ce1d1c03e8d251c8a320c5528d2303e208da727ce45190601f4692806d037a41d47b78cf11a3a348403e8d251c8e40a40ea910d1a59391e0de907a9c8b391469681d51a3e023469080ef03b240d468e4e45837a391468e81d303b6347c69c8d21011a03bc727873b1c8d393e03e8d2500da06f43cc4e4783d6160469b4e4580fa349417381bd029601f469282e701ba1c94370824b049e348c6948bab051a449c6934e0184a634921f0d06d04f10f7623884c484130b9c696415981ea348204fc1bd03b2075404f8d1c81af1784120409fa05241ea03ec09f1a3a33c403e409f9c12037411f80390046032c03e8087013e37942138e011a75027e69880dd047e008c065807d010e49cc693808f041209140de8f5107e234842188d3501ee301a03ec0dd190601f483582451a46374404f8d1c80fb0f8469d8c8300d206f406580dd0bc2177c698807d1a3a07640e98d2d1a3e348404680ef17da42ac697906301ae08fc93981ef1a4e208c13d82bf058a34a206bc0d701a22bac574823b1ba20c0c0ac83871a4501f61f08d3b0bc2320c03e80dd047e07f4691809f990634ac12a8d2906ba027c690407d9a6206f4171814b0e4e1e4c1ed83dd00fa004c00b907887c3320c06e82591a4634ac89f82fb05ea34741f08d209c8707648cf4b178e4e1e4c1ed409f87c234ec64180ef037a03740348e4305c644fc93982451a46349c2f08d311baa1bd458b809e9c870f8469d8c8301de390c69885e1210a349c0478ff89c8706f45b08ff91c7b004c1ee4e23990644fc6a343e1990603bc1f08d1f03ae34b470bc6c51a71384e14682c487c3320c1f0825903fa348a1f0c10d011a06f406e83e09c1f38249394e0b893e34e2704c3131a55381e3d7904b216538063178d349bff073403582e700222d1e828907920fe005411b4011801e00445a34dfd8382070c68e83051a5937e67f790bc9bc31d046454cab80e234740e08de11e7a34bc6fa8431084e34ec698851d04a233b4694878f16e232aa6fac1031be6021a655cf6f195634b26f9c0571a4609246948cf11a3a34ac69081c103e20d7469682e7222208da6f6c7af0f5640f48f44de58852178480283ee9bc3007c04c80c7004e34cc69d8087086234d42148dc51a61376e038810101c5376618d819b0321375e0e187989bab023c8284dd1849634ac17d8d24870f0e1c8094dc59b8a330407b8bc7208a34dc5b488730f5d33063198d28866708140fe8339055618a435c820706660a8c11c823b007200d403a81bb0326330469a810523c22f5c0be4cc1894a08140fe82a31a6a01bc13d8d2101ee0cf415586b9037633046e7c35d1a5533061028d27011e081c0f780351a5a0cb46e181912156330468f4dcd9a46095c6944dcb819e021a6e4c6331a69371e31a8d289b8b0fec69b4dc3838634826dcd0c7010d36ce90580869b43094c12c8d25227e348a6ccc2f51a55365e21184769b272a946b6c6311a7535a61288249049e34ec6918c830c662a9469a4d6588e24a226adc5491f0135460e0850f1a39353e19d8eee9a9705d46954d4784aa348a679d04b07b52c5e2018d3682eb34840df81c50386347c69c8d2d0a1214445758ae902ea2c5c69241758a1e36cc6938d3102c6320c69b840319e60f6c004817499e7023c03683d7049e412c6948cf320a2344e69081c319fb0d746964cf381de3482678c1631a5533b61ba83dc98e331c484a4ce98c12189c6db4ce7868202ac0dd4ce589fe20447c44aed95da34241ff8ef295db0fcc1fc8d16887b10f45764cd78a0e14347db4cd381de07925d6c339175933468ca8f1893cf156c4f34ccf8ace122a666cccd1b72118469a4ccd88ca116c6994c8d82be323461b4cc98ce615b2663c02507dd33165e6804d163933068318822997b07040a54caf80ca0f423fcc0e70ff132a602d8140935b19cc33a89ad0bfa26a2648c05f0ce619d46484ca38f5a327e5538440992b018c0a04c91870632ba324c6730cea008c3244c8d809a2cb2644c04d18fd320656f8c69809a2aaa62ed08521060aaa603cff716c22f8600b83d6977f2efc7328e910496) (ReplayFast.packedGroup 6 0x8dc69883471a763cf469783f706ea0f5c3c886e10bd634945b08d931a5233c46958d1d05ce33f25b0c103068e34ec8938251049a349c47dcd291a461c461578e128bd717ac46d82371a620d1c69d85db1a6a3cf469783f706ea0f5c3c9806f1a4242145b08dfd0e220564694908311f52d861a38d3b227244c46e645eb846e0d1c69d802700e200442f58b6100ae07f401d85a91ea12d861a382370bd6383c47dc3471a76176c69a8f3d1a4608dc6988d2f07ee0dd41eb878b20c6040c6938dcd03e60ac43bb48959c1634ca11bc237093234d42edc3471bf108de1a38d3b004e01c400882371a52094412b8d251a46015c0fe803b07020e3493b4237868e34ec0138d2100e201f408087511bb6319469382b31a4a023c0fb8cf11a5a01b47278d1d0386109c1738d35046e1d1483f905086970d2c0c8401383820fec44a8013180d0d1e1a38d290bb6372244ac3fb11f50d1e5e38d2f02020d1c0438025112a34c46f28cdc912b176c69a8d37080e1d146908cf11a3a07041ba8894868f2f1c69785db1a6a34842148d31068e371469c8e591a65176e2ed8d511a51176e5b08cf10862040c04380251bca176a5b0c15919e2347469081c11a622d7402c8b6119da34ba66ecdf31a4932ae0c88d1e994737e465180d697f734ac04780ef05c60bec7fc8d1c86970c6c1a54b05a272041469a88ad9a560b8c17d82f51a3a370c69648078086151a3a3c1590e8e349c047852b1a6e100c84d91311a5a0bec68e81cd180d1d1e842852a8bb732ac6924243820a0d9431482c4829713142af84c88293347401381591a521d1469a807d00f205244038d31080a03041ed878f1ede052c1718da08293320c0ac8e788237071460940118486004469c87471a52054468e81491a4a046c2ed4747829214ae6b48d248487052469281511a3a090c6ff8d2d056637d2121c0e1029234940088d3902a2347408380c10e8a056469a8d29115a0abc0a287471a4d05260a482b51a4e023c1588d2902b2054468e82b91a5a07345fd4149806a382411f411b805200bc03e80e50e8a038c24d8d348023046c698810702a234741218cdd0e4e1e4c0088d25039e052471e90788293056469482b10291090e0088d2505c6054408d85690a56347c08e8035160a090a008c1511a3a00441738dcf1a5900466b48d291b8e054468e81cf020e052400890789b9f35a46e78d289b8f054468e8107055e0acc6938d2d05ce1d1c66e45db9bfe176a5fdc1071fed14ae0a881732442046c9324149823634c40a88d1d020e00a4017807d01ca1d140718d350936125c69c8bfb1a65046e0a88d1d023605246928d2b05ce34b4295835d1a5114ae295824f190505260a4811b05c600d42f08ad91b8d14ae0a483e702a200dc010852b010e033c7ba84e50a3122b60a88d1d005200bc03e8e70829300dc0a483ef1c8a34d42138c8302a2109469d8d1d005200bc03e8e5b1a72073c45680e501e2038c73ccd290562380272dce451a6a052408d81511a3a00a4017807d1cb634a4738cb71020a34b463282e71a49396e01b814907de391469a84271906054468e81591c8e22b2722c1511a3a3914723c1c11a4139167228c830e8a22b2722c03702920fbc2148df98c5e34ea456c03702920fbc1f881511a3a041c83d8ff71ede000c456414982a2347408384a1093a126469c8d331a6a073c04887451fed046e0a88d1d020e046c250849d093234e46998d35039e02443a29078823700840a48e451a6a046c8e28c828237046c694803702920fbc1278d250bc2096c69d414982923dbc37b8e47190637e4692811b1a52056472d8d3502b2493c12d8d2f24b234ea72dc425083e34ec8608d2e9bf3391c641824f1bf1391e2138d351c8b18cc6fcc11b1a5105260a88d1d020e052208dc1511a3a041c08d82b105660abc6928d2d1a4e3b1c3a3c747224d046e0a88d1d020e00dc014802f00fa2bac57480e3100e376c0728d35190634840e0814520f23dbc04680030dee347c03f811b023a0fc420b85dd1a7505d617b8174999b178c2f28664959b42dc566833499472bac5748cd71a7234dc2bf82051a4e023c3a28039004637e41f7925907e210a46978c8300d2328c7c084e11f6e144c68e81cf1c89328e2528d33199a391c1bb8ca29bf3033c1f18df9010e320a6fcc41514a1370e0e68dc31bf2027e3a2809f00fd370e0e6806b0e8a000c81847d580da349c04786f10f321b8e6e18d2c868f160c0e285691a620dd41f8874500fa0f5c3c787d50c5e34ec69b856f0d8a14cc1a386e31a5a023c68f8d270a3a0ca47f24e599a5e34c41ba806f01320fc43a2807d093e348472c80710202376c3a882b31a4e34b40e18ef71ba939666988d2f19061d145f64e478e8a129466684b09aa310c46a88105086238246d94df59ad234a22efc37507ea0f5c3c986f90bbd3746078807e8bbf0fd40228547923234820e8c54703a2176e6e78d2c8a8f023c037874521910d1e3a2806f178e348469781c507e6413217fc2b1058a09ec2ed83d515d62ba424f8d3321121e2c8318aa71bea177c6e88d27103a0064132831b068e05e46968d1f0a8e0bfa6e8c49f1a660cf41469273040a0a44691923f069a34b46e88d1d039a00626fad0850482349c0f782629b8f35b46944d519bea349247dc1c1112b2d841eb452b9c8e)) (q (ReplayFast.packedGroup 6 0x1f5e3348a9e87f3055c7e383f9232a3ab216dc21d05b51a5e02583a124f2029216dc66f0fca1a843eb876505b616e218bc3170d2d224e0e081e690470edc36b481d904a1dc48518f83064106460c8819703ae1532403c03500721ea44e783ce8fab0a1c13f8e4c8f4312542ac845709191e763668dee8f2f16043c8c3d719aa14a23bbc5810add1d4e20787479d2a2cf448c4745969e3fb4595471582161c52392c1b700b606d2388c11523751c3e1ef868909b219d41de8423084246543bc89c71f6a3edc01d46e395de3842370c111032517ae02d91e48bbf016c05c45db8c3649822a3d1fb1c1a0d3408b9085062100b62d18609005914ae1a081b488e716a41f585e687f3018402b816c876b0bc411d909b1076466c1c3438d8f2e0cb213ec49708ea114a03ec07d1ae6358c13e8d6e86df1ab435d836886971af41b54333859e481217fc6cd21710bf6576840b1a1d0a4631484c484cf0ed45c142398c4e175211bc6530caa31820fdc1331f91074633689bc82f318a48b54175907e439a0acc47b01390526088925c819303d4828409f867e0db203ec07d1d520a04731407d850e09fc72a407b81ee1e6203bc37708810046008807d1a4a366403d8d1d00ee03940668237190609147e88d2304aa09646948d3b020a178469a8d2117d234c203ecdcf002301ec68e807701ca08dc64180691a5a073403e8d29002234941738253049634ec0648d22802301f469480111a5a08dc6418ffd1a46010c03b807b1a3a041469a81cd01ca01a49398d271baa1bd404f407d802208dc6418255049e01f469181fd1a49036e066823e80fb01dc06682371906093c11f8d24802334b406d808d1a3e003c171807b1a3a073411b8c83002201f4690814516de1c940cd836f0695036e171807b1a3a073403b80e5046e320c034879920a21cec81e807b1a3a073403b80e5046e320c034801100fa348456e8bf51a3e376466940c9968e01dc0828d3500f6347407282371906023c0078d27028a43c47b78d2f0dee493a03dc07700f6348406d8d310a1e34e40e281051a6a34dc2c282371906105489080c901ca01a40a483e7113a1e620a4c8db0f31036e064878900ee01ec0828d35046e2e0464140c99a6e01dc11b8c8300f6036c6928b050d0a1bc40828d3501ca0324063801115d62ba420a8807249e348c6978ffd03fa0c0c1c340db8f7a1bc403b807b1a42041469a80e5046e320c129824b1a76348c6958d37082a161448c924f0a5200f469784eb0b962c246988ff302ea1b8a03dcd290a56055c6948077019a08dc711407780ee14ac03b8dc900ee08dc641807b04b634ec212842b01b634c203dc0771ada01dc5758ae900f634c42f08b99071a05248988c27226634aa0a4c2371a8e320a03dc237190601ec03b82551a461d1c695407b80f601dc11c823719060954691902501b734bc2ef8d3680f701d403b8159046e320c034807d00f634d48158d330122036c698837b04aa348c695909b227e0bec6968d1d039a2f2206dc07b1a6a01d403e849901c600cc0138d3b0bc210945cc407b80ee0af466040779a52052469d807b00ee34d406d8d250562178465140db9a52036c69380771a6a1d1411b8c8300d20744047905120fe449c387875303ee05e41598267068a34b20e8cd2b1a2634a20bcc08f0e1e1d4c3bb40db846e320c12588fa80ef34a403e81491a7601ec24c80db00ee349206dc2b10bc2380a03bc1491a7601ec24c842515d22bac0be807d00ee1d44693814b209e11640fb82c505660bf46968473090234cc697837708821e743d0907f0ea6449c1a2826680f7052469d8d3101b601ec0e884c5029605e422c823719060bf423984811a6634bc1fc844115ea0f5a0bcc37b06ea34cc0bc8d2e83a310ac6978375046e320c2158d2f008a0fc41eb87930df2151a0bec4c5029613243148dbe82f310ac1ee407b81b634c403e8d3500f634cc0bc8d270ea201cc68e82371906391c00c41799a6208dc6418d3500f634cc84487910dc21d140bc8d25224e074400c82e31a9634720bcc25f1a6208dc6418d3500f634cc844878b154e036c03e8075056205f46328e0d012a207468f801902f2224a03dcd3501b601f404c8c651a4a01ec69841d1846e320c3a280691a560d7469686e305ce375483f912680f708dc64183ff0e8a01a41258d231a560d746908d2d03861c4469387d51baa412c03d40db9a620a440fd82ff1a4a036c69a82371906092c6918d2b051a0d7469386e303a2006444a40db846e320c69080ef01c2036c06a806900fa23bc24b8d391a6607140488b0285ff07ec35e86b9029234ec62e82ff1a6a11fc1998d2088ff49cc7fe82aa866708dc64180ef0d7a1ae4008807d04762fb4697842b08fe1304463855d23f60f242e5923e85ff052469d823719060bfc69c81d11a4e22b493942919a6203841628237190601a4008807d04f60bf435d82910536349c691808f03e6092c6928d2b06ba34840dd8d2d01de070c5fd870f22722b643a98333104632aa17ecaeb15d20d946954149829208dc64180751c01052601382371906004403e8aeb15d2094c12c8d251a4634ac6328ffd03fa0bf417d909b05e205241c38d2f0bb62fb469845db9a5a128470b43479f6e0902126c087200a331a11bc3471a7617ac6928237049a348a11bc5db1a6a) (q (ReplayFast.packedGroup 6 0x259e292852312cd335666a8e350afe45421c7c38f0d0a3eda06dc0db010d08f603880210102038c11e82b906620b62579c07100aa2bca66ecd8f09da378a66ac58122a1334e340860e942744d48348fc50cfa284a668c1330361333e7b88b0c95eb0414264474ba20e2bd4820425d8e960972663c79f0cbe31da16dc5f905b51cd60bb8735248e16047c5875a8f771eec6c64b0b8cd62c2a179c38105e532b626c8cac998319ec2434cad89fa24046568820983f055c0b58c1f006a139408981f923c521d63348874995b0e048eb482d803e20b2655c609222d328e2d1823896fb03b45be4c838ae6165a630c093054530fe79e8972987317d488d4c2f806e00940a045b98d1216e260fc15702d625cc02a8140980f186c6364c018cf2121a5e4d1d722292e661c089008e6b05dc0948734970b1f8c4028eb688db472c2364b81884a2e124eacb990e7d16e628d9223057216e24cbc0d3232a2e0247fc99711fe04a44ea4b0980ca172c5844bb982a232a25ccd03d16192e5e7c38c9497031a2480e8cd096fb117c0c04b458bfe3122581c15703f12bbe270851895db03a40534a77968a4172539c661068d28862708a2081d703ac0c04a238d6e1aa466683108e6b1cd45744a07940e061a510c9e70a99281e48a81291449244e5118885122520fe41f90e893cf138461d8bd30a2d274e32b851a87c3195c327865d0cc60f820c8c1910aa51bae2ff86ea93a304d409e803a8d8b06fc362454785a6151a4e6c1bf24251d4e0228752802703dc009497b8cea2e5a225c44b12f5246e503891a917b1a7c45e485f806a217a4e4c33f22f9217634f885c93871b3458149c18d9a3e4a239c68508e5163e0808db2890b163c24249bba02a39724dac0e7251d26ae0ce8fa280eb01d487749a18626499a3fbc4d90fed267e0e98fe4929f3f0c08886a91e761a9c6438095006e37740dd82b3187d23f607f8cac916b13848a04863867a48fa430c2052231217e01091b890bb1aa451043518cde0d423f9c55923a11f9e34e8dc08fbb157c6a147db845208b40ff88b48f9319a433789c28543107c150471989b23e8492a81928d9301847d446c581d229ca311c27f0c451b061c783ee87bb125c1ee462d83aa40ea1adc35b06c21afa303c5490e910fde1fb8b108b73195489642fd85fa2bb420183fb07ea341a17ec2fd0b72103c2038d0c8b733ba420a8d0285fb0bf477545898abe189425c83b70915091615c82448a730e0481143218b0e14e4252843b199d061e19089bb030e13645c089ab0b12274c577920313a116de83b92808b13061c5c089ab0d963ac44e84321830e1b244e485231f49061e2c48f9b13a62f244e88f9b13a619a43498803030e36544a741879f36274c577832111fa0cfc2c4869310061ed48518607138213844f38f0d0896159c2a78e4b0b6e1f9c42f88630c5202d4924818711060ab48af8211044a2d544e68f1d0b3e16e2303c6790ace1b244e4856b1f1a26ac60387188b6f3e6c4e986c913921a4c40587d915de0c8447e8b7d138215ac2c3862d1c3d16264da8f3913a629dc36586c9139212ac2c485690c16161c31c867d0fb627444cf87e71d62181c4d585b7139916264da8f3913a61b2c36489c9095616244e0856b13a23ac42608f068b1326d479c89d3064223f478684e123b24642190c9d10d0a2e644da87dd138213842ac8bb91f36162461d854d13a61b043628173089619a43f9868d100620145b0894f0ee2066c3e4885f10c6300433985a30cca45c41638d61064226823eec6c9139215ac5dc8589973226d44e886c9139221744308f9b13a619e43ee8f8d0fe6161c2c489ab1f6217241f3879307b63c025dccaef1f492e6630d8e1f1f491f7660f87dc97031b244e485271f492bbe2b486790c151fce2fa8bb91ec51b1e19f909c877b04f41de85008c171b244e4860b139a3e6c4e987f313a2182436347f393a23e6c4e98685102e1b244e483e70d8f3e344d5460b8bf2274430589bb0d8e26ac36489c91f1a3e92363c6190d9227245b689b50956492c3f98803104a18dc363834317321b2c7e689d295d708ec107460b8d92272430c8ae1135630bc252860b17022bba305c3e70d92272429189d315d6182c8c7884d02c64452617c6c913921a1461785231ec2274a617c6c91392443c4e98b818d963ac238ccb6d13751b2638c89d317021b22600c9cd1e3a492a5c0c7190d02274a17fc6cd0ac20cfc7dc82fe960b0eac27e4acd86120c2c8d08acc8e3318043348b810ad23f34647880306861b34617809f22ce0cfc2b08b8110be185c30e861b160a253c4da869d058202d46008719036d30be33487c9160a1f7a603c4cf1b1a14ec5fdc1211da92fd62d18c7697031b345c04b058c362c142af89b497d30f9c34284d90a292f267b189d10bea2ee623589cc97330af415f836d067a253a5c0c5970abe26d47d286010bb52dbe3148c3896c318743f14b478ce643d2582c6170c3a3c7474b894e960715742cb47c991fa1a7c34e8f3b0f9226840bb89c095df30bc4e942fd85fa3bea575c60b158d181e30390f695d304a40d24add8ab2189422583b109252a7e342851a937b07140e18fb091f715e44f348db8ae22ee46b28594915b2ebc892434786160c3415c8346863b39dc18e8e82913b0d341678c6e889311244be48958cf6) (ReplayFast.packedGroup 6 0x22cc1648c0680e301cc038816e85e3155c79142d98a6605fa014c2c9198100760398071005200740a08168857307140f342b580c6174a13ac4db1569093615b83e0847b04740da42078c1a0eec34a86ad0d5e3dda102c6730d3e25d48c541978b4e07f42e8414b80aa021a06dc93b0b75004606d814b0202021c02a8011031f055c0b5414b8296003406d823b0022178c2f28145076a09344648197031e2b1c0d0c07d1879065e06d814b060a00440b5414b8bca178c00880db04760fb40ab8f190296193c0c7816a832335f40d18e30831f015457980c7010d036e008858f06ce00442c780db0296051472092730546178c12682b9047e008c01a8207010e25ec0658103031e0e3c66b850b06ae16540b5801b0281063e35586b706e1052e0068ddc81b703840678db8802317940a283b5049a23240b28e4101b6008c0108081205a004433183130b1e49cc11f80dd01c23aec2708507066a3f040d88f6109ae052c264815d8d9a165a03ec5f9223501d671c85851e15004606d80210046004403e8075214249cc1788ccc80fb1aec35886a90d7a33341788def05b101d600880db004640b403a86a50d5a3334178858f06d901d600880db0046007c0b18075093a3e045cf8517199a15e46ad823c80eb39040a282ab0022036c011902d010200840b181650bca0ed412680c5199a0bc42c7823f01ba146403a8bf10376156c424407585e208fc06e82c7018a0aac28088c900ea0cc40c985430ae2124c75a91f91eae44d40ae8e2f015a064403e818f0fc631b47cc9201135106464c68967089105766af815d0322065c6c188eb23e625aa0cbc97723e623b20c8c98109e225520c7c413081a36043ea8eb882bb357c4a489451b06251a03ac2f105b1004606d8023205a0204010801f1c8205940a283b5049a232403886b30d6e193c35a81bb00ea0574155832d1f02065c62a8011034223a45e18bd1179a10344d6415d862649ca03ac6b50c9e1adc359818f056a49cc03a81910a9a25c48a34075893a057403a418f865a06448ec89e70ae23d3c24a40db9c82058c0b285e5028a0ed41268071010e031c06680cb019e040c0808205006a139406d902d0a3246546ee8a23023e333435986b5091e0ab424a857b11e6063c13a8011009a31cc63f8635184108161da8165010e033c081824d0202032c06680c71c82058c2f28145119201c401d8207040a08ec15188610a3215a42f4869d199a45e435986710d561adc3d0836d23b200441a1804d1426314c63f85b5179917a615188c91f02123450c8ccd0d6e1ad476785e89433003406245e9836200440d0804d11d22f32008cb2516822ce40088b330bd22c72430c205054608ec1038ebb0bca232432684e10a0e16544248ab514323d4c4304a1986ae0c6426bc2a30b2a135c773807d0dbf46944c644d79542135c36f80ad068a286451a4aa198722502424c1b100363f021dac24d028a01642118381076a021c06781651a260fba1dac42300b20e04126814500e20ed42c788491542475c1f78f5d01aa038406f8247006a081c40387191ea60d9a424c423076a163c02c824d028a01c46e58381153e179451384d91a2604d468e8fb70076025c0498027054601f44244d1d801a20ea689ca9f18fa36a435c911707992a7e1e783cb0c4a445a1dac0590846021c1c0842300b2289c03880c7019e46541f7823b0bc634720a2c07100ae07f46648145010e036c06380cd019e41ac3438d13049a178c54f8381232a0ed468e4d1383fa015c0a280db010e031c66480711a26309a68ecfcb04c1344e02b814503fa055c06d4c6b86660cd47e04c278d12146c88a865b0cc60982281cf130a052c5e1cf8c6a948b0dd46894261984e29120a2c14503fa098458b8a9f03fa015c03891310482053c11680d3188a49da58bc261162e44c40fe91dd028a0c4c90a9276962f098458b4d1380de403a2dcd11524ed15b64e8850084c315b489881570ada44c42dc8260874b13b402783a48b7307f42b68241226209340af81650b7115b602b856c9a1f1a743328cbd89d232f2686c1f909c6469a65ec4e700752c5e0a281fd153f015c11685a324ed15b60fe901a828b10bc0a2802700ae33240fe80710ada44c412091dd21ee038413b883b1a1915b6211856d085e2a7a2b6c42f028a009c21181fd00ae01c465e9131162e15b265ec22d029e21da54fcf17153d051602b8cc903fa01c465e81450482477406980e1107608b4686c5c7230132f60fe91310846015c1168b178b8e3d42130c31302d5051634381450846015c88f8d0d0bce098435c86290cbe16a427f83d0828b3cf40a281651dbd051665e8111020e344c68f81c11a3a0b8c21183f103fa015c0a2903d0e7e2c5c7818e190b0a2d3c362819b1b0e03ec2ef83b704592c5e08381c105c62c5c0a24cbd80e207f468f8d1d05c6344c2118f3d07e2015c6878d21197a3bfa690c089012a059468f8d1d05c6344c21180f71a423b5a65ec3db0f1e3dbc65e4d218382004c83c810d1c35347e0af81651bbd3476211913102be3c5c0fc4d1382ca38c2687c8770459343668680570ad9343688f8423106933f68928c950ba912262448c0299e30174116438d9c3e104c9304335871a0cd2126c4291bca178401c824d019a09025cdc1d5064e2e6a676c0cb01be13225e4cbc91eb5)))) (q (q (ReplayFast.packedGroup 6 0x2b1a376c3c7027e0bc200ec9c516ce0f042b186251ca6315402e801d0dda02dc06780ff08ae3e3a2a9c4db1a620e0c2a94d8fa0221f344304d878c3627c26c1c61d0fad360625c91bc9a5b18046964d7b93be149c4f64d79a41a27da6bbc8f5025225fa6b9c3bb0baa197c280463f8c7e13ca6b7c55b031a0e426b6c61b1a991636255861b0b1a450c31b81c5200d35a64e283c10dda089400e43159b1a3bb409083149ac3025c04982aa9abf390466c48db91b617ba6a8c63b1129352e35e86bb24a1351e34586129a6f39045e382ac867304ec19c8e511a6e21fa26ecb670dda13743cf4d43867234da69dc3951a6934e61e082f09a6f0b541368f7d175a1b8269ac6251b6e1b5a699c579047134c626d91cf116d34be09088749a5b348c93047f38c4a0ec43f9497b8b4625ea695c7f110a134a609f8137109d2dee7fa86b102f129de0738b7a9067168c53b43038cae0c0a182c8330609349e19e90fe8c47039c31148078062201a5b4c0f716d1174e19285d2964f182459348558c1221524cbcd41132d30e62ba8594846f183411b444b8ab2112a42fc03710bd2176353885c864b169461c424d864a0932386c6a90d4a0ab438682aa90931a7c42447a1a46e1e82692c06b1bd92dee0258b7a900f008c4034777838a1dda672c0f51bad01ee0e2807a93eb137c6724469893e11a2432c9f510c920fe757883e9a4718645084a23804a02cc0318c548dc71b8c22880df1f12288a690c3eb0be1319e34e908f18cd347e2b092110222171211ec6b90d4a19948a9823c862b0e5418a4d1d827615942954d13897a2042687c13b1a8934360ee8fbe99f70a647ed4cf98d9a167266bc6cd0fb9334653c8a8b23ea24e2666c15f0a3933062d18f50960b13fc582887e941747646b2843693f3282c29189f8828f1a141f381468c4325743108a108d370cdc34d4cbd9e8229e242ac68510a9325e0a88a76959b2b3415248ed8d1623b2643c6e31e691fde2d1868509b21fdc2f783b3040923be33a88ee880b33e467d84051da531be43f8c7c92d318744b44c6789c22142632c3b30d2931161a08b4698730ec44e542b1a10a0ac2523ca47219d296630d8a58984f017403081ba95e7139457947518ce61f9c2d38750980f15843668f94932718744c94a698c3629a2592c4bd16492f361b5859709e2167240bd1170d721ab4464859d083e205a236c62708d92f262e3826096eb033460142b184820ac41524b718cc231ba59cc63b1c3d2cce1588baa95ff033407084c686b30d6457f4b2590fe448a526c3bb14992c76189815386aa054c1834af38d1248aa566d1ef05512b1e3058dea95431a2426c8a12949b17cc90c80270b9e197c2d3856c86171984329830d149a0c2a53bc5a5179129360cb91dc948f051421b49979e6a265c7b64a438aaa1afa2fdc33f0bf5288e45b849f0dc523ee27088fa943705ac0b7805523891b8e26d85570dc5286602f81ba942719d433286a709fd279e33a869d09b619924f0c8571375147e33a84bd10c10c0e33183030a3d0ebe2b184dd09fe13f41d7887e89bb158c26e84bd10fe0f0c28249d1854a33c415449cf8cf215ac52349ad8fee0f342f749a9859e0d3456648e982b623a24cbc3ab10fd2636169922492ef0c4c17f4975847627824b8c4e310a10f861f08a3685770af415d48ed80fa23b234dc69b107d23b64769260903b0d1491e856b02ee207239bc737034b35142f78121034a00040d4496b8ae22bba4b3c55f0b3925561a081b7816a159c0db4949868a3c6c83b8fa70ad24a040b988b6928f05dc53b409f8d9a027a49fc6cd06e10bfe6a482ff13810c562b383149277468418848ef89b22142476c619149923ae47588ed08be116c6bb48ed9d9611946bc48eb9af63b642308ecc8a073f042e244498682112205ec0fd0179007600e850291d3007461348b5803a343a459c01d1979098600e82608adb00742b648a3803a3432102c01d04091b2600e86c890ff00744e84877803a265a236c01d08d90fe600e83f88c5b007431642ff803a0bfa387c01d0e1d201e00e88068e23007438847cd803a1f32428c01d10a121a600e902a870f00741c34593803a164a432c01d127d218600e91b4909f00746224849803a462a41fc01d22791f5600e92488f4300746d74751803a47f2377c01d11691ac600e8a1a8d3700745ba4695803a45ca25ac01d0969182e00e91948bd3007471644b3803a12ca2f2c01d1ac1178e00e8f308ba700744e745bb803a43822bcc01d10ed150e00e87508a2f007481d44f1803a2dc226bc01d11dd038e00e80e28077007401d44bd803a3c4a249d28b1b35121e31491cc862b0d0405a914b037210ec18a42db8c320b6a224c629016a0aaa1f0c4ab14790ed630985d0871f290c3778a4e866b06246684305803a4534633826d197905d617a927280e70414632401d9f360072038c3750741019e33c869a803b01cc45181750d9a0c140398c8700e2381464b801d0626048419f856100ce213c35f88690c2e18f2182c83f00e601c418283130cf647c2182c0711a8a0c4c0908067109e21a41648601090d01ce039817483db092455f407383da01cc43f41ed862601c20f4c67b057503060f680c103d101ce03985691382270c00e40738d9a38143ee812100e612f44018fab0cf620c4305407390ca) (ReplayFast.packedGroup 6 0x248e0ab8a1a90870b4457542b18c4e0cf415288430c4e0cf415682b10ca623863098a96916b1364344815716b520ce22a80c487c31a2c050883307c2184c19f81570fde0c2a437c6132392017c90b43b5866e0d34778836f0ca60ed2419c0a10d1620cc59c8627067a0a94421c6132392472c5ba430b86161742419c689066e21bc31382ad0563383413686270a8e0cdc556834d059e19cc158893b116a017c8e445038ac2347c281482b82ae20ca1adc313127d0c261ad836506111a565cb91988d1b0c4c4b942f3870a0bca1f0c31301410836313833f0aca19cc34f820c814302846c38826872318ec413420d963e238410683b3078e1a5413682a506b620fa182c90d18c908362b282391a52494a05ec4af139d028641580bd060a02841c886270ce6061c22a89c90cf6229c40087671086301c1068cab2349083633d8a69115102f61c880bd0472168c53e86010cf61a344018669030e0b241c880bd0472167c3fd8305099e35b452e40bd860a02841c886270ce6061c22a89c90c0219ec34688010ece210c60386010d1a200c3d2862701420d044918a5914fa32ac05e8a3714ae12bc52a40bd817a08341f04923872a180434688030f6a3bb47cb8a5c908719640628239152e0d0c5e088430e1641f41ae8910920b0d040d8828f06d9226631385a7109e02bc4314305830e180405083910ab6226434583050cf61a3c401877119c60484295817320ba22a4459c61b143d0c162ad862713920d045a388e1031a0c148e487a9056a22cc3d048998142156c34e88758c4e3a5a1c8c63b1a990c162ad885f0aa206341c88239077e0eb42bc830510ca179413681dd069e3d4a415cfa101411e9e09484ad9aea456c34640a1814218043d384ad1b0e18044858187025221d23d3c6010cf602843d38a590fad1e9e300867b0d1e200c7d58187110a35342edc61b124512b62ed89e8895304a47978884841b12a405e40a181420eec25680a107761e9c20d8f6d133a18ec4158b6b077617546b986610b4a169c106828510fd20ae3008d2f1a951e9e33d80a10776180434788031f56061c6a882390cbe4412256c33d0c4e08e432f85a50b4e0ef45d3856c8837182446442bb8c761f5a050c7a70c02028415d85db1af50aee05087a71a7235320f4cf2d100502f634580bc81433ce44f88f390142189c19e868b23920f1c1ce92730f4e061c0f48a390c021a4c4018fab23fe20243ca868b0c4e47241ca84c1095e106c20e83d500f2092c5d041e99e721e9c53040bd85760ab4152809b1c8249cc2378c43128502863d38b3911320af430086690142149c05e89df1a3642ea05ec963112902863d384c11672226405e82bd0c0207a4256895913da24144f18217095202846ae44ad8cf61a3c4018fab114212b44a641e992de20ac4cc89a703d122663d386010c7622646248945129b2534293889512a5253644a8958928b1e9c2608601057e085c72f89450a4e225468d4945928a22544f149458952268a44cc6010cd222644b789a71eaa0afc4a285271299269e2548f67134d22663008899189120ae30d89b08fcb15740808477010e04f428247a78aba2d444e192870936131408280ff1056180431d87a70fc92ece5d9859c9a73186c51c852714c12d267d688848fcb22544f847a7912a27942548669112a1f944ae890b0f4e17bc1ca8b48934722544f6496f9362149c4d149638c3618744b789629a031a144244cfb8d12199428d82f701892eb61ce85df019a09e249dc93b216d2dd64318b7504f1290e3668a42916b213c45a4ba7812e0e722d6c031006616b225ac4b512cd2ad655a91a10a310b9e1738d0094f72eb40c94a5b8d5a17524fcc3b11a6926261018ba69303017467d4929989227e43eb401d824234e400e439b8c3226221c7c39b071d23ee4c08a5b014224a22f5c5eb0b391c4601d8711021e146231cc63911f521b6257886c92bf186430e895e93f319ec4fc49898c3a262252aca57139e29524b7c52712dd083653d820d244e09cc3704a7b9efa29ec370427381ba09cc53dc32d03aa3df2533c42b0b39195632a8653072521e644a8d78873b21e4152439b87360e7453d4a218ae22882377c6ef15010e761cc839d14cd0e6e1cd839d14b528ee7878a3a94871a7452148fb8cd63d92377c39f14d5113647d844d0ddd111e2238392973b01547a649bb973a146a41dc6a70d3a1a94062883b137533b630a8cec928f251c50b4d1b9b36277a68bc3eb1f391f3634287cd0be1341e0df81c10f363f8c4444ced80fa1de220bc567090633b46b8441387023dd2204c4170812106420684131a0d25c63f889710075292e8f388bc882f102420b840f080e346220bcd0b082a3bd21e7c037079d102620b8a4b0812102c68d4a4b9a2e10447844a3b947612ac5254ce1813a031480a8fd723dd0b9e65082e719c1366e25589e2889b113407149479532250451a8a890cd6251a6ccc55d1b7d342676f8ed108ca35f220bcef91de6105c6844d9395b240cc1b64cdf80c60f3a140ce3f1ace0a0473b4ba199be3a6c1ff8e9e9377125422948cd851a23321b4c0ef03d502a64dd836880032e8400080a8976704145d949db945624841f989da880b10146c94d959d8a18cc7844d9399fe3b7c1ff8ed69a630384839496b8d12055c4b54b478d3a156c5a34ac7909e)) (q (ReplayFast.packedGroup 6 0x1bfc8258208936325f410b89b89353019402f923e8a0f141c2ee49a78c4a45d24d1c4d907660f1c10246d78d9a19cc36b49a18ae215540ae49998a121444101450d8a1a141c101498d88b6207a4bdc3a90f122f846d243cf80420f3a139c2730326489a280c4bd0a011b5e3128f2087830f0436b45d38d5e424211bc26d046d111e1a180c4864b0efc1d684470af107ee19281fb0ba50cb684291dd0659251627e83b310fd170633983b1078a1704305803b04c23cec4a2487781e243ea2e9d1cb007608942e948638c4e008c11280b310c509e6344860b04f200ea223c15b129e21dc12043e987d2111a4b9c6270b4e088c2ea496f8cbe243425e4963895e294a4a9c90107be21fa4a7c689131925362ae8b25097a0ecc27e494585a64622106c2ff04191c8e0948c570e450c861ca83209287331c016493f80ca00ea158c5c105611aee2e785d100ca09821c2c3b1078a182a106c20d070a4a1a1b8c94102522a02183c34d060e1a1c4d4436b8d5a1aec1b84355867e0d541b54139867e04e21a5c6af069524ee0498095067e159c0dc492387be146a038ccb100e1025e04b809305512386720808700b2125244ec15712e6052c0b5402b84da00aa44cc09718c121e625e8b0487733eac3b887a88163159c05883b890df080c01d44bb89763eca433c189026606d2430cffb06d5210e240848310ba301a1f2c6150c1e0f9421a48178fca1b223f7c651230504e609c8edc8fcb00e48c247a9a12e2fec84a449383ae124a3a8c22909591c8e0bb84cc8e1f48bc01446ed91ea1e9c4bf46e38efa2c1a2fed17924c117d69178830868f16bc2fa8347095a084443343478bfa12b41088619068d1b460148a08847b08f491f44f3873e13ca346d14314c9186630c868c870b30fc2f7420d82ae083450d838519f21af449f469597ba300c21a468d8c3626ca226c0330899154e2ab85528c7300dc57942378b56210a103c237040d17ee34e8f81018a128489486a30d4e07742ce86a90d3e0acc1ae8bcd004e1974287865106ae0c3400f92710ef210948a785e10c2516fe79d87228adb1c3c48045658c12291a2a3c66d162d14de2d18c968a5715a466a451f8376044460744f790f2312226fc5250f4d12b6300802d08ab19e41dacdf10fad0d4e0668b1b06d90d1e31c87d686670e7c2df430b86822d1a181c5e1060509e60ad834684eb04e450c423d80b62eb209bc4d90ad9028653e852514a100b6050813704ea0cfc13c85a3083618240168cab0d0e2a5c35c830b00360ccc7f388431a7a0eb4339860b047a15e2199c6ad0d8d0c2e3438609102d0ac632f8d290da109e6050813704f2189c18986730d12055c346836f061109e60508275026e09e41a98313067e19cc34481570d1a0dbc0428309058a1fba13cc30b24c509d609b827907760284158834d04ea0e4431382c30472169c1994275826e09e41dd80a105620d343008df70c4e0cf413a82a486df197c32c8a728667218c2ef8f10860f38348fd9085060d0ac609b80a1056232ac35d86ad21390ac605082b106170c4c8ac8fbb1df90c262ea842f0ba10ac6050813706260dbc189915902ae3eec10f921504820b4c2ea80d30af109e6050820d026d09d611c85a723cd08361898c1e8307321c79a8f6d07061b8a09bc0a109ee028409b818304ea08342b289a1027627d4295427581420c4c09d813f108205c20c1c13701421a2c0c18627067a0a9415682b1222e025c2d18ce9121a0ecc60188fd1285060e05081371342060c3458275120222d48ec8c8684eb2684189869f059e47ec1da82750e05060e189893a826f04dc8d280a10d9a0c4c1ad86bd1246167209bc279067e060c05086010d1612b42b281370c4e0b0c10691c908ee0f1c1d9833308aa0c24049828f0c16137c0ad830b0a8e25ea185c6730c261de41b2830a89bf226401d8a971086184a184c62723920b0c23b82c105560c2430991aa8667189c8e483b3078e0834339869d10be350426d889910c2238209bc2790a3e12b40c18137014104fe2b285fa826f1a5409b80fd210202ec09f8cda826f436c29b801b1f3e19cc09b8d91133e137c199894f0e061a241a341378aca0cfc1ae85c5037604dc6354695a13e1a5426d83b324611a56376860b0ea1147e0c18279095a1b342b2833f0ce61f9428f86271b7e2d1c22a8547818a0d74385451f84f21b3425685651766060a256c68b03062ce431391c901420b0c23b8601233204846248a59095a061a27bc313070909e60c180a104f2168c59c82c30472300c23b85470613189c19e82ab012e168c11c86870ce624341d9851f0c16218c8af89e708aa215c83684f70611151e59c82790b4608e40c182c308ee1a54050438582ae063c5ce816e84f3060c050868b070a2ce4313833d05860b048e4861318060f1c54b91cb0556194c13c80970a8e213a1f0c31311390c1e8d08306870b060c050868b1672189c19e82c110de184c1558c5d152e46ac329834d062644ea0c1c0a10ce60f842d187a9067e2ce431382a5055a08e46cf80af1c820e1410683b322be182c6f5818312210e1634383cb070a0e048ed915f0be11ea605083e10b4619cc59c8627067a0a9415682391b3e300c02f88fd0f520ecc4a1c60b0d0e279c9438f7b1041147e34f826d0a3d1ea63d483cb16ea0e148ed493ba50e) (q (ReplayFast.packedGroup 6 0x67c6d38dfb02f21b84195ce890a661b8c7de42ab81f6359c06e8e8b04863a142328e8d1c4a16140e480e5052721f45af428d8a1e374a121c2431d0e040473d81b701ba3a2c0678bd917b60e0421185070415090e07d8d671d1a06dc06e8e8b051a3a14121845908be1b6c744424381ba3a2c7128e8d036e07245b487af0f5a412c55386fd167603ec6b38e251996369c07280cb014a090c0cd819f0a660a3e3708dfa851b389407d8d6701ba3a2c2328e0716d109fe6fd825f87a63a22121c0e50196332c0529107037107563c48208836f03747458e8f03aa06da105c6351d2107562bf8e8c836f3a3c0db8e8703aa359c712808b00de037474581c901ca033c03d87ab0962116422f84651d12281474241fb801224620dbc1b703d7359c0eac0fd1cf603743198e8a836f389474781c50116037474581c901ca07543cc83d90f5614cc258845908be06da0eac1c901ba01a466c80850b2a226a0e4c0dd1d163a3420a8cd9037b04040ca41b99b4e05e474441b79e923a220cac6331cf505ee06e8e8b019e116422f8a051d1105e60cd819f1bf6044475141398b023a3a075c8f31bf5037674680dd1d0a040c66c806901fe359c01f808b1c4a039420789190de203ac74781c50f3103ae0728105020603fc6b38e2501ba3a1466c803f081e246467586f30dfa39ec06680eb1bf6067c31180a31cee09ec61440eb8de61bf437880dd1d0a041473d810319b201a407f8d67007e022c71280e519ca1e6474181c11ba6045c07584611d12152446f899f0336188c1948e7681d7029c052827f0336415c73b40dd820a040c66c806901fe359c01f808b1c4a03945ec8bdb01ba3a1c746840312321bc43c48799038a06fc0e08e8f1bf6374c675810302e2045c06385110a120f5c1b986c881bb107c06783811eea041473d810301fe359c0458e2517b22f6c06e850f1ba60e040638e7319d6041c286893e81bb040c66c8e251d1a01a407f8d67011603940658e8f0b02071459883d90336067c2998ab51bf5035e3358f7e81871cec078858503d501ce5a18b410d7d01b60dc825f2381003632c91710152189c0068a970b9e0edc03682e5090639044888a2b0c6a1de2036c6a900da021c2a080cd032a0aa2036c69d0cb219443bc806d08763e042388ab114560ff42f38a5080db03144f0909b0e150036353869d0d3e02a422c862704f600348af806d04460a342e5829323ce166c24a8f81154a41244908c9d12221e8c025837d01d501b634f800d22be02a4354865d0cb2194432d84590c4e09ec4a883b7076234dc64e888f120601b403982ad0f46215c02484710fd628ac0e590e480e7120c1478a2b0c662442006c65922e21aa434e869f0152189c13d800d0556402c3a7815909062f1c06288571212223c36c8139188207cc444806b2119003635486a70d3a196432880a90c4e172c91c80c3001a0aa42cd84951f02125c0828aa501c601cc64e8909056617c40bd878c801b02a417286a90c4e09ec06b836d05ca003406e41399a0e223206ec69d0d4e172c2458f810cb219442f885be81af0b947af8aa5018a32744848911111a06fc07a800d210e240a061c6270d4e172c91c80a91e762dcc34e845901ba032c06f81bd018600dc62a8ddd08ae0b945c3848b154a2484488888d1112280c03b80f500d61172061c6270d4e172c91c8223015209ec4dc80c305ca04e40de80df0196037432c865b1ebe2a941c980c51212244444680d7170e03d436986d5120504e62e586a709160e240aa90cd0ca2196c26540c38b961a9c05484590c4e166c24a843b154a1e8c5588921193a01bc0258aa3111902a609c81791f920d040db8111137207ec2e58ff5154a452c24b80b50ace189c33980c3063218348e686cb039202a2061c0b5027205e47e48341036e04444dc8add044a088c0fd85cb229605cc7fa8aa5092e170c2b386730c4e07542358d81097623cc10582c124da1f540e98b1d02de030c121420b87123f241a081b7110618b41b381610a3907568a58341036e3f240888ff5092e184c0e4888303aa05f48d4832b12e1075634f91c71f85072616187d515ea05f40ea86cd0d8e072209cc1fb02f2159c33980b50682189c2248fc9036e044409c884f0baa0edc1d8885d0076301c243826d0416184c2598fc1082e471c6b544b38ace319a0fdc1fb02f3026406380d51a9205e48a583b7099102c631484b301622dea3b1c67d068a48ca31fc2df0fda1d8c2de87b90c7d276e0778b30932303bc4fe49518ce617543528664918b186c51c48bd8a9249aa3cdcf470149197e32f8661023d1c7642789ca88a7067c6be42f9984e089a0fbc1f705f208744a841f785f226420e4c1c913e2009441d8037007207dc42b871d08a507de012883b0392240c03689f10d3e00e4488879b018a479c48488bd111a41bc0fb8fc71a0e09ec846479b804a00dc01c843b08a71ac4558892107ea28ca0e4c9f1004a20ec34e80370072428456c9033047e2424488878d018a0374070900d08763e043588fc308a62ac44ed89210f3611640378cb3039223143d149f18d521a8c01c8d930cb219446908a5090771a7c7208087019e040c7ea883a8d331a2c4fc802c806700cc68b89708cff19fc34c49e98d42483c3eb49e3842234d24efc2110959272630081de93730894111803a9367) (ReplayFast.packedGroup 6 0x41ec71280050e8d06b60a18569021a3a140d680708233046471241b987e206e40e48e870433108474841c98afe1ef4300852e837303cc0e78f7312f644aa08cc10d1d0a01c408c856902de06b6211851c8233071474580f71d1a15fc0868e8500e20fc4001815f19b2046425884591806359c01f81b8823307143d8874106d104367468e8b00e20fc40d68e8f0afe38940868dd302be336465287530df2066c3d980e1103d04360e280f70afe04646fd810d161a2cdc393819b0f66038425841198232038469284b08233066c0d581191acd06b6712839500e206b46e9815f043106b67458e8d0b0a03dc03883f1039203840d68dfb0222075c885832b032506b67458071035a3364746858507e22c3409d87271d0e1f14214852f03f7180474841c983823a2c746819b169e1cf437e8b5f1ace06ac4ea8dfa835b050c0c0c07902dd04ee667820881c3000c22c84650bbe359a038d08b00e202b630a807d1d2101c6009908b1d1a38bc090801321163a3405680710c3a1b7a038c27b0c2e01c4845813b0b5e3a147468cd9081e472430d87f91ace03840498299137239ec1b9887681c301c484580e10a6e128a056cc6d0c7a0b1c7da80ac82972ea46fd407180e23a1c746814b19b2060422c81ad1d1638942018b690f5e412c37a81fb07ad06b624184711ace06f4744418180e23a1c2018013000649141c18e89037a41046b3878f180606ac3a08e25033637ec74a81bf1d1e2d3c75a8e8a8297018c001808681c3044c5ec8bdb030101c6031801317b22f6c57c8381079611640388dfb01c23254089810f1ba6052c0c0c5a30fe1052e1c08f5d23ae3a247478b0d0a6a1c7c553844281c3004c031838107962be42b38b130266004c0318af907020f2c001803b109e021c054814b19d6201c71f8e8d00060b140708b8b0cfe1b7c10b8e2e82970e040018b0908ee2e9416280e10d8101c6746801300c62be41c083cb0c4a0254088884f19fa000c009806315f20e041e58625012a0444038803b17b22f6c2b381ab015206b424886bf0a16144c33f90710d920a0436f407188ee05ba009c01302de01c409dc0030295004e0af8cd91d1a0604745841500263a1c275850f1d1e15fc29487c11c4a1cfc0e2836880273a340c08e8b02763a340c08e8b1ba6004c712413b85263a340c08e8b07f613ac294815f0f86053466c407189b220440c0813b03923a1c5b683f11d1a3a2c27580030bbe359c0388e85085e33640a687c30a520a4e2c28e2483d72c346e940718412012c232807083932db41f88e8b09d6000c214842119b23a147b68761008a32947a485df0de63a244758781039104ee1f88e8d03023a2c27580031d22009c09d8b6d1586177c6b3829307be21fc15587c30dee26d466c84231eda2e5471286b90b0a29340f542ab97b22f6c294852d0afe12b42868e8e85272b0c26c8e91086610e41dd815f03f209da147c48d0e563f7a0f5cbdd1e9223ac531834714bd06060c084c103d60a3c74483f11d0a0ddc2758b95035e359c025846107421dfc3c387890df241044da8e87084e3362147c18104bf000c12141eb8302000c0f58243892e131a0f5c1eb07e2060400182a11d0e3a342758e8904863a3c24d84c684870dec3cb8e2483d713040c0c00303023a1c24c88591cd907261bb83a0830339b4746848308e2359c744818102be07220c0c4711d12120c6b38e2500de3a3422c84eb1ba607ac2008e911c4a374c0e080e9000605bc5608bc71c7e39ec0248287030107ae1bd879720821d2c747878f0a66126c2bd8f6f03ae07565868dfa839333640dec403036f0dec87c89b4833f21ac40b417b83aa1dfa06ec4650d2d030e22f84b0800707ac0618e8f1c4a071406e8e8b0b060724072817b09621ec43a081e7036e369c71280030196066c0cf828e82f70374745846502f63a120dbc0dd1d16030c7478e250b060724072804703460464742817b10fa029207ed2790745000e29980fd000637ec0db8d67033e38920dbc0c3036e14cc00188b71bf603f40cd8e25033a369c0898ca8800706dc07e819b1736000a07ece2501ba3a2c0618e8f01ca03f208cc465052503f62c181c50ade1dec3a181e68187037474580fd1d0a046466c8ca50de21e241d482091d0e143c74680c31ba5046606e81bd1d1503f6746800301fa06dc32b8663018e016408c851b070217943058fd48233389407d8d6700b206dc0e480dd1d16031c180850f1d0e057c6d381a3008e2ff474483830bca3f5207ec003036e072406e8e8b19b238942c280fd1ba60c0408c850f02e23a1c031814d0e821f0c29484eb048606fc6fd83271fa9090e5918b4e81fb03747458e250b0a03940e0837f018738940e081c901ba3a2c07287ff000a06e2001ce251d06000c66c810106cd000e0e180031ace072406e8e8b01ca00fc0dc8e8c8007072406e8e8b01ca03ec07e8cd91cf638940e18e8d0372000c06141b98b0a216a061c0690386339406141b783d638941218cd9007e3a340db81c901ba3a2c2c289190dee1be43a087b30d8a37ec0dc8e850556116422f825e8557072406e8e8b01ca12c20dcc24319b23a3401f81c912321be43d986f30dfa03747458585036e032c2328b5f131a332c0dc42439d1a06dc0e480dd1d16039406580fb1ace38942c282431d0a1194155819b0346))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc0fd807f1d0a3a34025805b1ba6004c0568e870bde057c66c840f0a1e0fbc08785d9224a12b42af859714b623b208dc0ad1d0e01fc025801307163e446174115815a3a1c2138cd90006012c00984b90bbe359c07380690dee1d04378805b1ba615f471286c51bf646842878e8f022a046c2a58e88822b016c6e98013021e074c463804b234202b47438425084e12e4505854c80b702b4743804b17b22f6c0c08037022604540888dfb0272016c0dc8e8b037a2d5c0db41bd893210942ee41b980b633640c081111bf601fc7428b571949016e0c081b9015a3a1c001801300fe012c088805b1ace3a9c2ef8f810abe0a3a0dcc0130302045409c8113006e02b47438bd917b6126421385dd229e3a443008a52827304540898037015a3a1c03f8e851d1a2f645ed83f1080e103409c4181828601fc02580130302336402a8c84835b012c4da81499952359a09dc045123102b600980ad00fe17ba056c04b035a359c0568bb91ba502b60a180ad0006012c0d68d67246a18a41ea807f1d0a004c5ec8bdb0a3a15c42ba833d02923d0c6fd813b1d1506b61ea804b002615f40d68dd30a3a15c42ba86e11c4a06e46fd40ad8006012c2ef8d67035a02b46e941b993aa1b120d6ce8d00fe3a141fa815f19b226d43788789216502b60258e8d00fe3a141fa80130afa2c443c78f6f0f862c342978dfb095a0444892407f802601fc2aa81ad1d0e06e40568e891e6e0ba42ca41b9835a3a1c74683fb0806043474541ad80fe13ec02581ad192902b6025800300fe12246b380130afa0dec0568cd902be374c71283d701d237843c740ad8096000c03f84891ace06f4746407f815a3a2c03f8e871d1a3cf466c8403015a3a2c79e8cd9009623f46b38063136a1bc437b83a90f8606e42758141021e04440ea8dd283733a348178012815b129467c801280ff01fc0e48cd880ff06b4025801300fe3a2c20f914f192a13e40dc879f015906e620f84990006131203fc07f1ace06b41c080630096004c0bc845908be3a2404c849d0d623d243178e9108422e2c64a8ab90fee28820bcce8d082a26d437c87b301ce004c2be84b080ff3a3402580030bbe23f423d84591d163a240e48cd901e610540bc87af0f5a1bd455381b900fd072603180030846021a0d6c04b002615f40018107021e04446e98dfb00d602340e3805b1ace177c47e8e8b029a41ec39387b302f211dc66c4179809623f474580030bbe3a34009857d01e61054075414d87e2108c66c80f301d61e643d5405b821e374c0888dfb038e041c009857d20f640f439f805a82733a2c74884990bb9043679e8cd881d7116425840c381ce26d40d686f71d1e1d0415c40719d16336420a8e8c80b71b14712404b85fe004e03883f101860434742805b0026066c09c845908ea359c025814b19b2109c0af8e871ba6053405286ff0df640f44bd8b0d01d63a3a0a6c0c30272016c23a8d6701d238920a5c9b501ce2de209cc0c304be016a009c05b0186000c00984750bbd004e0098cd9000601c4061842702be10c4748805500b6125c04c810d17b22f6c2638ac3222a272c13b8a7f1e2e34aa009cd67002604446fd807107e226d437883a9021e07aa009c0c300b6125c0388013224a0fc46b389b50de61bf40018e3f098e11643fc88d104f60a0473d90db0a85016e746814b1ace004c09c8bb900b604e40af810d00e210dc66c8e85033638943a9850f1d1d052e09c815f021a01c466c8e851d120fc44da84610de21df403b405b8272057c66c8e89018601c41f884251d0e05347448071021a3a1409c815f19b20114034809107e2016c0d58e251bf603bc48c81bf1fc1016e02d801321ba04e6744810d1d0a030c03883f1027210942188e8719b2011482087930df2246471241399d1a04e402a8061177d04e66e98e89021a3a14061807107e2052c2138e8720821e2c3c786fd1ede2c346fd8139033606ac7128d67009603a4626413980e20fc406184271d0e41043c78f6f161a37ec0868e851c4a070483d8005027211642308bdd1acd04e603883f120821e3c3e1878b0f02043474283770e960e8c29980670dc214bc0eb81388297374c744807107e2004c66c8179036e1bc41d48b0d029506de66c89b5174a2efc1728d6682f30434742804500e20fc40cd8a771ace06ac7128dfb16ae2462086c0c3000604342388242821b01c4061841f1d0e10b466c83f11d1204340bc81ab029905e647e814d836e359a086c071018638946fd81bf083e3a1c2168cd901de0fc47f940c39d163a34149810d1d0a3a2c03883f11c4a03dc061842302be3a1c6e981198382046439d8c8a82331e241d483d7002e41ea061ce8b1c4a03dc08c8e8f021a3a1403883f119b205340e48d67136a06b40b786f903b61ecc0bc80c31d11072607b80030bbe116423d8e8909621ebc3d686f5154e24640dcc0090881053666c8e8b1c4a0464747810d1d0a3a3403883f1033606b46b381ab1bf606fc5a7873f207a05340f541ad81ee00fc4da86f30dee1bf43a080a5207e1b1422c827e829b066c66c81191d1e3a3474581ab1bf606fc5a787410a1e05347434119821a3a147468e8b00e204640cd81ad1ba6057c66c8e250afe0fc474a873f0e821f040a6852f1d0e180410c41ad8232066c7458e8d021a3a1403883f1039e06b466c81b90752) (ReplayFast.packedGroup 6 0x7cc131405b802e359c7468e8b1d1e003c74480131b4e01ec743805b1d0a116c061809880b73a2c3178e91085e016a04cc45b11ad016e00b805a80f7000c04981dd0942038c159819480bb3a3400983fb02923a1a02dce411acd005e0098da70346005a007c01301c2359c052805300b6003c742847b084606b2007c07b0336016c1c4849d001e37ec02e8e8f0396004c6d3810b01c2359c7468b2b0e261c1c0bf8533089e11d474587451c4901ee0708d67014a014c02e8e8f001e37ec74680131b4e000c05c847508f63a2c74284070afe13b429480131b4e042c3df8feb16560674712405b81c2359c05280531d1a004c6d380031d0e016c05c845908ea11ec745807b1d09016e7468e870026369c0078dfb021603846b3819b00b60264742405d8026369c0708d671d1a03b422c847508f63a2c742805d19b23294379878111ae3a1c287816c80bb03b40708d6708f63a1423a8e8b08b23a340098da700ba01ec743405d81da03846b3805d016611ec23a847d01923a2c08a880f032904560098da71c7e3a3474284ed17063a442eb8ac30b6a2dda064c0ed01c2359c02e80b508ea3a2c00182e515c6082c73d405d802603846b380ed08f63a140018da7001e37ec085845908ea3a2c02e80c9016d01760098da71d1a13b4027840700a6017466c8e3f194a1bcc3c08feb074e087409840ed81da00945c440ed81da3a140708d67000602e4064c19b1c4a004c6d38e8d001e37ec0858b2b0e2e06fc3a28e8b0192076c05640ed81c202646b3407b82f6235a007c0e11ace003c7478e250a92127c8528e8501da3a2c746807b08b2181c20380131b4e13b4027837307120e8474380c38f061ebc5b4407b81c2359c74680ed1d16003c7478e250b0a152424f90a51d0a101c0098da709da49ac7ac83730f223a1a007c0ed1d1603846b38e8d087615fc08e8e25038a045407b81e70e76003c742847b0236030c228400f81ee15fc0e281e70e7e1c5c39d80131b4e2cac005800f00f504760708d6701da3a2c0528e8d0afe004c6d3819b17ba116423d8e85009e13b4203811d09621ebc3c187c1074e019c298411d81da3a2c07b8e2481db03846b380ed1d1e11d424b8e8d1c4a114408ac5810026369c1b9838307123a1474384ed07ea1e42076c54904f9038674680131b4e000c04d80471c4a03a40d180ed002e3a3c0708dfb0a92075c79b88691d0a13b408a8dd311ee15f447941158a92237c08a899f06762fc457f40e19c4a03b474780131b4e068c00b8e8d021606fc05681db01921c5c59580e11d0a1cf479b901705b1043e1c4849d1eea043c8858aef0325043e1c4849d1eea04746ad851881db02940098da7008e3a3400180e9038a068c2c08b65002e079c22c810f0e7e3a1482590b31d0e109c24e84c481871e24744849d07b63a1a052c01302e101c613d8e3f050e39ec04d8281055e000c1624017802e01c400b8cd902b2004c6d380a5021637ec74580470296116422f8e89070622f474780c31c49005e0ac80171d16000c5608180802f026c0018e3f002e09ec140828720a639ea00bce8b01da004c6d3804701461bfc825815902f2016405280170006021c1f8842307ae3a1a0bcc1b719b201c440c40a582b23a2c0098da7008e3a340bc83830236029466c814b136a206422c86f304f63fac09784eb037206dc032822f0796172c21c41b98026369c0238e8b02b23a340bc811b014a33640a5845923b106de13d809b000633ac8298280814b05640018d97014906b61c18cef1e91029674581591d1a05e408d80131b4e011c0528459035a04bc38d87c50db63a3c2bf8528835b3a2c0bc81590706029422c805909d60f2c21781818c5e3a42052ce8b1d0e3a3407680131b4e011c05287050f662da4712411b87f6046c74341799d1a056474580131b4e011c0018e8908be05e466c818107e211da0c0c1590026369c0238e8b1d1a3a2422f817919b2000c5fe8d971d0d05e620a814a82b33a2c7428159080e3a320acce8b1d0a004c6d38e8d01bb2d7c37f871701da13b4595801701b90526287816a813311ec0018c03002632e400180130292017c23d838307a20264601908102f205643138013219626e4427830902e105e623d86da8187004c6d381a30b06030a0a4c47b180632e47a5413987f63a3208dc3f1000604e423b811a82730fc41c1800302723d242a2814907ba3a2a0a4c4a507e2004c0388c7d00b20f2a09cc3f1000611c423b80708237336408d83f1027211c403841399eba0e0c0018f491d4e22dc61d82a107960f2435c8e8b00ca49d40168a3a82370fc40018e8d082a3a2c79b84710a923a9c75a4115a342353c4cf40e18026369c0ce810b1d1a03845958cd9021e3a12064c00310d2125c0098da70e5a1d640648e7b0a860acc18e40c98026369c08581bf0e5a05fc29980c91f023a1a064c1bf011a01bc064410f870601642168cf481c3004c6d381bf169e3a2c05680ef1d2a1c547478e850a1e3cdc743853308062732056c01302d501fe07a81e480b742cc4298b2a8097329481b898c8027004c025807f1d0a016c6e9810f015a3a2c07085ef02be33640bc8148815b01fc00980ad0bde016c6e9810f00fe3a14746815f19b2103c0d640ad815a3a1c24c805b1ba601fc7428e8d002615f437b87c3022a046c0af8cd9081e)) (q (ReplayFast.packedGroup 6 0x5c898906b01a607f4192804b0b9e189c1fc404b802e44c43fa8b70802f2c9c411802d10e22a6a007c00f104600b443880170846330454d4017801e208c438802d08362a6a009c52b00ea4542007c14510aa237400b83ad07760edc007814510aa21c44dc80128083180415d4017828a215446e887100ae051442a800f0e3a213c23685cf0d722d44009d16d0c762e1454d400f8ce6003c2e683bb076e051442a887100250056017803511d1004e21184e5028a054447c851d24ca195c0098165022204cc456833d153615a400a8601042244746868b3f133a313c4ec40158c0239bc1b340138846054493286570ca2147427288f9010a10b401b802f00ae047c5d7801303ae395c6df85731746038c135869a80272a6c53486011251003e0a88037006a00bc09b8145001e21544389277222a109c54d86011dc23b7c6ef8ed114fa13b46d881111c62385407b924c801f054427280150a32004c21383e3020e00dc0178035028a215402b8871175e49dc09b8165001e1f5454d86011b2a29f4291804119ba005c75e84ed1b55010671984ed1b45005e07a880c802b00d43299276802700d40a885b8801f03440eb865f0075000e0018e2480170ca48f3400380a6005c6b38015000601a46af40038016014c745858301ee003c74481c50122004c6d3905121562cc4831819b033a37ec025805300823a1474580f7001e3a2400581c50122004c6d38381000643646e940038006014c00b8d6700823a1402f80b704f6024c08b91a117a600ec432831b065207bc7e78e768097014c7458e870272003c4398e888083005402980171ace002c7458583001e3a240258d5e802b002c0298e8b0b0603dc0078e890026369c1f880151d0a013c1bb845b09621ebc3c188d31d19005600a8e8707e2014c00b8d6700163a2c2c181c5001e3a2404880131b4e000c2118cd900d201040a6805c802b0fc402980171ace002c745858301ee07140078e8900060dec0378e851d1a0f5c3c7904b0e821ebc00a8b4e80df003c744837b0016014c745858301ee116c2588ef70f5d01760cd8c0280b7118465a4053801e3a240298e850016071404880131b4e3a34276807719b2016c6fd805d0a6601bc05691a119b601c41fa8e87157a3a340298e85001e3a240098da709da002c02d8dfb00de02440e2807719b202b402e85332342267c66d8071081a3a4419d90f317e101c60058e8d0b020bfc51e406f801e3a2404880531d0a002c0e2807719b2004c6d384ed06ee0fc421387971d0d01760298e8500163a340098da709da160402e87bd00de0fc4294406f9d1a01743de80131b4e003c744800b00a63a14276858106ee000c3bb85290fa60fd45538e87087e126418f405d80161f443bb405b8216067429a8b2b196e26aa029c0531e7a33647468069001e3a2400581c5012216044ed40418082246459e914480a7004c6d3819b034623f46b3400b80b63a0c0e1800f1d1202440098da700163a140298d67008e03a400b805d021a01a403f405d8026369c0298d6701d2016c74181c31d1a3a3c0078e890122017466c8069080641447438af1051901760298d67002e004c6d380e900b63a0c0e18e8d1d1e003c744809102d6143c743806f080242ac74886fd154a01c45fc405380163a14747800317b22f6c02983f100ba3a2c24d8afd11fa120c03d405380b63a0c0e1800f1d1202440098da700a63364034804101de01fe7f0891880a7002c742805b1d063a34747801300062f645ed81491d0e01bc0298e8b09362bf447e8483085a01ee1a082911e86130a029c1c3001e3a24048800301ee16142e48b310f6600560cd80eb1805002e02d8e8303863a340078e890122004c6d3839509da01dc66c801500d6002c0378dd31d0e01ec6b3805300fe116422d8bdd1d16336c213889680ff003c74483770026369c02783a10efe1e143be8445087e04bc299819b033a46846fd407b88c22f9200ac00f1d120244746805b1d06070c03b8cd90026369c00a80531ace03a42308c752155014e1f88e40802b003c74480911d1a016c74181c300ee33640098da709da0e54747801501ee03a407a8e8b1ace39ec02990f3161e3a4403d877f0f120fdc74384271552121471f85d70a0a28fa03dc00f1d120ddc0098da709da013c1d283a10b6a11644c08e3e802b003c7448091038601dc66c83770026369c276804f20a242ac60987170f06418c39d83a108b211846b3805317ba21040cd827b00fe2cac73d801520b2098c73b407780d2103c0778fe10275016e00981710026369c03d8e85009e3a3c0ee800300b6126c28b800f1d1201dc2788095012637ec0d8843d1ace20a42308aa280ef003c7448e771d0a000c73d809908622a9471f90090eaa1c8418f8076813339ec3188e9080f7016c0868e8f1d1a003c74480910026369c077807b08063a1c28790d31ba501ee07780131b4e010474781dd0006016c24d85171cee246437986fd00f6359c0d180a30c4609ec73d82b3175501ee3798feb0de21d3437a80ef0026369c020806903ba000c24d85171cee0d0c0498afd11fa13c413d819b1cf6098c6ea8265201200540df812c80b73a340078e890026369c0018e8b002e03dc2c28d6700b63364020804b082a246474286f10df218cc02f874d0f6639ec07580bb20b2260413d8e771c7e) (q (ReplayFast.packedGroup 6 0xeec26c83bd1f4202745b6833d0cea13ec09a819f0cae08b443581ff018a02145ee815f0a3a2e2407182b306d60aa2071c0c706ae038c5eb8338818b0eec26c800b026a19d404e819f0cae004c5b68439141605bc1dd84d9077a08b40ff81350016390c04e8b6d018e19d44cc87191ea6270c57f401380161364062816113a6004a062c3bb09b20ef47d08b6d1a8a31f479a80d30a3a058c64980c481a73dec60180c586ba1f6a009c3ab0776027433a84d913121a0433b800b077a3e8419e816502c210e43b98c930a3a031427881ff0552185c13b87d71535002e1dd84d9077a2db4063853907ce1084211800b187207740ec81690a321a046f882770025002e005842308420f9c1dd8b6d09b20ef429c91d907563e8404e80c7067a19d43b980c5006a0804101850d03fe1a0438c8f7d1faa3efc9438c030fb637c413b8c7d0027048400981390c7a061a062c4d9077a21fc01d815102d1002e211842107ce031c005803101a62264123835d177d002e0638b6d1f420f8c06280f5075613641de833d0bca03ec43c887f00761ae40a8811f00160e7207dc3e716da13641de833d08423e84256826d073a1ab43f48a9a81eb3f547df8c030a2e0a8a062cb6d095a0f9c26c81dd03b214643408a9a813b2db4063833d09b21a7c35286510cb2197434e86a7143a284c5ca862b075602740628d311fae3e8463780f50bbe0e7415689b724e603ea07ac69d013a031434f80f503fa3efc07dc8570846390a063c0fb01a2031c26c890110421284086813d07d6056c351869d0d4e17ec6ee912909fa40544d6848312cd056e48083eb0d12136433a820310d644dc1c38136827b208448084a10cea32b41f786a7217d0436410890109423e840ab80fb01a2031c34484d90cea2db40fc83df13121a8c32c869d0d4e17ec6ee8a13225217ac80a40fb81a23e6c26c815701f6056c0fc827701f613640ab815b03f219d434480c701a20434189856c81f703ec7d08157018e1a2419e84d90cea3aec27e813d0d721a9c6b0839d01de41b443f415b81f624040ab80d1157249f4416838110fe00ec02c816881f7055c26c8b6d0c5239b45ac83c301f5043601880930b5a1c3433240fb867a358406880c70d12136428d8d9d070212848eb83cd01f61a8c34e85fb1bba0a9415b912903ba12d207dc4d90cea03ec6c740d1818e04346f5882b02b6031c0868deb0b4e13643448f1107763e44903816116b603444a9415b818e04346f585a709b205e2086c6a716a21964486800d0d3a1a8c34f8627018e0cf426c8675154213f404e80c5021a04cc67d82f705ea0fb46ce85fb2252077404b90150bd617a41828269044634fa099c70b1f96021a086c6a71959031e08680c7172a1abc18b40c782661984086815b0c4e173c48689010c260fac30580c706262272099c15b021a17bc1688f110266254a0adcfa1021a0b4c16882cf0cba1a2419e84d90cea39b475d84fd033e1ae411e410d80be043416882d302662e6401d413381a2350445a410d859e0b44012801f067a136431586b9135204da083c2d105a600ec1f5847306061f3207dc037004200bc01a868910fe05ec0868f87079e03ec0998165020e1c42099c4e505a600d45de817881f70084017803501f600345d7410d89ca056c1698021005e00d434485190462499420f8421021a05fc4a7830f226e2fdc2e685c702661f9c7a2912882ff056c01780350042228c16991dd043d0436189810c82f70c4c0bd410782b61a2493284a109ca0b4c01b8021005e00d41e78639144e14dc54f87031092041a0bdc211021905e603891e2821b0b4c0ad894f006e008401a802f10fe1a249328711094249648f183e7153d03ee33983851791039e2d29100805703ec21a40158056006a007c6890ce60f9c073860908d600541d683bf021a003c7b58579109a031c2634171a2aa49040548c2282db2cb459786be82cf26cc5da415983fa33c20a6c20103fe29ec7c24107820e17ec5258ddc8297087430f839f0c7d05164cd8129120d04ee56a8a2e827304e4507820714120b6c0c3413980ce282430089430422061c064861d0c36256426e89ec8267173c339917b0d121aec179803a8263136c3b68182825f1cd4391412d8c3a302a08ec5611889046e1088121138a00b208bc7bb106100560108014822b16a41f441138676219a075c65301d5044633a8d98821b16ac4ba40ad96ce02b2083c389093a2e7c54e40f7a2aa251a07ac69d19c103be27189ba81db059486240eb8c960dba073c565083501ee18c82fe80671a7c2d186730c4e472c03d80331a01038630e8b44819319a44f4400d8d460032061c8ed1f36293a02ec7b52146017205dc66f0c3a205205cc1130cc2195c33186af0d5a33f44d184fc816f097456a40b38626063a056c5631ad1029663b802c8133116425640958abe2dba044d2731fa20a9203fc031003e367c113407ba04e174203bce1508a638c203ac5a50ba901c633991d480df1adc3278f7c80db09ac0584069866e09ac1a7833080c3189434e86730152301c00d405f8626083202ec4cf0629014e2b38341016a01b4224404b842e212a013c61d1315005e0ab804b001e005c013894f0d12495c186846d05a2089c0308166804f0b8c00780950112024c0138d7d19fe385407381571bbe071c36e404b964e) (ReplayFast.packedGroup 6 0x9c2918d5482bf061c10b86ec82b7249c7768d54829b18048bc84f682970a642564149867e147c2e2413b8276061a09ec003080904e630c8f150c3627ba098c601030e18849168b491979047e0c38f151089043608f85a3059e236434f8673021a0982025c61d009501d61d98074823f088c11b41199f56425c09085670ee20cfc36b921108f6111c3d4410f8abe003443a410d844a45c4016410b89c60e2447c4109a43a2b1a030c0610b1904060308a4481f7018417540f580c21cba073c0611ff103960308ff6802f182400b40e3a2ee090206ec39f043a187c0a586410c8616f48d784f2819725bc4a284fe81331f5410d9202810313841f185770a2901de313800d106501ae3378603095e0afc10a405b94da24b402ac12918010046541892f23ea29ba002c95711e2077c0148129042204844bc82670059000e7208d7d0006032c072810302023b7c759805b010201540af80111c62377c77085851afa00140cd80770dc2043c2998edb08be01ac39e8c8a80d72a9c37e843f00122bb2002c1c1179e224c0028b3480ab000c040805b1c6204040818e411afa36c402a819117f21bfc81e806b1c76377a035cd7d1b622fe438087411dbe3b845a781c50a1e3b8a02dced70006040c76f8e310202039472080811dc216141fd805b02be04646ef405b9c6216146be8db100aa06445fc87010e82030202aceb31afa004613d82870eea42bc7324003810e11dc02a8ed11b6201ac77180031dae3b841ba84ed07ea1e5c718400380d63b8c0438055007a11dc11a8e410022066c00140119da236c477084ed1afa38c40c881c50b0232d45e7805b08b2342404c827b1db63d2424c925b05e223ea001c06b010e015411a803d004a390407183ef00223b847328d7d000609247598ee31c6205ac0e2858102aa2f3c2a18e6080d7021c02a806b02923b5a035c2351c8211dc043805501ba01ac6d88ed11cca3b8427683f519b6269410b821d12ca434406140dd832236c2035c061010e01546d884771da208d4732803d004a007c01180dd1dae143c8eb81371bbe3b84464801100d604242768b2b124a000c48b871303e20e5c36740dd810e11dc768803d004239046be83751c6203a406e8e1503ae064c88585331db611843cd843e81bb39046be808708ee3b4402a8db101ba3b7c71880e7046a042c77084ed07ea496c5f28099123d039e250849b1dae037476f40e38336021c02a8db108ee3b447208d7d01c63b5c06e8edf092e3b6c23080e70dfe332c71840e7a09642cc77040dd88ee3b4404380551b6239046be83f301ba3b82071ced11afa127424c8edb1dbe34241bb8b5f0df61df422040d5852a08aa069c187043a2a62062c60f134e184a048c9a70059023e2b086cd0b8a124c281408d816a4842029c12100a501860628061114e19e4062408b8422250a030c0d5018a019c46a8061030e200c0718733011a022c30d808f107a30c40d48121117202b4457408f815222ba030c0c500ce200c7d587570116023c44088d5108e18740c3883105160484108802d00c2271445c4061812202348518c1b11821dc4399808b030e034c61880611079038e0f480c481a7034c0c340d5830e200c1f0877101a7452444840c59f36239204ec51d0826146204bcd2700d21132042c3eb0c2500c685a82ac80570b840c3400b96da031c19e84d91f420ef40058b951d763db435c8031010a025c015813712e6350c35786b9067a02743ed835323dd027619e82ad06a6177a015c6b9067a0f7c07387e5055a06bc0158694810b02141f383df16da002c75d8135018e3e6c54d8601013a20dc43d87d6813b12b430089b908a902160428b6d00163aec7b68031026a2e5435784d90bde0ef47d080c7067a02740aa91a102c2419c06a849b10c2145432a8012813b2db400580850bde147424d9066810b13645b6800b1d763db40188b95018e10d40b2815f0a3a146c32b8655067234341a54031942a3d246ac8ccd0869002e5b68fa10062002c06383bb095a3e6c09880f680173e6c7d08b6d006212b400583ab09b20ef419e85e310ca46840fc8a9a806302741dd84d9077a19d45a586850d0219dc5b683bb153618041da401380761794565400b9f422db4063800b1c86004c0188d3101e900c61d5800b1c86004c0428b6d095a031c19e80c5006239443308f9b206646c454d40c5826a13ec72183ab077613641de8fa1013a2db4063833d10fe17941368d4311de0e7435680c51072057c568834f06d6034c161860f17ae21a479540d38faa0daa062d115048a083a042c4d9077a3e845b680c7067a31f435c8d61073a305c12682b706ae09b48fb803a8027002c72183ab077613641de8fa1013a031c33a80130d0a07e45f4820302a2265c01d8f6b08c615ec07d8d448027002c72183ab077613641de8fa116da031c19e8013085e03140718d4518fa3cd42bd80d301aa34c44e3808481c70314009842b0016390c1dd84d9077a3e8406380e301f634c4943857a81f7350c11640e3826a004c1d583bb013a136433a8d4119a61b22062c01300160eec74e860e810b053401d40138016390c1dd84d9077a3e845b680c7067a004c63e8f350d72021428e91a1045a2e3c0ff8fd51f7e2b32042cf351a8a390c26c83bd1f42031c19e857b1a6208b489b814c8027004c0058e430756)))) (q (q (ReplayFast.packedGroup 6 0x8a44e8802305521f9489b86710442096c1278beb17e618541f88bf301122f7c65286f10f1208241f38be2811319cc33a8b09192232bc5f18be7016a42240a0879301122c82032c0630d6601bc35b86730032014411489d100460aa43f2913700e601143388675183a2b145ea82210132309430a83f100ca30443338c91195e306405a908902821e4c59480898df246ca032c06f07ce2fb460a4063808a01bc3398063045207fc858827b17ee01940448c1d158a2c040538c108113018c0ff8bf700ca19cc114827b216200640228089049e2fac57d8bdf014f119420587f881130114053406380320146028808900c62aea044c25503d901460378ac500a22eda039c0450ce219cc13b860f18f201bc3198c24803301bc33986710032183c13b908515ca3094078806f0ce61adc35981fd01bd0066044801900e601142f0863318f1022600c80450112029e3198ada8113006402280890c66317a044c019008a022405386330031029e037822117da3142044c0890c6609545e5401980e6011403786b70d66309460e8ac50bc203cc60a83ff01ee029c5808143054a49cc604817505f630345a981cd0202006406d8c10828701bc0228073158a30942f08c15183a029c58080f7176e19cc33881f7095a1164022806f183a2b1460a83ff018610d46488c1921120dec64f878a814f01bc60e80f301ee2edc02183ff0ce61adc33886b301360ab40fb84ad08b2029c1449260814f029c67986fe81ef01bc339808902b208a46088b0104f6059a039c06f00e601143178c1c81b7324460c407384b601ca044c065199101ce022863515b501160398089008a01bc12d8259176d01ce022806f158a022412b8aba80c7093c5d8405184962f52022c08900c601cc02880db085601141f881430de203dc1f8891900de09545c6414388561e240a183f1178a2c445e141438f120fc40378255182a2c4460840db97a201bc06d40738ce219cc572860f00c6193464081f902c22b22031c0890ce619c430a8ae517a231fc031807281ef01bc6e88bb681b709546124073818601bc20182551829014602880730ce619c464d407395ca31fc1f380638d6a1adc35586b30186036c07b8063009b01340394051811201bc5388142808b011456780511575050e5728c2501e309545e8408981e2022204cc06f04a609445624089811219cc3388277011202641f385f3086d022604c806f0d6a19cc35b86ab0d6602242128ae5184a050c039890f049e2fca0a1c0990112109464440898132051c044843681bf27441144089813219cc338864d0c1e02240a181f8811319cc06f806f0112243c0b08b4d049e2d4a044c67301be08a403786b70d561acc0aa8b15165206641b6824f01122c820ccc06f16520bec1278b2082ab037c3398229062601bc35b86ab0d660db4044804d17de093c610414781320fc406f8ad3159e0dd456f8147155e058463441478ce644dc114806f0d6e19d4359804d07ae2aac3c78bff224a3dbc0188b0d03562aca04ccaf70186051c57280db0131051e339867100f9037e06f80f1185503de3398675083e2be2078c06500de19cc35b86750d6608a43f28bf707a2120c01840df8ce619c456480df187a18542128c2d00de30240788bec81bf01bc12d8c0881b710642078c588133314c2088c7e808b01140218bc280df01bc0ab809900de06b4323864f061a0d745b1409980de06b404c85e10c9a23e204cc06f062606b403786730ce2193461e8b0300f901be0d686730c9619c403780990d862d5204cc67300de08a40d686710cea193406f80f703ee0a9c3a880670cf23f344d8880101323c6c1f883e72406335c2b480db1f4e148c0cc834918c6227c56f40f7836e2eea06fc1ad0ce619c42f9807d03722ccc42640998ce619c4061861500fa149463f406f835a055403780818c9a07e40b18c8c80df05540de82c104de06b433986470d6e19c4359864d028e037c0fc809924063264040927315b211fc26b83e50c9202d48d0806f01ed051e0aa826f035a19340a387d482ab06f4161826f035a19cc338861500fa06fc3ea8155151a132463c8a3b03860fac0d886b50d6623820e1c0c30c96191c0e185ec837f06b432581c4837b09bc0d686730c9619c430081bd0c2a06fc3ea81c587da3d420e1c58f05d906fe33886730c2a030c33a8a8d02fe31fa0dec1ad0c9a051c16181bd095a09bc160859300ce19cc33a809924e611240c941bd835a19cc32586711ffa2d520dcc6730c9619c42f9853f00f902660d6864b0c8e19340a38098836f19cc338864d17a218540fc8161198906c606186730cea102466f8168835f116466541ad835a19c454d41ad8ce6019c54a40c39f36030a0cfc66d0ad6133c85340c394a6209c529819f00ce06b4061810f1189046e0ef811b0051067e529819f035b25a4413419f835a030c5298669149206bc4f28eb710061f7c46280a9123a06440cf41af830e180444a81df0052231410881210152271448e8191148106b60338a52833f031c520411d899e15ac1908eec80ef043c366830b023a027c4c0807681fb03f45764195926a2214506419399a2061a0c8d1f5030d063e48988fe8307019c27b41818b0e21b45c9417f8a4a490a0bdc61d12c105e610887df02df061c56a88b282d7186c46540c58d1600b40628a96804f) (q (ReplayFast.packedGroup 6 0x9434584c10186102404282fc804b130400f802900061a2c06184d91d7604d420484fd0d4e1af401280458032221c113861304022142012cf6d05fa3d244dc809300fe1ff482a88eb0a4e22aa00fc0030046007c01283c7026d00a6001802d0052011405283c116ce0ac2022c003005a00a42b380a90c021a2c06180451a7619a400d817f0d26200c02a87b509ea04843b8833f1892061c08f817b036a0ee40b9834506460a0c4ae40559aaa1f7a023c7b50cd2056c3ef4045803200b43128c070cb6194432c865d12a2210c72b4029800600b40148bf51a8e0f02014c0c300061a64345802d0c4a47241ca83c50052168c0168601030e19e434788031f5601144fd88bb114225fc087817f14ea02f42578f8d000a1bac2b483d520be1a14270820518f5011630086790d1e20043b388090f2a200c3da8fab005a14943d3890b11420b24376810f126a13bc27a84af1392134c268812b083a084c12580fa805318040c380a114fa1e9c49e4003808e00a402280550ab2000c0c38c7d02423a643108e1e808f00a40228067030e030c2938f350242180446d86d0808b00a40618045134205fa022c0290006011c06185ff026226840c140298186061c0148047008a19e40bf805f0d220012022c04700ce00a40018055030e030c2af815d0ad2011429289f712fa19ec2ff8d82808b00640338065008a2d1430b8e270f3a257a014c01900ce015403086cd250a158c0018047030e17bc63e848102421e740378601005101be002895b120e275c05d81770e6d01960338e9901c2256a030c0550ac6019c0028003030e030c26c876f14120e6c90f40479f42000c3458615008e33b400c8067029a301c30b882680ab1d44001c18700ce030c02a8003095a0844030852713922822030c4ad0422019c3348c4b100604e43ef405f80ce2824498829714e9000e06180610a4e061c02a800300be19a4625880300ca348c3ef40658186149c62588031f56158c2fa40618186061c02a800300be158c0338a090c0a1c3a02fc0670325000e7d0805500060f2434580c3098218540238408800700640618055033609ec34586290ace02d40c58fc902fe000c03e861519da017c1b2888324e620ba02fccff1afa38c401f89bd1809015602a80590c02061c7e688031f560184032812100ce017c50840658032158434f80590d9a0cf45f8829f0959018602a860100b21584366833d00c204845f88ce70296027c1a18d31191e15a4262859880c301543008fcd10063eac02c818700ce46b44eb805f93be46fa02cc0190ac21b3419e862900be023445280b512aa290c5118ff1045a48fa02ac0190c021b3419e818700ce015402c862900be3c9452180051a5a3f3401488031f561dc46f481212246063a02cc0670c0212b410881df1421015603389388007059403e86150005011e72080c30c02019c001816302ca0154023852514f1011e6c58de71b7a38dc02381a301d2070460281e504f61cf43a886fd035d0156300800302ca39046d48ebb18fa12b402c85410fb500167cd8a8900ce2a1454486011f9a20140028669124e1f8a002ca89000a02a401682110c02061c6278627000a015400c8937180d015600280a914ba2a0c5168a890c023f3440486e9150e22fc461880b0fb200140cd8fa10066469403040338c1200ca008c33b236d00167cd87c915123adc4028011000a01545b0898280c707fc5d7827280bf006404a405b8bb61f7a002c0051f362a240088eb710063eac0638055030e24ac53a924707c228ba02ac05f0009004600283e1030e15f47cd8a890cf201540618f8d0ad20044410800480ab3e6c54480051d6e200c30088271616187430d80551452261406382cb00b50156002805501a2261a02acf9b00222a22026cd751536148423580c2800b3e6c54481870cf200143008054800b018c002804d021e0042031c005009a19e430084dd00ab12b410887d70c3626bc0ef89ea80a308941118627022228744a640058c02001430e8f9b0f92459a002c04d00a200144a5895711e225e41648b7f00aa018c2ff8cd70185001633c8005018617fc0c3817f08f2255c4788b4912f1001633c86010009018e30e861b12d900160c380050c3a22544f9900313fd0146026860100a219e46c1895680a3046c0c3404d80ce280430089bf0592016c0ef8029042204846d484ac8033018c02880190c8e1934119801900ca059402886730c9619c4026812504ed019602880190ce619c40328431084e1a0c039406580de30243198c3280c7014400c86b50d56019421881630b3a018a032c051003219cc32586470ce2058c61e806504ee40e424740518ce619c457b807d00a200640b2804d81021ad435b86ab0d660132040c6730ce20204044807d18fd022657b808180de308400c8081086218cc639408180de30843188c7e80e709dc61e406580c6006461e86730ce2020413b4063803210bc6158c37085210c461986b50c8e1adc35586750d6619345c8858514ea13b4308816c80a319cc33886150ce219cc0d04045828a27da00cc06300e60064022806f0ce61adc33886b300a208a4154806501122b6c55f809915ca185405380db07ce2b4a06dc39507aa10d2053c3f10ce61f9433a8acf194e32446578ad315be2b5c22c904120961ebc5b48ab681131acc03786b70ce6) (ReplayFast.packedGroup 6 0x4ec458856b139e116c0c0407b867e00fc00d82cf01120cb43af4079807e000c00b8047021a006a023c0c3000a00fc75b88031f56011c10880bd0275011e3458eb71006000c0168d3501520e540234077867e00fc001855b0aa2330c03b85a3002e015c061807905a2156c01f8551067e000c345862501520e1417c91c880f33adc40587d910063eac0168211027612bc2c38569184e041a03bc0771d6e200c33489930fbd01de66180739d6e200c7d5866900df02a40bc802c80db19a402a919d030d0176016821102dd014630086ec807f017401f86011f9a200c7d5800300da49840bd8187234601446bb91ac80db017433c80030c021a7c19b86d70575017601f86011f9a200c7d580030c4e043c016821100da1a7c088806f00ba4982037c60114b24982036c003021e01a601682110c023f344018fab02de498202ec02b030e04a42ed403f800e0e443008fcd10121ba401f80c300ba0afc30e838d0c6d017601f8003015218942b086011f9a200c345806f12c2061c627811913c500fe0cd8003015200fc0028e750b1211ac25c843b00ba15a42ca405d8c023f3440190a3172629f201fc0030d3a18047e688031f56189436b8073066e23d40c391a31229000e300926122f200fc03386011f9a200c001819300ce24e4300845500ce29e40c3855f0f6a3eac3008067110a137c92381290b42348c0618a3123be12e434f82cf0d12055c1ca896b0b2a01fc3a4872a8007031c005800280b3491c0c3403f807e016402e91fb198605cc00286011f9a200c85180671516133461a405d80ba1804033818714623f3440187711f56313c02989de80bb18042fe40598c023f344018fab000e3ca402c8067030e468c4c7403f800600fc00386cd0fba1d4201fc067000600fc3a88b6d029900fe03386011f9a202c3ec880315160174002856b186a019c291803f0d190176033800315160174518868b00da0d0c0348a9480db18047e688011e362a447d74069831a01a43e380150cc208fc5aa405d8c023f344008f1b00ce28441a282cd247a2a54049800480b3019c518405181162b52021c027023d00c60c28189016a0d043148883006201b201fc52300b900f630f8332804b0b4c8f1401f8732030a004c55305e1001e3668561067e01ec68780070012016400f838f000612b4189835b06aa052c14d8050803f00240038d0f00b20f24366807b0ac215f413d833f033601f430a8e3318b60304012873d0dfa007c9088d8501d2028c024803f1cd603b4685401f98b6390400f829d1a1639ac12a8ebc8013001c36685610c4e21d4054830b00de023c03b80ab015e002469884c51e8900261898132800f01ec003860100122c9c54d400980f6001c30085f91531001e2b08cf919ae3524366833f000e0e54004862710ea0c2c3f7865b0cb2197450a89511702392493789b88013001c4e085690ac233e466b84b7097e343c03d8009095a1f9401e8e6f1bb900f619f8561184e35243668025003e035414d869b013e26840a440098dde2a62003c6cd19ae25dc2b08cf907e2343c2be827b067e066c04e80c10e7e412c0418079000e20644c8802510ea00f40048043012a299c1e880390fca364c6b1829d123502561f88099084a0f5c733801f1afd020e0cd857d013a030439f904b13820bfc2b08cf919ae0fc436680a1012a020c04c84251a0641042348d0481430fc436685611e7a3594533841f1a22410468a409d85fe158467c86cd0afa066c04e80a11e7a299c65f40a1810632ea04ec6cd19ae0fc4687856104f60cfc0cd80071032009443a809d1aa6007c14e8e1d04aa38a204ec19b04f60fc440c856104ea299c1e88d570fca0a7471082551c55026613d8e331a1620644c88d850086007c735408382ca020c0b18b5d1b6a378c7198e3b1632030204ac92118b6020c5ae409389c2480c38481f8811b31c484b81730eb606cc2a7408984da3832043c6290abe0092042ca17068a28d2029cad5212e08440294019803209e2040c019148501fe00c80ee80e70064603406f80321e72032c01902f9018600c88a480bf00648bd405780321f9a028c0190e51011600c85ba804b00646df401f80320a7a000c025003e00a40008aa900ae000c0228227010e0cf46cf80cf1ef612f4028816502c6027428040519552174c0654045804a000401480030aae350402b80cb044d0096014800100ae000c34580c3006a00e42d38201044617fc41d8087019e040c01284db0aae279c7ba804518fa059409e402588ae3e3c6fb401f8052000402b808702064a1a000c0031cea3e8401482110006030c00f80250b9a0ecc2e5800109821804028805f0a4e09c40c3806100ca105403782bd119a0d8c1ae80b7107e28ba037c0190ef233dc07c806f06b220e41738ca101ce32fa037c4d90ef21af427d807f02d200640a8851310dd01962e586010ef234640328ea080c33ff40304065830e18042e583b30b9a084403286bd09f636ec1278ec3119a206c1ae883f1b1238d451781a30bb6212a032c01906ca093c7614061832e49cc11f8227019a0cf4566405f805208440c386011e2a19e46c387d680a3000c01480250b96000430084c1018633fc76f84151dc1000600c855d000600a401285cb0b9a007c7d080510d9a4a1c3ce80bf19060a14262894d020a07f400040258bde))) (q (ReplayFast.packedGroup 6 0x61c00d82c90cfa0cf44738fa7104a1e9400881730b8a3474392809b150200ec623846f033e10ec1ca859f1c9100460008009000a006400180071526004400d40138002002400280190006001c549801b11ce008c01c801500260d0c0b980118dca1642007c0010032000c003869f11ce159c03080b50022003c19a895500620b041b080150161003e0008003003202a454c8009000e461c54980c315c21642001c0010012001400f8a81099e007434f80190006009c04391871526061c4a0801b059219f4337833d11ce20c425481170eb60e548b0876b001e19148c686630cae19842d8843b153239248b88204803f00040148002803b0074001c001030e000c5498025024235141b840038002061c4a0801b0cde002400c800302e619f4002833d11ce15ac9198343065e0b540108371033a0ebc0b58a6a8007061c00d82c9003e31b4000801904f6002400281870036250400f80251526461c0018a810053009c73a9154804f000492040038592133c82381d10f961f3c7cc87b706a21ce416f8d8d241216cc1bc8ae9035201242908002804b000434f8019010e4904010c1870c7a006a00fc001030e04841b88d450002061c00e89410cde002400c8123024e006c002827b11c62a4c8c3801f0cfa1a8440988150e721dac3ec81a7246614f42c5834916f9007e00082c90cfa19bc00288e31526461c0f081e30fbe1a8440987690eca1dac8ff853b09aa03d407281f105dd007600092410002061c00c802722a9006e00083e1142d003e3b58f1b0bee3e9a004c1870002006c000801d00320cf447386270102007c004855b031a35bc42f80210472025c00740218ab60634693833d056a1e8427380128013007401085a300120b3c02b40098002009400c8021030e0cf4313801f0cde1f8c7cc85a3003a285c31e91ff02420dc41088009121a01d41ce8c1710c9007e0008019030e009c012866f0fc63e6400f9196804f00040548121015a0dc2012c00102e225040c38001248200748aa8019067a1a743ae819b004e0d7c54d869d08d6168c8b88024804f009c010402590ca139c3f983b115ba0454012402780020064473801d22aa49042d19171067a1a743ae861701022a4c2708e751c960dc4342803300e2258c05c82051b5a2b74012c0ff00c900860008a9a803f0f8400ec00100320cf44738a35003a2a0400f818706e2008430b924122aa0204225855910c62a4c270804d011a0d0c042860b043d0086000801d003e061c1b890c31469007e000801d150219b451a8171003e00640c387e310263e6483b8052803f000400c801d000e2a4c0b8855b150219b451a8a6b0956061c3f18f990042026c4678547072a2a6400f80010c4e20d454d402180320cf48e181ba803b000400c8a35018e285c4a4818701ae19bc54c88131cea490200cc001030e265400c804b1469006e16d8a988033000419b8019069a0c4c7788687153500660c38001142e00040968994802f00040b8400d80022a4c00280c31282207450b8187025e2a04063806b1329000e23380fc800300347d08001001a000c068800d002e000c4a1800d1a821a740008003175e3f1c08440178002003400c80c7002d006675b88031f560034001860112860844930805d003a00aa00bc001001a000c1678e0d066e47ec1a6830703ea4684188865300c60292000c00d0002002c33c800d00022db4020400f8ab6217c2a889b8801b000c006800f002e189c00c82110c0219e40c3868f10063eac06481df05c227ec6c381290152242a00cccab0051005e001800d001e00fc5938029030e084430080430191003e006803f0c02003c4c98928801f003c01f8003015229f449e8191151d003e00780690005003e0068679000618040078017015200b410888a91b0e077c0c340178c0200fc7e688031f5629f40068187032a47d449e400f801a00fc3008fcd1006006c30086690fbe009c0af8042801b0f8400b803f1d6e200c7d58003030e0064006817f0a46030c517800f248e24ca00cc0031d6e200c00b81871f5619a402a87df0c4e29644318a2511762b5484b821102420c4c00c86871946445c0ab83850b8208ec18640198042000a006c0031d6e200c00b81870c021e9c7d580190c4a46745038ad523460844028833d10c635840068021818a213c189814f01d500360068eb710061ed42d186871946017c1ca83851dca011200cc66900b5005e189803f1d6e200c001801902fe030c00b8021004a156c2a884e1005e02a401689b907be23e2017c669004e1f7a012c003007e00640bf80c3002e01ec75b88031f5619a401280d9005a0844112802e804b000c01f801902fe030c00b807b006e00942d283ad0216392201bc17f01863adc4018fab0cd2169c0488211044600be09d852300a9009600c8003007e05fc06180170042038c7b581530af6055c34492690619008601a80248033000c027801900f201ec023401985a600dc010802f006a1a7427487030031011e0278eb710063eac001866900de011c002803f1d6e202c3ec880321461ed4001866900aa2ebc2678679005a0244312859f023a1fec0c382cb145d013e01f8eb710061ed4001866900ee001403c807b008e01cc02a806d1dda04840278067042200b404880d91276213a033ceb710061ed477684cf10161f648518fab00ce) (q (ReplayFast.packedGroup 4 0x3e6402c4005800200240028007128200340018a350032002c540812f030d001e0c380010012001400c8007152605c40018a350cde1f8c3b18f99142e425c09080b2801b00040018a35030e0b2c3378019001e25040068a9300261f8c7cc801106e20b72009c001004e043c8aa40118002000c51a8009000a05dc00c81a5018e1cc450b80850b6d0036000800f000628d4004857d0019003e00081870cde030c0048019000e05c45499187095e2b9c8b085908007000400480050032000c0038a93230e003c53580110186129c2c84011802200d40094011800200640018007001e29ac00b8d1d1502004400491870336061c00d82c9063600144738015003e0d0c44582d70039007e80f86e6803b000486a888b13ba198446689051a66048406e8a98802f00040078a6b001200640018007230e006c00281730312005c00a8a80802f000400c800311ce04fc05780131a2500460008003001e29ac0048019000e461c00d800511ce1abc0898013002205cc00a8a81027e02bc68940158002061c26790470f961f841a8859f1536049459385f31532034c01e4011800200441a180190006003c357833d11ce222c0da85c50e4a277433186570bca416c1b38e691245004600080030d5e044c0098019000e2a4c0078a6b0956005c0048005230e) (ReplayFast.packedGroup 1 0x1f36000400280031501001600c800b0019000e0008019000a2a4c0098003146a001c4a0866d0fc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36924 : (runProg 6 (evenMask 217) (s36924,get4 s36924 0) p36924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h55 h56 h63 h64 h76 h80 h84 h90 h96 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z5482,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1826,Z6476,Z1826,Z1826⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7330,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4355 u53 53) u117 117),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1082,(R (R Z5784 u53 53) u117 117),Z1082,Z1082⟩,⟨Z1962,Z6702,Z1962,Z1962⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7586,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4954,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,Z6058,Z1379,Z1379⟩,⟨(R Z2186 u108 108),Z6854,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3376,(R Z7827 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z623,Z5275,Z623,Z623⟩,⟨(R u65 Z1689 65),(R Z6280 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z7011,Z2461,Z2461⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z5544,Z882,Z882⟩,⟨Z1847,(R Z6518 u108 108),Z1847,Z1847⟩,⟨(R u62 Z2790 62),(R Z7409 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z267,(R (R Z4500 u53 53) u117 117),Z267,Z267⟩,⟨Z1121,Z5898,Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z6762,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7625,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z440,(R Z5007 u51 51),Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),Z6118,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2253,(R Z6886 u80 80),Z2253,Z2253⟩,Z3425⟩,⟨⟨Z657,(R (R (R Z5336 u53 53) u90 90) u117 117),Z657,Z657⟩,⟨Z1734,(R Z6330 u80 80),Z1734,Z1734⟩,⟨(R (R Z2530 u51 51) u53 53),(R (R Z7078 u80 80) u108 108),(R (R Z2530 u51 51) u53 53),(R (R Z2530 u51 51) u53 53)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z5668 u53 53) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1894 u39 39) u53 53),Z6576,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨(R u57 Z2946 57),Z7492,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4635 u53 53) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1210 96),Z5980,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2077 u120 120),Z6793,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 (R u55 Z3228 55) 63),Z7716,(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5052 u53 53) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1546 126),Z6162,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2323,Z6919,Z2323,Z2323⟩,Z3472⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,Z6368,Z1755,Z1755⟩,⟨Z2589,(R Z7178 u28 28),Z2589,Z2589⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4299 u53 53) u90 90) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1044 u23 23),(R (R Z5734 u53 53) u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1931,Z6636,Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z7518 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4704 u51 51),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6016 u108 108),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6816,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3326,(R (R Z7764 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5231 u53 53) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 Z1641 96),Z6216,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u126 Z2390 126),Z6956,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3568⟩,⟨⟨Z762,Z5444,Z762,Z762⟩,⟨Z1794,Z6420,Z1794,Z1794⟩,⟨Z2649,Z7263,Z2649,Z2649⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5488,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,(R Z6494 u28 28),Z1830,Z1830⟩,⟨Z2695,(R Z7349 u108 108),Z2695,Z2695⟩⟩,⟨⟨Z194,Z4392,Z194,Z194⟩,⟨Z1095,(R (R Z5833 u53 53) u117 117),Z1095,Z1095⟩,⟨Z1968,Z6718,Z1968,Z1968⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7591 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4961 u51 51),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z6072,Z1389,Z1389⟩,⟨(R u107 Z2228 107),(R Z6859 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3384,(R Z7844 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z631,Z5292,Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z6300 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7029,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5560,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1854,(R Z6536 u28 28),Z1854,Z1854⟩,⟨(R u126 Z2818 126),(R Z7436 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z271,Z4524,Z271,Z271⟩,⟨Z1126,Z5956,Z1126,Z1126⟩,⟨(R u56 Z2042 56),(R Z6769 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3199 126),Z7641,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z459,Z5019,Z459,Z459⟩,⟨Z1487,Z6126,Z1487,Z1487⟩,⟨(R (R Z2264 u12 12) u43 43),Z6890,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3441⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5357 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1739,(R Z6338 u80 80),Z1739,Z1739⟩,⟨(R u121 Z2547 121),Z7102,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4240 u53 53) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z971 20),(R (R Z5689 u53 53) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1899,Z6592,Z1899,Z1899⟩,⟨(R u121 Z2950 121),(R Z7502 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4657 u53 53) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R Z5990 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u120 120),Z6797,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7739 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5198 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u63 Z1572 63),Z6178,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2336,Z6923,Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,Z6380,Z1759,Z1759⟩,⟨Z2598,Z7186,Z2598,Z2598⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4322,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,(R (R (R Z5743 u51 51) u53 53) u117 117),Z1050,Z1050⟩,⟨(R Z1945 u46 46),Z6646,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7541,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4921 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1360,Z6030,Z1360,Z1360⟩,⟨(R u121 Z2128 121),Z6827,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,Z7798,Z3335,Z3335⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R (R Z5254 u53 53) u117 117),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R u96 Z1654 96),Z6228,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,Z6969,Z2401,Z2401⟩,Z3574⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z5454,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1803,Z6428,Z1803,Z1803⟩,⟨(R Z2661 u119 119),(R Z7294 u80 80),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5495 u53 53) u117 117),Z864,Z864⟩,⟨Z1834,Z6502,Z1834,Z1834⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7356 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4407 u53 53) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R Z5845 u51 51),Z1106,Z1106⟩,⟨Z1974,Z6729,Z1974,Z1974⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7595 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4968,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,Z6092,Z1393,Z1393⟩,⟨(R u107 Z2234 107),Z6867,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3390⟩,⟨⟨Z646,Z5301,Z646,Z646⟩,⟨(R u65 Z1704 65),(R (R Z6310 u28 28) u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,Z7055,Z2488,Z2488⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5573 u53 53) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1863,(R Z6548 u28 28),Z1863,Z1863⟩,⟨(R u56 (R u55 Z2885 55) 56),(R (R Z7451 u28 28) u80 80),(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩⟩,⟨⟨Z291,(R (R Z4540 u53 53) u117 117),Z291,Z291⟩,⟨(R u71 Z1161 71),Z5964,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u39 39),(R Z6775 u108 108),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u126 Z3203 126),(R (R Z7693 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z464 u12 12),Z5036,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1497,Z6136,Z1497,Z1497⟩,⟨(R Z2268 u12 12),Z6894,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3451⟩,⟨⟨(R Z699 u80 80),(R Z5366 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1744,Z6350,Z1744,Z1744⟩,⟨Z2566,(R Z7135 u28 28),Z2566,Z2566⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4272 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z977 20),(R (R (R Z5698 u51 51) u53 53) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1920 u117 117),Z6610,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2954 121),Z7506,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4666,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z6000,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2091 57),(R Z6802 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3318,(R Z7746 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5206 u90 90),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u96 Z1582 96),Z6188,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2345,(R Z6937 u80 80),Z2345,Z2345⟩,Z3521⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5408 u51 51) u53 53) u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z6394,Z1763,Z1763⟩,⟨Z2608,(R Z7211 u108 108),Z2608,Z2608⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4332,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z5768,Z1070,Z1070⟩,⟨Z1951,Z6668,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7550,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4929,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,Z6040,Z1369,Z1369⟩,⟨(R Z2159 u46 46),Z6832,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,(R Z7804 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z5262,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z6244,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u107 Z2428 107),(R Z6988 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3591⟩,⟨⟨(R u1 Z814 1),(R (R Z5460 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z6440,Z1818,Z1818⟩,⟨(R Z2665 u119 119),(R (R Z7303 u80 80) u108 108),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z877 20),Z5522,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1838,Z6510,Z1838,Z1838⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7381,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4474,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5858 u53 53) u117 117),Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z6753,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3121 u108 108),Z7613,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z427 65),Z4995,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6108,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6876,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3417⟩,⟨⟨Z651,(R Z5320 u90 90),Z651,Z651⟩,⟨Z1723,(R Z6320 u80 80),Z1723,Z1723⟩,⟨(R Z2504 u80 80),(R Z7064 u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4100,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,(R (R Z5659 u53 53) u117 117),Z956,Z956⟩,⟨(R Z1869 u108 108),(R (R Z6556 u28 28) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2939 57),(R Z7486 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R (R Z4575 u53 53) u117 117),Z295,Z295⟩,⟨(R u71 Z1172 71),(R Z5972 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2067,(R Z6782 u80 80),Z2067,Z2067⟩,⟨(R u126 Z3207 126),Z7707,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5043 u53 53) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1535 126),Z6146,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6898,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3458⟩,⟨⟨Z703,(R Z5376 u90 90),Z703,Z703⟩,⟨Z1751,Z6360,Z1751,Z1751⟩,⟨Z2582,Z7158,Z2582,Z2582⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4288 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z986 20),(R (R Z5713 u53 53) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1924,Z6622,Z1924,Z1924⟩,⟨(R u121 Z2958 121),Z7513,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4688,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1282 u90 90),Z6008,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6808 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3322,(R Z7754 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z531,Z5215,Z531,Z531⟩,⟨(R u96 Z1633 96),Z6200,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u126 Z2382 126),(R Z6949 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3531⟩,⟨⟨(R u71 Z748 71),(R Z5426 u51 51),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1788 u39 39) u51 51),(R Z6410 u28 28),(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,⟨Z2642,(R Z7244 u108 108),Z2642,Z2642⟩,Z3757⟩⟩,⟨⟨⟨Z141,(R Z4350 u51 51),Z141,Z141⟩,⟨(R Z1075 u117 117),(R (R Z5775 u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1956,Z6682,Z1956,Z1956⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7576,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4940 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1374,Z6048,Z1374,Z1374⟩,⟨Z2171,(R Z6841 u28 28),Z2171,Z2171⟩,⟨Z3359,(R Z7813 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z615,Z5269,Z615,Z615⟩,⟨(R u1 Z1669 1),Z6260,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u107 Z2440 107),(R Z6995 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3611⟩,⟨⟨(R u1 Z828 1),(R Z5468 u51 51),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1822,Z6460,Z1822,Z1822⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7316 u108 108),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z5483 u51 51),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R Z6480 u108 108),Z1827,Z1827⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7332,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4356 u53 53) u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1083,(R (R Z5819 u53 53) u117 117),Z1083,Z1083⟩,⟨Z1963,Z6713,Z1963,Z1963⟩,⟨(R u121 Z3048 121),(R Z7588 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4955,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,Z6060,Z1381,Z1381⟩,⟨Z2187,Z6856,Z2187,Z2187⟩,⟨Z3378,(R Z7828 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z625,Z5285,Z625,Z625⟩,⟨(R u65 Z1692 65),Z6284,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,(R Z7012 u108 108),Z2463,Z2463⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z5545,Z897,Z897⟩,⟨Z1848,Z6524,Z1848,Z1848⟩,⟨(R u62 Z2792 62),(R Z7412 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z268,Z4506,Z268,Z268⟩,⟨Z1123,Z5910,Z1123,Z1123⟩,⟨(R Z2024 u119 119),Z6765,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u126 Z3195 126),(R Z7628 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z446,(R (R Z5008 u53 53) u117 117),Z446,Z446⟩,⟨(R (R Z1472 u30 30) u61 61),Z6120,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2254,Z6887,Z2254,Z2254⟩,Z3427⟩,⟨⟨Z663,(R Z5352 u90 90),Z663,Z663⟩,⟨Z1735,(R Z6332 u80 80),Z1735,Z1735⟩,⟨(R u121 Z2535 121),(R Z7080 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4194,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z5670,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1895 u39 39) u53 53),Z6580,(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,⟨(R u57 Z2947 57),Z7494,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4636 u53 53) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u96 Z1222 96),Z5984,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2078,Z6794,Z2078,Z2078⟩,⟨(R u63 (R u55 Z3229 55) 63),Z7725,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨Z493,(R Z5193 u90 90),Z493,Z493⟩,⟨Z1553,Z6164,Z1553,Z1553⟩,⟨Z2325,Z6920,Z2325,Z2325⟩,Z3475⟩,⟨⟨(R u7 Z713 7),(R Z5395 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,Z6370,Z1756,Z1756⟩,⟨Z2590,Z7179,Z2590,Z2590⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4300 u53 53) u90 90) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1046 u23 23) u53 53),Z5736,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨Z1934,(R Z6638 u108 108),Z1934,Z1934⟩,⟨(R u121 Z2963 121),Z7520,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4713 u53 53) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,Z6020,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6818,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3328,(R Z7766 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z580 76),Z5247,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u96 Z1643 96),(R Z6220 u108 108),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u126 Z2391 126),Z6957,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3569⟩,⟨⟨Z773,Z5447,Z773,Z773⟩,⟨(R u107 Z1796 107),Z6422,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2655,Z7270,Z2655,Z2655⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z5489 u51 51),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,(R Z6496 u28 28),Z1831,Z1831⟩,⟨Z2700,Z7351,Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4402 u51 51),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5839 u53 53) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1971,Z6719,Z1971,Z1971⟩,⟨Z3071,(R Z7592 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4962 u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z6076,Z1390,Z1390⟩,⟨(R u107 Z2230 107),Z6861,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3385,Z7846,Z3385,Z3385⟩⟩,⟨⟨Z632,(R (R Z5294 u53 53) u117 117),Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z6304 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7032 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3907,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z5561 u51 51),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1856,(R Z6538 u28 28),Z1856,Z1856⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7442 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z287,Z4528,Z287,Z287⟩,⟨Z1127,Z5958,Z1127,Z1127⟩,⟨(R u56 Z2044 56),Z6770,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3200 126),(R (R Z7648 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z460,Z5029,Z460,Z460⟩,⟨Z1490,Z6128,Z1490,Z1490⟩,⟨(R (R Z2265 u12 12) u43 43),(R Z6891 u28 28),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,Z3443⟩,⟨⟨Z683,(R (R (R Z5359 u53 53) u90 90) u117 117),Z683,Z683⟩,⟨Z1740,(R Z6340 u80 80),Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z7126,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4256 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z973 20),Z5691,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1902,Z6596,Z1902,Z1902⟩,⟨(R u121 Z2951 121),Z7503,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4658 u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R Z5992 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u120 120),Z6798,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7742 u28 28),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5200 u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1574 u23 23) u32 32),Z6180,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2339,(R Z6928 u108 108),Z2339,Z2339⟩,Z3512⟩,⟨⟨(R u7 Z720 7),(R Z5401 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,Z6382,Z1760,Z1760⟩,⟨Z2602,Z7203,Z2602,Z2602⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4324,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R (R Z5748 u53 53) u117 117),Z1051,Z1051⟩,⟨(R Z1948 u46 46),Z6656,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7544,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4925,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),Z6032,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,(R Z6829 u28 28),Z2136,Z2136⟩,⟨Z3337,(R Z7799 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z5256,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z6234 u80 80),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u63 Z2404 63),(R Z6972 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3575⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5456,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u107 Z1805 107),Z6430,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2662 u119 119),(R Z7295 u80 80),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z866 20),Z5497,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1835,Z6504,Z1835,Z1835⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7358 u28 28) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4408 u53 53) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z5848 u53 53) u117 117),Z1108,Z1108⟩,⟨Z1975,Z6748,Z1975,Z1975⟩,⟨(R (R Z3097 u28 28) u64 64),Z7603,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4973,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6094,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u107 Z2235 107),(R Z6870 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3412⟩,⟨⟨Z647,(R (R (R Z5303 u51 51) u53 53) u117 117),Z647,Z647⟩,⟨Z1706,(R (R Z6312 u28 28) u80 80),Z1706,Z1706⟩,⟨(R Z2501 u108 108),Z7056,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R (R Z5577 u51 51) u53 53) u117 117),Z917,Z917⟩,⟨(R Z1865 u108 108),(R Z6550 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u55 Z2888 55) 56),(R Z7466 u80 80),(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩⟩,⟨⟨Z292,Z4546,Z292,Z292⟩,⟨(R u71 Z1163 71),Z5966,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,Z6777,Z2057,Z2057⟩,⟨(R u126 Z3204 126),(R Z7695 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5037 u51 51),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1498,Z6138,Z1498,Z1498⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,Z3452⟩,⟨⟨(R Z700 u80 80),(R Z5367 u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1746,Z6352,Z1746,Z1746⟩,⟨Z2567,Z7147,Z2567,Z2567⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4276 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z980 20),(R (R Z5703 u53 53) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1921 u117 117),(R Z6614 u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2955 121),(R Z7508 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4674 u51 51),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z6002,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2093 57),Z6804,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3319,(R Z7749 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z525 76),Z5210,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u96 Z1584 96),Z6190,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2346,(R Z6938 u80 80),Z2346,Z2346⟩,Z3524⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1764,Z6404,Z1764,Z1764⟩,⟨Z2610,(R Z7217 u28 28),Z2610,Z2610⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4340,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5769 u51 51),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1953,(R Z6674 u108 108),Z1953,Z1953⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7557 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4931,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,(R Z6042 u80 80),Z1370,Z1370⟩,⟨(R Z2161 u46 46),Z6833,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,(R Z7808 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z599,(R Z5263 u51 51),Z599,Z599⟩,⟨Z1659,Z6248,Z1659,Z1659⟩,⟨(R u107 Z2432 107),Z6990,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3593⟩,⟨⟨(R u1 Z817 1),Z5465,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z6442,Z1819,Z1819⟩,⟨Z2666,Z7308,Z2666,Z2666⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z878 20),Z5525,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1839,Z6512,Z1839,Z1839⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7393 u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z247,Z4485,Z247,Z247⟩,⟨Z1115,(R (R (R Z5864 u51 51) u53 53) u117 117),Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z6755,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3123 u108 108),(R Z7614 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z430 65),Z4996,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z6112 u80 80),Z1447,Z1447⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6879 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3420⟩,⟨⟨Z652,(R Z5321 u90 90),Z652,Z652⟩,⟨Z1724,(R Z6322 u80 80),Z1724,Z1724⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z7070 u80 80),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4105 u53 53) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,Z5661,Z958,Z958⟩,⟨Z1871,(R Z6560 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7489,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R (R Z4576 u53 53) u117 117),Z296,Z296⟩,⟨(R Z1177 u119 119),Z5974,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2069,(R Z6785 u80 80),Z2069,Z2069⟩,⟨(R u126 Z3208 126),(R Z7708 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z479 76),Z5045,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1536 126),Z6148,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6899,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5378 u53 53) u90 90) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1752,(R Z6362 u28 28),Z1752,Z1752⟩,⟨Z2584,Z7165,Z2584,Z2584⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4294 u51 51) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z989 20),Z5715,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1925,Z6624,Z1925,Z1925⟩,⟨(R u121 Z2959 121),Z7515,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4695 u51 51) u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6010,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2115 121),Z6810,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,(R Z7757 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u107 Z535 107),Z5216,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u96 Z1634 96),Z6204,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u126 Z2384 126),Z6953,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3563⟩,⟨⟨(R u71 Z749 71),(R (R Z5427 u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1790 u39 39) u43 43) u51 51),(R Z6412 u28 28),(R (R (R Z1790 u39 39) u43 43) u51 51),(R (R (R Z1790 u39 39) u43 43) u51 51)⟩,⟨Z2643,Z7246,Z2643,Z2643⟩,Z3759⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4352 u51 51),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1076,Z5777,Z1076,Z1076⟩,⟨Z1957,(R Z6690 u108 108),Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z7578 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4946 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,Z6050,Z1375,Z1375⟩,⟨Z2180,(R Z6843 u28 28),Z2180,Z2180⟩,⟨Z3372,(R Z7823 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z618,Z5270,Z618,Z618⟩,⟨(R u1 Z1672 1),Z6264,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2451 u127 127),(R Z6996 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3613⟩,⟨⟨(R u1 Z830 1),(R (R Z5469 u53 53) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1823,Z6464,Z1823,Z1823⟩,⟨Z2680,(R Z7322 u28 28),Z2680,Z2680⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5484 u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,Z6484,Z1828,Z1828⟩,⟨(R u20 Z2686 20),(R Z7333 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u76 Z185 76),Z4362,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1086,(R (R Z5824 u53 53) u117 117),Z1086,Z1086⟩,⟨Z1965,(R Z6716 u80 80),Z1965,Z1965⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7589 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4959,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,(R Z6064 u28 28),Z1384,Z1384⟩,⟨(R Z2188 u108 108),Z6857,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3380,(R Z7838 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z628,Z5286,Z628,Z628⟩,⟨(R u65 Z1694 65),(R Z6294 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z7014,Z2472,Z2472⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,(R (R Z5547 u53 53) u117 117),Z909,Z909⟩,⟨Z1850,Z6526,Z1850,Z1850⟩,⟨(R u126 Z2815 126),(R (R Z7413 u28 28) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z269,Z4508,Z269,Z269⟩,⟨Z1124,Z5918,Z1124,Z1124⟩,⟨Z2030,Z6767,Z2030,Z2030⟩,⟨(R u126 Z3197 126),Z7636,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z450,Z5015,Z450,Z450⟩,⟨Z1484,Z6122,Z1484,Z1484⟩,⟨Z2256,Z6888,Z2256,Z2256⟩,Z3428⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5353 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1736,(R (R Z6334 u80 80) u108 108),Z1736,Z1736⟩,⟨(R u121 Z2541 121),Z7090,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4238 u53 53) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R (R Z5683 u53 53) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1897 u39 39) u53 53),Z6584,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7497 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),Z4650,(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5986,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),Z6795,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u55 Z3231 55) 63),(R Z7728 u108 108),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5196 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 Z1566 63),Z6172,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2330,Z6921,Z2330,Z2330⟩,Z3501⟩,⟨⟨(R u7 Z714 7),(R Z5397 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,Z6374,Z1757,Z1757⟩,⟨Z2592,Z7181,Z2592,Z2592⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4306 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1047 u23 23) u53 53),(R (R Z5739 u53 53) u117 117),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨Z1937,(R Z6640 u108 108),Z1937,Z1937⟩,⟨(R u121 Z2964 121),(R Z7529 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z334,(R (R Z4715 u53 53) u117 117),Z334,Z334⟩,⟨Z1353,Z6022,Z1353,Z1353⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6822,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3331,Z7780,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z586 76),Z5248,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 Z1650 96),Z6224,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u126 Z2393 126),Z6960,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3570⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5450 u53 53) u117 117),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1797,Z6424,Z1797,Z1797⟩,⟨Z2659,Z7276,Z2659,Z2659⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R (R Z5490 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,Z6498,Z1832,Z1832⟩,⟨Z2706,(R Z7353 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4405 u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5841,Z1103,Z1103⟩,⟨Z1972,Z6720,Z1972,Z1972⟩,⟨(R Z3092 u64 64),(R (R Z7593 u28 28) u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4964,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,Z6080,Z1391,Z1391⟩,⟨(R u107 Z2232 107),Z6864,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3386,(R Z7849 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z635,Z5296,Z635,Z635⟩,⟨(R u65 Z1701 65),(R Z6306 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7037,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4060 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5562 u53 53) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1857,(R Z6542 u28 28),Z1857,Z1857⟩,⟨(R u56 (R u55 Z2881 55) 56),(R (R Z7444 u28 28) u80 80),(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩⟩,⟨⟨Z288,(R Z4534 u51 51),Z288,Z288⟩,⟨Z1128,Z5960,Z1128,Z1128⟩,⟨(R u56 Z2046 56),Z6772,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3201 126),(R Z7650 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z461 u12 12),Z5030,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1495,(R Z6130 u28 28),Z1495,Z1495⟩,⟨(R (R Z2266 u12 12) u43 43),Z6892,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3445⟩,⟨⟨Z684,(R Z5361 u90 90),Z684,Z684⟩,⟨Z1741,(R Z6342 u80 80),Z1741,Z1741⟩,⟨(R Z2556 u117 117),(R Z7132 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4260 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z974 20),(R (R Z5694 u53 53) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1908,Z6602,Z1908,Z1908⟩,⟨(R u121 Z2952 121),Z7504,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4659 u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z5996,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6799,Z2083,Z2083⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7743 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z5201 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1580 96),Z6182,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2342,(R Z6934 u80 80),Z2342,Z2342⟩,Z3517⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5404 u53 53) u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,(R Z6386 u108 108),Z1761,Z1761⟩,⟨Z2605,Z7204,Z2605,Z2605⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4326,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z5762,Z1054,Z1054⟩,⟨(R Z1949 u46 46),(R Z6660 u108 108),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7547,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4926,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),Z6036,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2151,Z6830,Z2151,Z2151⟩,⟨Z3339,Z7800,Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5260,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R Z6236 u80 80),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u63 Z2417 63),(R Z6978 u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3579⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5457,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u107 Z1808 107),Z6432,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2663,(R (R Z7297 u28 28) u80 80),Z2663,Z2663⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z868 20),(R (R (R Z5499 u51 51) u53 53) u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1836,Z6506,Z1836,Z1836⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7360 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4469,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R (R (R Z5853 u51 51) u53 53) u117 117),Z1109,Z1109⟩,⟨Z1976,Z6750,Z1976,Z1976⟩,⟨(R Z3118 u108 108),Z7605,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4975 u53 53) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1427 96),Z6102,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6872,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3413⟩,⟨⟨Z649,(R (R Z5308 u53 53) u117 117),Z649,Z649⟩,⟨Z1712,(R Z6316 u80 80),Z1712,Z1712⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7058 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z919 20),(R (R Z5582 u53 53) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1866 u108 108),(R Z6552 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2897 56),(R Z7481 u80 80),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z293,Z4562,Z293,Z293⟩,⟨(R u71 Z1167 71),Z5968,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,(R Z6779 u80 80),Z2058,Z2058⟩,⟨(R u126 Z3205 126),Z7703,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5038 u53 53) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1499,Z6140,Z1499,Z1499⟩,⟨Z2310,Z6896,Z2310,Z2310⟩,Z3454⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5369 u53 53) u90 90) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1749,Z6356,Z1749,Z1749⟩,⟨Z2576,Z7150,Z2576,Z2576⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4284 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z982 20),Z5709,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1922 u117 117),(R Z6616 u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2956 121),Z7510,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4679 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z6004,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z6806,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3320,(R (R Z7750 u28 28) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5212,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u96 Z1585 96),Z6192,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2377 126),(R (R Z6942 u80 80) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3525⟩,⟨⟨(R u71 Z745 71),Z5421,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,⟨Z2611,Z7218,Z2611,Z2611⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4342,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z5770 u53 53) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1954,Z6678,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7558,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4933 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1372,(R Z6044 u80 80),Z1372,Z1372⟩,⟨(R Z2162 u46 46),(R Z6835 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3353,Z7810,Z3353,Z3353⟩⟩,⟨⟨Z606,(R (R Z5264 u53 53) u117 117),Z606,Z606⟩,⟨(R u1 Z1663 1),Z6252,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2434 107),(R Z6992 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3596⟩,⟨⟨(R u1 Z821 1),Z5466,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1820,Z6452,Z1820,Z1820⟩,⟨(R u56 Z2677 56),Z7309,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z879 20),(R (R Z5528 u53 53) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1844,Z6514,Z1844,Z1844⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7403 u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z263,Z4487,Z263,Z263⟩,⟨Z1118,Z5878,Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z6757,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7616,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4998 u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z6114,Z1461,Z1461⟩,⟨(R (R u107 Z2240 107) u108 108),Z6884,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3422⟩,⟨⟨Z653,(R (R Z5322 u51 51) u90 90),Z653,Z653⟩,⟨Z1726,(R Z6324 u80 80),Z1726,Z1726⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z7072 u28 28) u80 80),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3665⟩⟩,⟨⟨⟨Z35,(R (R Z4107 u53 53) u117 117),Z35,Z35⟩,⟨Z961,Z5665,Z961,Z961⟩,⟨Z1876,(R Z6562 u28 28),Z1876,Z1876⟩,⟨(R u57 Z2941 57),Z7490,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,Z4582,Z297,Z297⟩,⟨Z1182,Z5976,Z1182,Z1182⟩,⟨Z2071,(R (R Z6789 u80 80) u108 108),Z2071,Z2071⟩,⟨(R u126 Z3209 126),Z7710,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5047 u51 51) u53 53) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6156 u108 108),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6901,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3470⟩,⟨⟨Z705,(R Z5380 u90 90),Z705,Z705⟩,⟨Z1753,(R Z6364 u28 28),Z1753,Z1753⟩,⟨Z2585,(R Z7168 u108 108),Z2585,Z2585⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4297 u53 53) u90 90) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5728 u53 53) u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1927,Z6632,Z1927,Z1927⟩,⟨(R u121 Z2960 121),Z7516,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4696 u51 51) u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6012,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2117 121),Z6811,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3324,(R (R Z7759 u28 28) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z5218 u53 53) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u96 Z1637 96),Z6208,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 Z2386 126),Z6954,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3564⟩,⟨⟨(R u71 Z751 71),Z5429,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1791 u39 39) u43 43) u51 51),Z6416,(R (R (R Z1791 u39 39) u43 43) u51 51),(R (R (R Z1791 u39 39) u43 43) u51 51)⟩,⟨Z2647,(R (R Z7253 u28 28) u108 108),Z2647,Z2647⟩,Z3760⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4353 u53 53) u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1077,(R (R (R Z5779 u51 51) u53 53) u117 117),Z1077,Z1077⟩,⟨Z1960,(R Z6692 u108 108),Z1960,Z1960⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7581,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,Z6052,Z1376,Z1376⟩,⟨(R Z2183 u108 108),(R (R Z6844 u28 28) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3373,Z7824,Z3373,Z3373⟩⟩,⟨⟨Z620,Z5271,Z620,Z620⟩,⟨(R u1 Z1677 1),Z6272,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2454,(R Z6999 u28 28),Z2454,Z2454⟩,Z3620⟩,⟨⟨(R u65 Z840 65),Z5471,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1824,Z6468,Z1824,Z1824⟩,⟨(R u20 Z2681 20),Z7325,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5486,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,Z6488,Z1829,Z1829⟩,⟨Z2694,Z7346,Z2694,Z2694⟩⟩,⟨⟨(R Z190 u84 84),Z4364,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1088,(R (R (R Z5828 u51 51) u53 53) u117 117),Z1088,Z1088⟩,⟨Z1966,Z6717,Z1966,Z1966⟩,⟨(R u121 Z3059 121),(R Z7590 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,Z4960,Z387,Z387⟩,⟨Z1388,Z6068,Z1388,Z1388⟩,⟨(R u107 Z2226 107),Z6858,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3382,(R Z7843 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z629,(R (R Z5288 u53 53) u117 117),Z629,Z629⟩,⟨(R u65 Z1695 65),(R Z6296 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7020,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5549,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1851,Z6528,Z1851,Z1851⟩,⟨(R u126 Z2816 126),(R Z7421 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,Z4516,Z270,Z270⟩,⟨Z1125,Z5942,Z1125,Z1125⟩,⟨Z2041,Z6768,Z2041,Z2041⟩,⟨(R u126 Z3198 126),(R Z7639 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z457,(R (R Z5017 u53 53) u117 117),Z457,Z457⟩,⟨Z1485,Z6124,Z1485,Z1485⟩,⟨Z2259,Z6889,Z2259,Z2259⟩,Z3430⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5356 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1738,(R (R Z6336 u80 80) u108 108),Z1738,Z1738⟩,⟨(R u121 Z2542 121),(R Z7097 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4239 u53 53) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5685,Z969,Z969⟩,⟨Z1898,(R Z6588 u108 108),Z1898,Z1898⟩,⟨(R u121 Z2949 121),Z7499,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4654 u51 51),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,Z5988,Z1235,Z1235⟩,⟨(R Z2080 u120 120),(R Z6796 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7737 u28 28) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5197 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u63 Z1569 63),(R Z6176 u80 80),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2334,(R Z6922 u28 28),Z2334,Z2334⟩,Z3503⟩,⟨⟨(R u7 Z716 7),(R (R Z5398 u51 51) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z6376,Z1758,Z1758⟩,⟨Z2596,(R Z7184 u108 108),Z2596,Z2596⟩,Z3733⟩⟩,⟨⟨⟨Z88,Z4316,Z88,Z88⟩,⟨(R (R Z1049 u23 23) u53 53),Z5741,(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z1943,Z6644,Z1943,Z1943⟩,⟨Z2965,Z7539,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4716 u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z6024,Z1358,Z1358⟩,⟨(R u121 Z2126 121),(R Z6825 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,(R Z7792 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5251,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z6226,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u126 Z2394 126),(R Z6961 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3572⟩,⟨⟨(R Z780 u12 12),Z5452,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u107 Z1799 107),Z6426,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2660 u119 119),(R Z7288 u108 108),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z5492,Z859,Z859⟩,⟨Z1833,Z6500,Z1833,Z1833⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7355 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4406 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R (R Z5843 u51 51) u53 53) u117 117),Z1105,Z1105⟩,⟨Z1973,(R Z6727 u108 108),Z1973,Z1973⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7594 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4967,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,Z6084,Z1392,Z1392⟩,⟨(R u107 Z2233 107),(R Z6865 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3388⟩,⟨⟨Z644,(R (R Z5299 u53 53) u117 117),Z644,Z644⟩,⟨(R u65 Z1703 65),(R Z6308 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,Z7051,Z2482,Z2482⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R Z5568 u53 53) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1860,(R Z6544 u28 28),Z1860,Z1860⟩,⟨(R u56 (R u55 Z2884 55) 56),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩⟩,⟨⟨Z290,(R (R Z4539 u53 53) u117 117),Z290,Z290⟩,⟨(R u71 Z1158 71),Z5962,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2047 56),Z6773,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3202 126),Z7679,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5032 u53 53) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1496,(R Z6132 u28 28),Z1496,Z1496⟩,⟨(R (R Z2267 u12 12) u43 43),Z6893,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3446⟩,⟨⟨Z696,(R Z5365 u90 90),Z696,Z696⟩,⟨Z1743,(R Z6344 u80 80),Z1743,Z1743⟩,⟨Z2560,(R (R Z7133 u28 28) u108 108),Z2560,Z2560⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4266 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z976 20),Z5696,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1919,Z6604,Z1919,Z1919⟩,⟨(R u121 Z2953 121),Z7505,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4660 u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z5998,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z6800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R (R Z7744 u28 28) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5204 u53 53) u90 90) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u96 Z1581 96),Z6184,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2344,(R (R Z6936 u28 28) u80 80),Z2344,Z2344⟩,Z3519⟩,⟨⟨(R u7 Z723 7),(R Z5406 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,Z6392,Z1762,Z1762⟩,⟨Z2607,Z7208,Z2607,Z2607⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R (R Z5764 u53 53) u117 117),Z1060,Z1060⟩,⟨(R Z1950 u46 46),Z6664,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7548 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4927,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),Z6038,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2157 u46 46),Z6831,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,Z7801,Z3341,Z3341⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z5261,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z6240,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R (R Z2423 u39 39) u43 43),Z6980,(R (R Z2423 u39 39) u43 43),(R (R Z2423 u39 39) u43 43)⟩,Z3589⟩,⟨⟨Z811,Z5458,Z811,Z811⟩,⟨Z1814,(R Z6434 u108 108),Z1814,Z1814⟩,⟨(R Z2664 u119 119),(R Z7298 u80 80),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z875 20),(R (R Z5504 u53 53) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1837,Z6508,Z1837,Z1837⟩,⟨Z2772,(R Z7379 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4473,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1113,(R Z5855 u51 51),Z1113,Z1113⟩,⟨(R u71 Z2007 71),Z6751,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3120 u108 108),(R Z7608 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z424 65),Z4992,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1430 76),Z6104,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6874 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3415⟩,⟨⟨Z650,(R Z5313 u90 90),Z650,Z650⟩,⟨Z1715,(R Z6318 u80 80),Z1715,Z1715⟩,⟨(R (R Z2503 u80 80) u108 108),Z7059,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z943 u23 23) u51 51),Z5653,(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨(R Z1868 u108 108),(R (R Z6554 u28 28) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z7484 u80 80) u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z294,(R Z4570 u51 51),Z294,Z294⟩,⟨(R u71 Z1169 71),(R Z5970 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,(R Z6780 u80 80),Z2061,Z2061⟩,⟨(R u126 Z3206 126),Z7705,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z473,Z5040,Z473,Z473⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6144,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2313,(R Z6897 u108 108),Z2313,Z2313⟩,Z3456⟩,⟨⟨(R Z702 u80 80),(R Z5375 u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1750,Z6358,Z1750,Z1750⟩,⟨Z2581,Z7153,Z2581,Z2581⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4286 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z983 20),Z5710,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1923 u117 117),Z6620,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2957 121),(R Z7512 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4686,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z6006,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),Z6807,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,(R Z7752 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5214,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1605 u127 127),(R Z6196 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2380 126),(R Z6944 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3528⟩,⟨⟨(R u71 Z746 71),Z5425,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1787 u39 39) u43 43),Z6408,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨Z2612,Z7241,Z2612,Z2612⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4344,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u117 117),Z5772,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1955,Z6680,Z1955,Z1955⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),Z4935,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1373,Z6046,Z1373,Z1373⟩,⟨Z2167,Z6837,Z2167,Z2167⟩,⟨Z3355,(R Z7812 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z609,Z5266,Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z6256 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2438 107),(R Z6993 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3610⟩,⟨⟨(R u1 Z823 1),Z5467,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R Z6456 u28 28),Z1821,Z1821⟩,⟨(R u56 Z2678 56),Z7313,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z881,(R (R Z5538 u53 53) u117 117),Z881,Z881⟩,⟨Z1845,Z6516,Z1845,Z1845⟩,⟨(R u62 Z2789 62),(R Z7408 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z266,(R Z4494 u51 51),Z266,Z266⟩,⟨Z1119,Z5890,Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z6760 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7623 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z436,Z5000,Z436,Z436⟩,⟨Z1464,Z6116,Z1464,Z1464⟩,⟨(R u107 Z2241 107),Z6885,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3424⟩,⟨⟨Z654,(R (R (R Z5323 u53 53) u90 90) u117 117),Z654,Z654⟩,⟨Z1729,(R Z6328 u80 80),Z1729,Z1729⟩,⟨Z2507,(R Z7073 u80 80),Z2507,Z2507⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4108 u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z5666,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1893 u39 39),Z6572,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u57 Z2945 57),(R Z7491 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,(R (R Z4633 u53 53) u117 117),Z298,Z298⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5978,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2074,(R Z6791 u80 80),Z2074,Z2074⟩,⟨(R u126 Z3210 126),(R Z7714 u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z484,(R Z5049 u51 51),Z484,Z484⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6160,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6918,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R u7 Z707 7),(R Z5391 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,Z6366,Z1754,Z1754⟩,⟨Z2586,(R Z7173 u80 80),Z2586,Z2586⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4298 u53 53) u90 90) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5732,Z1023,Z1023⟩,⟨Z1928,Z6634,Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z7517,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4702 u51 51),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1312 u28 28),(R Z6014 u108 108),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2119 121),(R Z6814 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,(R Z7761 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z574 76),Z5229,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 Z1639 96),Z6212,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u126 Z2388 126),(R Z6955 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3566⟩,⟨⟨(R Z754 u80 80),Z5443,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u107 Z1793 107),Z6418,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2648,(R Z7255 u28 28),Z2648,Z2648⟩,Z3762⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4354 u53 53) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1079,(R Z5781 u51 51),Z1079,Z1079⟩,⟨Z1961,(R Z6694 u108 108),Z1961,Z1961⟩,⟨(R u121 Z3046 121),(R Z7584 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4952,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,Z6056,Z1378,Z1378⟩,⟨(R Z2185 u108 108),(R Z6846 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3375,Z7825,Z3375,Z3375⟩⟩,⟨⟨Z621,(R (R Z5273 u53 53) u117 117),Z621,Z621⟩,⟨(R u1 Z1678 1),Z6274,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2459,Z7009,Z2459,Z2459⟩,Z3632⟩,⟨⟨(R u65 Z843 65),Z5481,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,Z6472,Z1825,Z1825⟩,⟨(R u56 Z2683 56),(R Z7328 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36924 ok36924)
