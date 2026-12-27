import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 891789699013197836) (lf 57349)) (node (lf 57727649128485) (lf 4295442472) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989323) (lf 9372062982216054931510) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 1130514567077117972) (lf 974899) (lf 974899))) (node (node (lf 79791760605869320014209030) (lf 100064618299446) (lf 972878685588357156) (lf 79791760605869320014209030)) (node (lf 11879686289) (lf 819749694476828716) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 116555346772032) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105595) (lf 1130514568285077542) (lf 2105595) (lf 2105595))) (node (node (lf 1812127763) (lf 116557561544788) (lf 122058139484240) (lf 1812127763)) (node (lf 5033730115) (lf 112162400469046) (lf 5033730115) (lf 5033730115)) (node (lf 1810637) (lf 8265123241897275113548) (lf 1810637) (lf 1810637)) (node (lf 3211543) (lf 138001997496390) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 1026904284635594776) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 139653010145376) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273252903) (lf 137997836271624) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391821) (lf 7969741112153366380552) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204359) (lf 1008889888475185176) (lf 891794097059708948) (lf 1204359)) (node (lf 1417261) (lf 918844280247222312) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 109958276907066) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056371) (lf 16844980246) (lf 2056371) (lf 2056371))) (node (node (lf 1400971) (lf 109960223064122) (lf 909828290939273254) (lf 1400971)) (node (lf 105015777091751) (lf 954857684640202796) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 1144039658134208576) (lf 15101272217) (lf 15101272217)) (node (lf 141304358887615) (lf 1130522265135022122) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 84022336846697872777953286) (lf 1117019160485757030) (lf 972885277557784644) (lf 84022336846697872777953286)) (node (lf 55531042054213) (lf 15435874362) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070927) (lf 9372062994310682837068) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 138004682096720) (lf 3260711) (lf 3260711))) (node (node (lf 1843345) (lf 8265096191712208519192) (lf 1843345) (lf 1843345)) (node (lf 119310502109321) (lf 1008906378532044854) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870067985174806694) (lf 1130514566271811592) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391835) (lf 855785093397463048) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 9329000488) (lf 108858631045142) (lf 2483134469)) (node (lf 846773498580123788) (lf 1035944469373550632) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 51133264076869) (lf 119853881704506) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800631) (lf 1130514567479771162) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590002182) (lf 116557561364544) (lf 855785095679164458) (lf 81605370723245044590002182)) (node (lf 32439015923739) (lf 8043699245025388494892) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 8265096218100487585864) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 134703731900490) (lf 3252619) (lf 3252619))) (node (node (lf 119309428007061) (lf 7379472332187444281368) (lf 130849266532432) (lf 119309428007061)) (node (lf 125907571875973) (lf 119860189937736) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321437) (lf 1144030862041235540) (lf 15101321437) (lf 15101321437)) (node (lf 3424567) (lf 747672307484508168) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 11543085096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 7527172402059630149686) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261412394) (lf 1130494775330652172) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457381) (lf 7969876220142187741192) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 14630871130) (lf 882790196339834906) (lf 73735)) (node (lf 12819243183) (lf 139646433312808) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834291348) (lf 954873077803057216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693419988264583256) (lf 1103490771363348516) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 1026930675532202056) (lf 104465953325118) (lf 1187857)) (node (lf 96114251527134608588390430) (lf 9150566939844758159404) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1810525) (lf 8486529204579442917448) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 1103500668712976446) (lf 3195149) (lf 3195149))) (node (node (lf 981871590588432522) (lf 126454038577176) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13490512067) (lf 123159530176596) (lf 13490512067) (lf 13490512067)) (node (lf 1876069) (lf 9372063005305799114848) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 693629116385280008) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120685952419553286) (lf 15033172008) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947140) (lf 8412670160794827784246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 137998105378828) (lf 16040911055) (lf 16040911055)) (node (lf 3473779) (lf 972852293282758664) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548869) (lf 3408255) (lf 693635713455046676) (lf 548869)) (node (lf 10920940892388331913224) (lf 125351036928040) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449862223) (lf 123151745286202) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 137999044263958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 684626317392527492) (lf 918834388870463542) (lf 972867686445547556) (lf 684626317392527492)) (node (lf 3959840803) (lf 819749697295401004) (lf 3959840803) (lf 3959840803)) (node (lf 66526426865689) (lf 1026940568519524416) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105565) (lf 1130525563401519142) (lf 2105565) (lf 2105565))) (node (node (lf 14161240211) (lf 1026940571136852058) (lf 118759604682840) (lf 14161240211)) (node (lf 14161584323) (lf 125356540198966) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701855) (lf 9371927886321861476428) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 138001997692998) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 7822320290746845429784) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 139653278580836) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214755541699262988326) (lf 1103473177297993736) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178833) (lf 828755799051681800) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 1116976279532273688) (lf 999883785980035094) (lf 1335435)) (node (lf 24741897609229) (lf 1026930672914726952) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 981896874993221690) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 16845176854) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887797105876965343236) (lf 119855827861562) (lf 101166210678822) (lf 9887797105876965343236)) (node (lf 9076653869361651925158) (lf 1035922479140831276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493385) (lf 136347495776320) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445881521099733975230) (lf 1130507971886301232) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256632915856606773254) (lf 139647305891946) (lf 909835983359918150) (lf 10256632915856606773254)) (node (lf 97926681115943860034904068) (lf 13422362688) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202699612319) (lf 9150566961834990714964) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522857) (lf 1130534363252768862) (lf 3522857) (lf 3522857))) (node (node (lf 2617548835) (lf 9150539907251877609496) (lf 2617548835) (lf 2617548835)) (node (lf 972888033719779464) (lf 1116992771199549494) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500755017) (lf 1130522262853320712) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244383) (lf 972878683709308936) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630814725) (lf 94567328596012) (lf 122052770775062) (lf 4630814725)) (node (lf 3288719403) (lf 1144034160575987752) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400518164) (lf 1035951066443415610) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2040055) (lf 137999044902938) (lf 2040055) (lf 2040055))) (node (node (lf 1433745) (lf 126452897726528) (lf 909820590197129258) (lf 1433745)) (node (lf 11585104749883086422042) (lf 918828889097732140) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 9150539933640156676168) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 134704671424600) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007049) (lf 8486276976612030644248) (lf 119309428007049) (lf 119309428007049)) (node (lf 125908377182341) (lf 13422641224) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248821465) (lf 9371954915616207143002) (lf 17248821465) (lf 17248821465)) (node (lf 3473723) (lf 891787497707847688) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565667) (lf 918828887084204072) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 8412616117599299239990) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742765) (lf 1130507969470382092) (lf 7315742765) (lf 7315742765)) (node (lf 3424615) (lf 7453376393276635529224) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122439) (lf 15301959780) (lf 6494001601647080685604) (lf 1122439)) (node (lf 16040452267) (lf 11543248940) (lf 16040452267) (lf 16040452267)) (node (lf 16577716441) (lf 1117002666804314176) (lf 16577716441) (lf 16577716441)) (node (lf 1153058410315284664) (lf 134701180911652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3288473609) (lf 1117002667811340360) (lf 1071961177267748926) (lf 3288473609)) (node (lf 105015575691422) (lf 9371954890327439704108) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321749) (lf 9150620998433449492552) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 1130534361105285182) (lf 3326221) (lf 3326221))) (node (node (lf 10403094669) (lf 819738698957897752) (lf 10403094669) (lf 10403094669)) (node (lf 15503777987) (lf 136353669906516) (lf 15503777987) (lf 15503777987)) (node (lf 107598678058756990325784612) (lf 1144039658134257764) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162439) (lf 7010501413119470108680) (lf 3162439) (lf 3162439))) (node (node (lf 819750800901554310) (lf 16643981352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 981884781439172662) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712428351662) (lf 1103466581033435156) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3424633) (lf 6125012663782550487052) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 855785094202769428) (lf 548899)) (node (lf 90067113590792198824411146) (lf 139646432919592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 136347495432250) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 138000118136854) (lf 2007251) (lf 2007251))) (node (node (lf 900803498022609030) (lf 1035927979182309430) (lf 7453250308979743342630) (lf 900803498022609030)) (node (lf 100067571941522) (lf 918828887084318764) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426767385) (lf 1144034160575987776) (lf 66526426767385) (lf 66526426767385)) (node (lf 1810621) (lf 134702523826218) (lf 1810621) (lf 1810621))) (node (node (lf 10182981044251920580612) (lf 1144034161180262490) (lf 891817186803892286) (lf 10182981044251920580612)) (node (lf 15235342531) (lf 139650191573046) (lf 15235342531) (lf 15235342531)) (node (lf 12913288357382577569822) (lf 9150593979034708475980) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 1130522267282505802) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 8486403077401597247512) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 16643981418) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726941351) (lf 1130500272620437512) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375445) (lf 7453250292487068925960) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 100064618266664) (lf 96764002959382) (lf 1597603)) (node (lf 97318390292645) (lf 954875276826345512) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 1117004865827602490) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 1130494776270176282) (lf 2040053) (lf 2040053))) (node (node (lf 13758505101) (lf 126453166161978) (lf 8191210143922015158310) (lf 13758505101)) (node (lf 1107989974220161190) (lf 7822320301741961707564) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930377) (lf 8043699260418551283784) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105593) (lf 1130522265537675312) (lf 2105593) (lf 2105593))) (node (node (lf 48929945346057) (lf 83567179005976) (lf 108858631127110) (lf 48929945346057)) (node (lf 117111747289283) (lf 15033172032) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 9371954912317672259668) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 6272523563778688778248) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 1008889886529028120) (lf 11476967587) (lf 11476967587)) (node (lf 58829174317131) (lf 954863182198341686) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500738601) (lf 137997836943368) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408225) (lf 7231979435594699227144) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221568645) (lf 1116987274916986924) (lf 7010510430214329516058) (lf 13221568645)) (node (lf 3154468903) (lf 1144037459110920232) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 1035953265466703930) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783927) (lf 1103475378200330276) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695883) (lf 139647037456448) (lf 101166881767472) (lf 1695883)) (node (lf 35738356244511) (lf 8265096202707324796972) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066907) (lf 8486484168583169130568) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 16443179112) (lf 3383707) (lf 3383707))) (node (node (lf 50031738707987) (lf 10201022488) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670170696942895236) (lf 119860458373196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 9372063002007264231514) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 74773770190856) (lf 3350935) (lf 3350935))) (node (node (lf 125355399856260) (lf 1144008871808172072) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 7822338321638029361206) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 1103492968776024076) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 891787499989942280) (lf 3441003) (lf 3441003)))) (node (node (node (lf 22541666164741) (lf 1106026) (lf 6494019616045590200356) (lf 22541666164741)) (node (lf 1450033) (lf 119858310889516) (lf 1450033) (lf 1450033)) (node (lf 1108007568621060294) (lf 1008918473160097856) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1040507) (lf 137999715991588) (lf 1040507) (lf 1040507))) (node (node (lf 1187981) (lf 1008918476045942860) (lf 108863999836230) (lf 1187981)) (node (lf 1144019320927797406) (lf 9150620983040286703660) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14832853205) (lf 9372062992111659581512) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 138001863278660) (lf 3260687) (lf 3260687))) (node (node (lf 1810581) (lf 954846689523875864) (lf 1810581) (lf 1810581)) (node (lf 44535120453701) (lf 126458467762266) (lf 44535120453701) (lf 44535120453701)) (node (lf 134155788370116) (lf 1144050653250650218) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293511) (lf 6272640657369000624136) (lf 3293511) (lf 3293511))) (node (node (lf 8486322024707295297670) (lf 918834384642424872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 8486511180285328752694) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1949872) (lf 1103473178103300116) (lf 1949872) (lf 1949872)) (node (lf 3539321) (lf 765688909446594572) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 10201686040) (lf 1071957876316946452) (lf 1204357)) (node (lf 783720904639398026) (lf 125351036977192) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750412365) (lf 981894675969933370) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 138001460477974) (lf 2023635) (lf 2023635))) (node (node (lf 352267) (lf 1144014369970962486) (lf 792724800862027814) (lf 352267)) (node (lf 65425170161703) (lf 94565114003500) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 1117015860944044096) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544902529118) (lf 1130512369530224682) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14295441557) (lf 1035953267949748324) (lf 891820483728162884) (lf 14295441557)) (node (lf 1613893) (lf 14227767354) (lf 1613893) (lf 1613893)) (node (lf 17114603743) (lf 1035940071595622476) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 134704670638160) (lf 3195173) (lf 3195173))) (node (node (lf 1843359) (lf 7822338305145354944536) (lf 1843359) (lf 1843359)) (node (lf 99135754527527676485861384) (lf 900819985864540214) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1108016365720846502) (lf 1103489669972656136) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490133) (lf 828759097586614280) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 109960491499560) (lf 118759604551702) (lf 1409359877)) (node (lf 97318390243469) (lf 1035940071326973992) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1144030862041055290) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 138001058578458) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046280383705464964) (lf 139647305891898) (lf 8781559997477323096102) (lf 7527046280383705464964)) (node (lf 136351858475160) (lf 900814490588217388) (lf 136351858475160) (lf 136351858475160)) (node (lf 1794139) (lf 918844282260521032) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 134702926594110) (lf 3187075) (lf 3187075))) (node (node (lf 12416393365) (lf 1026904284635398168) (lf 111057654382666) (lf 12416393365)) (node (lf 125907840344261) (lf 16643981376) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555800657) (lf 9371972926716181774420) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178801) (lf 828743704423596040) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 9150611964845915668504) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1035927976698970166) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 1130488178260787212) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539297) (lf 8781505937789120135176) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 13422911560) (lf 855785094605422618) (lf 11074183301)) (node (lf 7449468967) (lf 126450951569448) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406084) (lf 1117019159478976570) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 138001058660388) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 954873081225707592) (lf 972874283515314224) (lf 1433759)) (node (lf 69823216705591) (lf 9371900847131911159852) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 8412724213885960978504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 1130511271360757822) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 116558433779736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027628456416746422278) (lf 13691076684) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789603) (lf 9371972933313251541088) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 7231817306008113594376) (lf 3506497) (lf 3506497))) (node (node (lf 56627600613411) (lf 13422362664) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388921869) (lf 918834386655871030) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 1103500665357533196) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3342703) (lf 909801898499457032) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40134926082057) (lf 17046683655) (lf 7305703376888051138596) (lf 40134926082057)) (node (lf 91880723694654925561987088) (lf 11543593004) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135254830153926) (lf 1144026463994478656) (lf 135254830153926) (lf 135254830153926)) (node (lf 2089211) (lf 138001058676774) (lf 2089211) (lf 2089211))) (node (node (lf 1450129) (lf 1144026464867303500) (lf 111063023091786) (lf 1450129)) (node (lf 175926223028272) (lf 9372062976718496792620) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 8486457149184428113996) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 134703328591940) (lf 3195157) (lf 3195157))) (node (node (lf 14832279693) (lf 1143997876692008984) (lf 14832279693) (lf 14832279693)) (node (lf 48933703852103) (lf 125359358771296) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1130480481410842632) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 7231871349203642138632) (lf 3244363) (lf 3244363))) (node (node (lf 26940786663433) (lf 1035927976698888232) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 1026920777712959542) (lf 5436465223) (lf 5436465223)) (node (lf 958547) (lf 1103486372243030036) (lf 958547) (lf 958547)) (node (lf 3391869) (lf 909828289194442764) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 972854492306014220) (lf 90117)) (node (lf 57727112224777) (lf 109955995090984) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 109955995140154) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 137998642053140) (lf 1007715) (lf 1007715))) (node (node (lf 110510650499205) (lf 100064886734902) (lf 101166076461092) (lf 110510650499205)) (node (lf 97318457409680) (lf 7527091331768779194412) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287332377) (lf 1117009263874179136) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056413) (lf 137999850012710) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 1117009264881107028) (lf 12348883024) (lf 10403094675)) (node (lf 5033746499) (lf 116560447045686) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 8486484170782192386124) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 1103500669249847366) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 83569997774872) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 126459138850916) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808136231) (lf 1130488177992351752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440973) (lf 8191102041038283653128) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335431) (lf 1026904286984699928) (lf 81370840432660) (lf 1335431)) (node (lf 26941055131685) (lf 954873077803057192) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1117002666804314170) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 134704670638102) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 109960491499578) (lf 101166210482214) (lf 1663115)) (node (lf 135802102669479) (lf 981879282807078956) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 126450951569472) (lf 16711885001) (lf 16711885001)) (node (lf 140203773386943) (lf 1130525563669954602) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256524826167014998022) (lf 1117019160754192486) (lf 999906875724660804) (lf 10256524826167014998022)) (node (lf 55531042086981) (lf 868410) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587355) (lf 8265123246295321624660) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 134704670769240) (lf 3309863) (lf 3309863))) (node (node (lf 15100747921) (lf 8412670144302153367576) (lf 15100747921) (lf 15100747921)) (node (lf 118760746303684) (lf 1026920777309962294) (lf 118760746303684) (lf 118760746303684)) (node (lf 66527500755045) (lf 134699301863432) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 891813890416492552) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 136348502523944) (lf 111057654333462) (lf 4630618117)) (node (lf 846771849111306380) (lf 1117009263874179112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 1117012562409111610) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 137999044706330) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187979) (lf 119856096297024) (lf 972878685991010346) (lf 1187979)) (node (lf 11585104751532957909034) (lf 8265060173910305767468) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 8412670170690432434248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 138002266783818) (lf 3260675) (lf 3260675))) (node (node (lf 12416393353) (lf 7822194189957278826520) (lf 999917871512141912) (lf 12416393353)) (node (lf 125908377247941) (lf 123158724870216) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321433) (lf 9372062998708729348180) (lf 15101321433) (lf 15101321433)) (node (lf 3359035) (lf 765686706262425608) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 819749693805658152) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 7822320307239519846454) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288167125515646877738) (lf 1130496974353940492) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506533) (lf 8191237149027105013768) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 15033491552) (lf 891797395594592282) (lf 188423)) (node (lf 16040468655) (lf 1144050653250650152) (lf 16040468655) (lf 16040468655)) (node (lf 14967054547) (lf 981894675969933376) (lf 14967054547) (lf 14967054547)) (node (lf 1693419988130267224) (lf 1130512369127571492) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1140957193) (lf 1035937874518523976) (lf 972881985465417790) (lf 1140957193)) (node (lf 96114251522628260181950494) (lf 8412724198492798189612) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510321755) (lf 1026930673317609544) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 1130522266477199422) (lf 3244301) (lf 3244301))) (node (node (lf 1269909) (lf 10201415704) (lf 1269909) (lf 1269909)) (node (lf 13893181639) (lf 125358553464916) (lf 13893181639) (lf 13893181639)) (node (lf 57731139018789) (lf 9150621013826612281444) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 6125057697579801018376) (lf 3227973) (lf 3227973))) (node (node (lf 88859811120685952352403462) (lf 15301640232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 8486457137089800208438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 1103512759985618956) (lf 16040911023) (lf 16040911023)) (node (lf 3252619) (lf 999873891047030792) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 3441023) (lf 828753600833699860) (lf 548871)) (node (lf 1400875) (lf 126450682773544) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 125351036977210) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 134701180551190) (lf 2023669) (lf 2023669))) (node (node (lf 7379382255801213173892) (lf 954863185621057590) (lf 1071946878650482724) (lf 7379382255801213173892)) (node (lf 3959840787) (lf 9371765739143089799212) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769417) (lf 1035947767908483136) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105533) (lf 137999850209318) (lf 2105533) (lf 2105533))) (node (node (lf 945853788618653843) (lf 1035947770123173978) (lf 1071975470918910040) (lf 945853788618653843)) (node (lf 15235326147) (lf 126456051843126) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451407) (lf 8412724216084984234060) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490073) (lf 1130534361642156102) (lf 3490073) (lf 3490073))) (node (node (lf 1302683) (lf 8043681219631762702360) (lf 1302683) (lf 1302683)) (node (lf 57730333745221) (lf 15435907174) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526599) (lf 1130494775062216712) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 7010528434717234380808) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 1143997877296545816) (lf 792723697592205334) (lf 1597579)) (node (lf 26941055082509) (lf 1035937872303685672) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 1008918473160097850) (lf 1745107) (lf 1745107)) (node (lf 991349) (lf 138004682096662) (lf 991349) (lf 991349))) (node (node (lf 81000834017446539126980612) (lf 119856096297018) (lf 1071957877524906022) (lf 81000834017446539126980612)) (node (lf 1107989974287311026) (lf 94565114052652) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 136904298930389) (lf 139646433312832) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249067257) (lf 1130512369932877872) (lf 17249067257) (lf 17249067257))) (node (node (lf 1253401) (lf 1144050654123114616) (lf 8781560015069509140550) (lf 1253401)) (node (lf 112713432342723) (lf 13690830912) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114587343) (lf 9371927890719907987540) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 630578716099051528) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 9371900836136794882072) (lf 2885984291) (lf 2885984291)) (node (lf 118760746303624) (lf 1144014369366425654) (lf 118760746303624) (lf 118760746303624)) (node (lf 66527500754985) (lf 1103503963624030216) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277151) (lf 999900281473581064) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 900814492534374444) (lf 6493992588950267789338) (lf 9463472261)) (node (lf 3288719399) (lf 1026943867054456872) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 123152416636986) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 1130534358689366042) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 126453166161984) (lf 972870984980430890) (lf 1695889)) (node (lf 1548461) (lf 9150503889449974857772) (lf 1548461) (lf 1548461)) (node (lf 104576584816600607743361050) (lf 9371900862525073948744) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 138003206307928) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850651272) (lf 9150359763266782461976) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8412670172896167502018) (lf 136352864600136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942040) (lf 9150612001129799385178) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522875) (lf 909801896485765128) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565637) (lf 1008900880973791272) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 8486403093894271664182) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693645) (lf 1103489670241091596) (lf 7315693645) (lf 7315693645)) (node (lf 3457383) (lf 891787498379329544) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 15436144742) (lf 828753601907441700) (lf 1368199)) (node (lf 12819226791) (lf 109962706092076) (lf 12819226791) (lf 12819226791)) (node (lf 16577667271) (lf 1144024264971190336) (lf 16577667271) (lf 16577667271)) (node (lf 9445854497302812229816) (lf 1103503965503078436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5435957257) (lf 1144024265575612488) (lf 891820490707484740) (lf 5435957257)) (node (lf 139650796011694) (lf 1026915280154820652) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510321741) (lf 9371981927318366765128) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 1103490773510832196) (lf 3162383) (lf 3162383))) (node (node (lf 12684845197) (lf 819738699360550936) (lf 12684845197) (lf 12684845197)) (node (lf 15503843527) (lf 139652204838996) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076771388835266596) (lf 9372063007504822370404) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 7305649318299359805448) (lf 3211591) (lf 3211591))) (node (node (lf 1035923583015338118) (lf 17046683688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027460) (lf 9150566945342316298294) (lf 120960038027460) (lf 120960038027460)) (node (lf 17248936113) (lf 1130488178797658132) (lf 17248936113) (lf 17248936113)) (node (lf 3449251) (lf 6493992581253686394892) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943604235) (lf 101165002522644) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 109955995140136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 139646432968762) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 138000520839190) (lf 2007219) (lf 2007219))) (node (node (lf 1138699) (lf 100064887128118) (lf 8191120071929467584550) (lf 1138699)) (node (lf 1499191) (lf 981879282807029804) (lf 1499191) (lf 1499191)) (node (lf 12691900403601361141784) (lf 1026943867054456896) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1153058959936684220) (lf 138001058709546) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10268876947) (lf 1144034161448697946) (lf 909831585313407038) (lf 10268876947)) (node (lf 14161633475) (lf 524346) (lf 14161633475) (lf 14161633475)) (node (lf 15101321435) (lf 9371954907919625748556) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 1130525565817438282) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 900803495471939608) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 17046683754) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143297191) (lf 134702523547656) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 765686708812726280) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 9328607272) (lf 104465953177622) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 981896874993221672) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 981901273039798330) (lf 1794259) (lf 1794259)) (node (lf 2007269) (lf 1130496975293464602) (lf 2007269) (lf 2007269))) (node (node (lf 11610988677) (lf 9329000506) (lf 7453376409769309945894) (lf 11610988677)) (node (lf 136901614297241) (lf 8265042159511796252716) (lf 136901614297241) (lf 136901614297241)) (node (lf 136904298930329) (lf 8265060189303468556360) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249018081) (lf 1130525564072607792) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945329673) (lf 900803493189976088) (lf 972886378143219782) (lf 48929945329673)) (node (lf 125907840311491) (lf 15301640256) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690051161) (lf 8486529211176512684116) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326251) (lf 7010393326728413020168) (lf 3326251) (lf 3326251))) (node (node (lf 12013838499) (lf 9150593950447406153752) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 981884780365217846) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731139051561) (lf 1103463281961631756) (lf 57731139051561) (lf 57731139051561)) (node (lf 3440993) (lf 7453340364479616499720) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 12214919222) (lf 7305658335394219212826) (lf 10000375941)) (node (lf 4228243499) (lf 1035953265466703912) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 125351439925306) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023655) (lf 1130496975964553252) (lf 2023655) (lf 2023655))) (node (node (lf 1302663) (lf 918844280247222279) (lf 891809488611885104) (lf 1302663)) (node (lf 69823350956091) (lf 8412670155297269645356) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245001371) (lf 981894677043822664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 16845832296) (lf 3178761) (lf 3178761))) (node (node (lf 10404224882845061103626) (lf 10201071640) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8412670172895966150788) (lf 123158993305676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 8486529217773582450784) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 6125012661583527231496) (lf 3375425) (lf 3375425))) (node (node (lf 1026915284114751620) (lf 12214255656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 8043699250522946633782) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 1130514566540247052) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457387) (lf 8781541966586139164680) (lf 3457387) (lf 3457387)))) (node (node (node (lf 22541666230281) (lf 1138794) (lf 765702103586127908) (lf 22541666230281)) (node (lf 35737416622125) (lf 123156845821996) (lf 35737416622125) (lf 35737416622125)) (node (lf 122060287918278) (lf 1026932871938015296) (lf 122060287918278) (lf 122060287918278)) (node (lf 1007723) (lf 1130534359360454692) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 112159515033676) (lf 972886383511928902) (lf 11879456909)) (node (lf 1144019320927797406) (lf 9371981911925203976236) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14832853197) (lf 8043735291414593568844) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 1103500669115629636) (lf 3293455) (lf 3293455))) (node (node (lf 1548429) (lf 1008889885857628184) (lf 1548429) (lf 1548429)) (node (lf 48933166964805) (lf 14630600794) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155788370084) (lf 138002266234954) (lf 134155788370084) (lf 134155788370084)) (node (lf 3342663) (lf 6494001586253917896712) (lf 3342663) (lf 3342663))) (node (node (lf 26940786663461) (lf 954863182198259752) (lf 26940786663461) (lf 26940786663461)) (node (lf 120960037978252) (lf 9150593966940080570422) (lf 120960037978252) (lf 120960037978252)) (node (lf 17181819056) (lf 1103475377126588436) (lf 17181819056) (lf 17181819056)) (node (lf 3187075) (lf 792710507210866700) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 900803497418096664) (lf 855765300040679444) (lf 1335429)) (node (lf 95669055742090) (lf 126450682822696) (lf 95669055742090) (lf 95669055742090)) (node (lf 53331750395977) (lf 1008916274136809530) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 138001863180310) (lf 2023603) (lf 2023603))) (node (node (lf 614411) (lf 1144014369366392843) (lf 855785095410728998) (lf 614411)) (node (lf 11437512784544503578662) (lf 1144008871808286764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368537) (lf 1144037459110920256) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902529086) (lf 1130514568553513002) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117108257235077) (lf 1117018061242564708) (lf 891820485338775620) (lf 117108257235077)) (node (lf 55531042021443) (lf 14630469690) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321375) (lf 9371981929517390020684) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 138003608223824) (lf 3309861) (lf 3309861))) (node (node (lf 15100797081) (lf 8412634115505134338072) (lf 15100797081) (lf 15100797081)) (node (lf 119310502125765) (lf 918834384642457654) (lf 119310502125765) (lf 119310502125765)) (node (lf 1071983720075411622) (lf 1130511267736879112) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539285) (lf 7305703361494888349704) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 112159514787880) (lf 12348882966) (lf 2483101701)) (node (lf 103915728511117) (lf 1117004865827602472) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 1008926169741606970) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 1130507970409906202) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 109960223064128) (lf 972868785957175334) (lf 253969)) (node (lf 136351858475160) (lf 9150485875051465343020) (lf 136351858475160) (lf 136351858475160)) (node (lf 52233044189259) (lf 9150503904843137646664) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195139) (lf 138001461477438) (lf 3195139) (lf 3195139))) (node (node (lf 14563877013) (lf 1035911484024356888) (lf 972888577166475338) (lf 14563877013)) (node (lf 112713432342661) (lf 17046683712) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 9150621005030519259220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 7305577260705321746440) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 9371972893730832941080) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 100062672191542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 1103472078054785036) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375461) (lf 7305793433487435923464) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 13691314252) (lf 101165405372442) (lf 13221666949)) (node (lf 7449600047) (lf 1117019159478976552) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406036) (lf 1144040757645852730) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440295513) (lf 1103486373316771876) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1695903) (lf 981894679258415176) (lf 882809992917844030) (lf 1695903)) (node (lf 69823216705583) (lf 8265123224305089069100) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029609626) (lf 8486511190180933402696) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 1130512370872401982) (lf 3293449) (lf 3293449))) (node (node (lf 10671579283) (lf 119856968712216) (lf 10671579283) (lf 10671579283)) (node (lf 98531217785703672605851654) (lf 136353133035596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 9371981940512506298464) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 7453178234893030866952) (lf 3522881) (lf 3522881))) (node (node (lf 56628540153895) (lf 13690830888) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688581) (lf 9150503894947532996662) (lf 51132458688581) (lf 51132458688581)) (node (lf 13503584176538449985582) (lf 1103503963892465676) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3482023) (lf 972852292208951304) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79790579942186610048679940) (lf 17046757502) (lf 7453277329477995986980) (lf 79790579942186610048679940)) (node (lf 11215841098488869093392) (lf 136350985551916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135254830104774) (lf 981901273039798336) (lf 135254830104774) (lf 135254830104774)) (node (lf 2056411) (lf 1130507971215212582) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 981901276328181844) (lf 972888582535184458) (lf 1204243)) (node (lf 21475369008) (lf 12214288438) (lf 21475369008) (lf 21475369008)) (node (lf 1843421) (lf 954875278302806092) (lf 1843421) (lf 1843421)) (node (lf 3227925) (lf 1130534361507938372) (lf 3227925) (lf 3227925))) (node (node (lf 990895282450497676) (lf 900803493190172696) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 57729796874311) (lf 126458870415456) (lf 57729796874311) (lf 57729796874311)) (node (lf 65428391796839) (lf 1103463281693196296) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260747) (lf 7305658325498614562824) (lf 3260747) (lf 3260747))) (node (node (lf 57727649128487) (lf 100062672109608) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376005711) (lf 9371972910223507357750) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 1130507970007253012) (lf 1007735) (lf 1007735)) (node (lf 3416479) (lf 101164465651724) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 101165002047508) (lf 155653)) (node (lf 57727649128457) (lf 119852807700520) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 116553870213178) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 134700107366420) (lf 1007699) (lf 1007699))) (node (node (lf 110511187370117) (lf 100064618348598) (lf 1071957877390688292) (lf 110511187370117)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 1144030862041055296) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056381) (lf 1103500667102363686) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 1144030862645379156) (lf 130854232637520) (lf 12013707411)) (node (lf 13356277955) (lf 119858981978166) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034767) (lf 981896876067078220) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 1130525565549002822) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 1143997876692058136) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852101) (lf 15301689444) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214782563847118798918) (lf 1103472077786349576) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 747672311913824264) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597575) (lf 1035911486239457304) (lf 972858890352525332) (lf 1597575)) (node (lf 26941055131661) (lf 981894675969933352) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632368042000) (lf 1144024264971190330) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859763) (lf 138003608223766) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 112159514787898) (lf 972878685722574886) (lf 1155085)) (node (lf 105015642841255) (lf 1008900880973955116) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 1117019159478976576) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099734106334) (lf 138000118644778) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256632912558071889926) (lf 1144040758518464614) (lf 107759119499332) (lf 10256632912558071889926)) (node (lf 97926090784102505085681668) (lf 16643981370) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070879) (lf 8412697198885266473044) (lf 14967070879) (lf 14967070879)) (node (lf 3408169) (lf 1130534362850115672) (lf 3408169) (lf 3408169))) (node (node (lf 123155906756752) (lf 8486457120597125791768) (lf 123155906756752) (lf 123155906756752)) (node (lf 972888033719779464) (lf 1035927976698921014) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731273498697) (lf 137997836746760) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490139) (lf 909828288926007304) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 136348770959400) (lf 6979977238) (lf 2483200005)) (node (lf 846773498580074636) (lf 1144030862041055272) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 102762974726248130400632900) (lf 1144034160575987770) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114800375) (lf 1130522264061280282) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187975) (lf 123154631229504) (lf 101166479114282) (lf 1187975)) (node (lf 11585104751532957909018) (lf 8412634126500250615852) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 50033349713947) (lf 8486457146985404858440) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 16443179088) (lf 3285391) (lf 3285391))) (node (node (lf 14563877001) (lf 8264916047727113371672) (lf 1071975465952804952) (lf 14563877001)) (node (lf 117111747289221) (lf 125357748158536) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821471) (lf 8486511200076538052698) (lf 17248821471) (lf 17248821471)) (node (lf 3391803) (lf 101164196741128) (lf 3391803) (lf 3391803))) (node (node (lf 55528357437477) (lf 94562295316520) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410282221763) (lf 8043681236124437119030) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 134702523580428) (lf 7315742821) (lf 7315742821)) (node (lf 3539301) (lf 882780300735184904) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 15033524320) (lf 84669375315994) (lf 319495)) (node (lf 11745452199) (lf 100067101294636) (lf 11745452199) (lf 11745452199)) (node (lf 14564352199) (lf 1008916274136809536) (lf 14564352199) (lf 14564352199)) (node (lf 141303956054201) (lf 1103492970386636836) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3288473613) (lf 1035937874786959432) (lf 999903583229689918) (lf 3288473613)) (node (lf 140200551833775) (lf 1008900881645305900) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241869909) (lf 9150611991234194735176) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 1130525565012131902) (lf 3260685) (lf 3260685))) (node (node (lf 1269901) (lf 136349643374616) (lf 1269901) (lf 1269901)) (node (lf 127007486189767) (lf 126458065109076) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280644) (lf 9371981942711529554020) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260741) (lf 6493992579054663139336) (lf 3260741) (lf 3260741))) (node (node (lf 127005875298467) (lf 15435874344) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114897932) (lf 9150539923744552026166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718415) (lf 134700106694676) (lf 17114718415) (lf 17114718415)) (node (lf 3375481) (lf 1071931485487693832) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 765693307493105684) (lf 286739)) (node (lf 58826892337187) (lf 7114014760) (lf 58826892337187) (lf 58826892337187)) (node (lf 14966972619) (lf 126450682822714) (lf 14966972619) (lf 14966972619)) (node (lf 2056437) (lf 137999715434518) (lf 2056437) (lf 2056437))) (node (node (lf 900799099506311300) (lf 981884783653765174) (lf 828755801064947750) (lf 900799099506311300)) (node (lf 12282388643) (lf 94562295431212) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 119853881704512) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007261) (lf 1130534359494672422) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 1035947770391609434) (lf 122058139566174) (lf 1220629)) (node (lf 13624729795) (lf 12214681654) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393756454942) (lf 8486511192379956658252) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 138002265931850) (lf 3162395) (lf 3162395))) (node (node (lf 1564831) (lf 8265042148516679974936) (lf 1564831) (lf 1564831)) (node (lf 48933166948361) (lf 136354877866086) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526567) (lf 1103475376321282056) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 7231889363602151653384) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 94567328481320) (lf 101166210138134) (lf 1335443)) (node (lf 11068532859376786292772) (lf 1117002666804314152) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698586323) (lf 1035940071326974010) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 1103472078994309146) (lf 958565) (lf 958565))) (node (node (lf 9887797121270329483274) (lf 123154631229498) (lf 7305766428382346068006) (lf 9887797121270329483274)) (node (lf 1107986675685277862) (lf 1144008871808335916) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 136903762026697) (lf 1144050653250650176) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105599) (lf 1130514568956166192) (lf 2105599) (lf 2105599))) (node (node (lf 13745439023113) (lf 10200875032) (lf 972886377069412422) (lf 13745439023113)) (node (lf 117111478853827) (lf 14227767360) (lf 117111478853827) (lf 117111478853827)) (node (lf 17114587295) (lf 8486511196778003169364) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 5682227753418909384712) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 981868288764755992) (lf 2886000675) (lf 2886000675)) (node (lf 118760746287240) (lf 900819985864589366) (lf 118760746287240) (lf 118760746287240)) (node (lf 57731273269289) (lf 1130525561388253192) (lf 57731273269289) (lf 57731273269289)) (node (lf 3318163) (lf 101164197412872) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 918828891312324652) (lf 6272640667264605274138) (lf 10000343173)) (node (lf 4228259887) (lf 1035951066443415592) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 1117015860944044090) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783975) (lf 1103473179177041956) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302667) (lf 136348502523968) (lf 855785096081817648) (lf 1302667)) (node (lf 1564735) (lf 9371864818334892130348) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 8265123239698251857992) (lf 122610379350219) (lf 122610379350219)) (node (lf 3449251) (lf 134705074077790) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 9371720692151699734552) (lf 1269787) (lf 1269787)) (node (lf 7822338331541218279556) (lf 139651399532616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 9371981937213971415130) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 74772159578120) (lf 3211583) (lf 3211583))) (node (node (lf 94569074278532) (lf 1035922479140667432) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982156300426) (lf 9150485880549023481910) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693613) (lf 1103490769752735756) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 7969885227341442498568) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 15435874315) (lf 747687705076613156) (lf 1630343)) (node (lf 16040452263) (lf 112161729380396) (lf 16040452263) (lf 16040452263)) (node (lf 14967005383) (lf 954875276826345536) (lf 14967005383) (lf 14967005383)) (node (lf 1121531563521802424) (lf 1130525563267301412) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436219409) (lf 954875280517398604) (lf 909834889216999492) (lf 5436219409)) (node (lf 139650796011678) (lf 9371972904725949218860) (lf 139650796011678) (lf 139650796011678)) (node (lf 6241820749) (lf 1117002666804592712) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 1130512371275055172) (lf 3211535) (lf 3211535))) (node (node (lf 1220749) (lf 9371765728147973521432) (lf 1220749) (lf 1220749)) (node (lf 8486430125394151096454) (lf 123159932829786) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304034852) (lf 1117019159479009382) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227975) (lf 738665112659066888) (lf 3227975) (lf 3227975))) (node (node (lf 1035927981061849222) (lf 100059450884136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713499443340) (lf 9371927874227233570870) (lf 112713499443340) (lf 112713499443340)) (node (lf 2097390) (lf 1103472078591655956) (lf 2097390) (lf 2097390)) (node (lf 3473785) (lf 738667311682322444) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 83571943735320) (lf 972878684514615316) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 119852807749672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 918844280247222330) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 16443179030) (lf 2056439) (lf 2056439))) (node (node (lf 106507) (lf 1116992772206690358) (lf 828759099599880230) (lf 106507)) (node (lf 34638307680295) (lf 1008900880973905964) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 1035951066443415616) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 1130507971483648042) (lf 2089087) (lf 2089087))) (node (node (lf 117108257235091) (lf 1026943869671735392) (lf 104460584615998) (lf 117108257235091)) (node (lf 15235375299) (lf 13422362682) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862875) (lf 1026932872340865100) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293467) (lf 138002266128458) (lf 3293467) (lf 3293467))) (node (node (lf 14966841503) (lf 9150485864056349065240) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874249) (lf 139654620758136) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805189808295) (lf 138001058430984) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424597) (lf 8191120055436793167880) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 9060220968) (lf 111063023042582) (lf 1089541)) (node (lf 95119232770189) (lf 1008918473160097832) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 1008922871206674490) (lf 1728707) (lf 1728707)) (node (lf 2007253) (lf 1130500273828397082) (lf 2007253) (lf 2007253))) (node (node (lf 13758472325) (lf 136348770959418) (lf 891803991053746214) (lf 13758472325)) (node (lf 12416630936) (lf 8412616112101741101100) (lf 12416630936) (lf 12416630936)) (node (lf 136903761928345) (lf 8412634141893413404744) (lf 136903761928345) (lf 136903761928345)) (node (lf 2105569) (lf 134701986414640) (lf 2105569) (lf 2105569))) (node (node (lf 1261056275853246472) (lf 954846689523728408) (lf 999907975907491910) (lf 1261056275853246472)) (node (lf 125908377182403) (lf 15435874368) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690051153) (lf 1026937270387376212) (lf 53332690051153) (lf 53332690051153)) (node (lf 3391789) (lf 7305541231908302716936) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 9371954879332323426328) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1008906378532094006) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500509225) (lf 134699569823756) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490145) (lf 855758701360300040) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 1138752) (lf 7453232287984164061210) (lf 11074117765)) (node (lf 7449468971) (lf 1117018059967332392) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1144039658134208570) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 1130500274499485732) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 918844280247222283) (lf 891809490222497840) (lf 1433735)) (node (lf 69823350956087) (lf 954857686116761644) (lf 69823350956087) (lf 69823350956087)) (node (lf 120410684874907) (lf 9150566955237920948296) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 134706147819630) (lf 3211529) (lf 3211529))) (node (node (lf 10404368998033136959498) (lf 109961363914776) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8412670172896167501956) (lf 125358016593996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 1026943867457142880) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 6272586614173472079880) (lf 3408193) (lf 3408193))) (node (node (lf 125355869642884) (lf 475176) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 8265060179407863906358) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 134699570298892) (lf 61030076833871) (lf 61030076833871)) (node (lf 3285391) (lf 909801896888844296) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 16644104312) (lf 828759099465662500) (lf 40133852274697)) (node (lf 35737416605737) (lf 125355869110316) (lf 35737416605737) (lf 35737416605737)) (node (lf 135254830153938) (lf 112157300195392) (lf 135254830153938) (lf 135254830153938)) (node (lf 1007707) (lf 1130496976098770982) (lf 1007707) (lf 1007707))) (node (node (lf 1187977) (lf 1117004866834595916) (lf 108864000032838) (lf 1187977)) (node (lf 175926223028272) (lf 1116987273641803820) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810651) (lf 8265096220299510841420) (lf 1810651) (lf 1810651)) (node (lf 3326223) (lf 1130522266879852612) (lf 3326223) (lf 3326223))) (node (node (lf 1810573) (lf 1026904284635545624) (lf 1810573) (lf 1810573)) (node (lf 57729259987013) (lf 136354072559706) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099004218327990436) (lf 138003608412254) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457353) (lf 828753600028393480) (lf 3457353) (lf 3457353))) (node (node (lf 22542605918217) (lf 981884780365135912) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 9371954895824997842998) (lf 1695823) (lf 1695823)) (node (lf 2097328) (lf 1130496974890811412) (lf 2097328) (lf 2097328)) (node (lf 3219847) (lf 855785093665898508) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 918817895927611416) (lf 7305793440084505690132) (lf 1597573)) (node (lf 94569476931722) (lf 7114063912) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553310987325458780586000) (lf 1026930672914726970) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 138001997414422) (lf 2056419) (lf 2056419))) (node (node (lf 1155211) (lf 9060220986) (lf 882806693175001126) (lf 1155211)) (node (lf 11437512784544503578646) (lf 900814488306450476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272265) (lf 1035953265466703936) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902398014) (lf 138000118448170) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14295408773) (lf 1144039659006836836) (lf 909834882237677636) (lf 14295408773)) (node (lf 46734412161093) (lf 15033172026) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862863) (lf 1117004865827848268) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162407) (lf 16442523728) (lf 3162407) (lf 3162407))) (node (node (lf 1253521) (lf 8486421091800106762264) (lf 1253521) (lf 1253521)) (node (lf 110514274869385) (lf 954863182198292534) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108012517094375590) (lf 1103490769484300296) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277145) (lf 8191147077034557440008) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 125353654517800) (lf 999903577189629974) (lf 4630585349)) (node (lf 846773498580123812) (lf 1008922871206674472) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1744981) (lf 1026940568519524410) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 1130511268944838682) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 109960491499584) (lf 1071947978162110502) (lf 647185)) (node (lf 16644513944) (lf 9371846803936382615596) (lf 16644513944) (lf 16644513944)) (node (lf 52233044189211) (lf 9371864833728054919240) (lf 52233044189211) (lf 52233044189211)) (node (lf 3219847) (lf 134703329247300) (lf 3219847) (lf 3219847))) (node (node (lf 101715094446217) (lf 94568200896536) (lf 118754235842640) (lf 101715094446217)) (node (lf 125908377215173) (lf 112163608428616) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 9371981933915436531796) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359031) (lf 666607517010395144) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 9371981900930087698456) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 1116992771199598646) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609034) (lf 1130493675819008012) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391845) (lf 7453367386077380771848) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 13691347020) (lf 8191210137324945391642) (lf 13221798021)) (node (lf 11879702699) (lf 1144040757645852712) (lf 11879702699) (lf 11879702699)) (node (lf 9002984002601856041108) (lf 139646433312826) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466164312) (lf 1130507971080994852) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695919) (lf 1008916276754251848) (lf 891817192172601406) (lf 1695919)) (node (lf 69823216705567) (lf 8486484153190006341676) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224362949183415074970) (lf 9150593976835685220424) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 1130514569895690302) (lf 3326217) (lf 3326217))) (node (node (lf 14698143899) (lf 123155503644696) (lf 14698143899) (lf 14698143899)) (node (lf 12027736546106405347334) (lf 139651667968076) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007331) (lf 1117015860944126048) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 693629114774667272) (lf 3547567) (lf 3547567))) (node (node (lf 88858040197222780681601030) (lf 14227767336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 9371864823832450269238) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 1130525561656688652) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3359091) (lf 999873890375827464) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760533807327459983364) (lf 17046683659) (lf 792723701350400036) (lf 79791760533807327459983364)) (node (lf 11215908654132681310224) (lf 139649520484396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1777753) (lf 1008922871206674496) (lf 1777753) (lf 1777753)) (node (lf 893021) (lf 1130511269750145062) (lf 893021) (lf 893021))) (node (node (lf 1543675923) (lf 1008922873824018516) (lf 111063023288394) (lf 1543675923)) (node (lf 1597507) (lf 12214337590) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 9150539935839179931724) (lf 14832804045) (lf 14832804045)) (node (lf 3326229) (lf 1130514570432561222) (lf 3326229) (lf 3326229))) (node (node (lf 1302559) (lf 954846689523925016) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 15033253984) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029942616135) (lf 1130484879457419272) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293515) (lf 7453232278088559411208) (lf 3293515) (lf 3293515))) (node (node (lf 57727112241161) (lf 1116992771199516712) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747535) (lf 9371981917422762115126) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 1103490770289606676) (lf 974947) (lf 974947)) (node (lf 3441021) (lf 972878683977744396) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 81370839957524) (lf 286725)) (node (lf 10920940892388331929636) (lf 123151745237032) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731143) (lf 119852807749690) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 137998642249748) (lf 811091) (lf 811091))) (node (node (lf 110511187435657) (lf 900819990092513334) (lf 882795693897973796) (lf 110511187435657)) (node (lf 3959873587) (lf 8412535047308448284716) (lf 3959873587) (lf 3959873587)) (node (lf 48933972287513) (lf 1008926169741606976) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105589) (lf 1130522264866586662) (lf 2105589) (lf 2105589))) (node (node (lf 14161191059) (lf 1008926172627337306) (lf 999917876880851032) (lf 14161191059)) (node (lf 13624713411) (lf 123157516910646) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701915) (lf 9150566957436944203852) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 134703462809670) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 7527172385566955733016) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874309) (lf 136354743648356) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 1130493675550572552) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490125) (lf 8781397851398063046664) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 83571944275992) (lf 855768595756695574) (lf 1204363)) (node (lf 59926672416811) (lf 1008916274136809512) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 954875276826345530) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 16442523670) (lf 1728691) (lf 1728691))) (node (node (lf 9887652990688889487364) (lf 116557561364538) (lf 999900283486847014) (lf 9887652990688889487364)) (node (lf 855785096552530086) (lf 1026915279751872556) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16711884953) (lf 1144040757645852736) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099734106302) (lf 1130534359763107882) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256632915856673923078) (lf 136348770959466) (lf 999906876395864132) (lf 10256632915856673923078)) (node (lf 97926681079912863791333380) (lf 17046683706) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612367) (lf 8486484175180238897236) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424553) (lf 138003608305758) (lf 3424553) (lf 3424553))) (node (node (lf 1335331) (lf 954846691000483864) (lf 1335331) (lf 1335331)) (node (lf 110514207752328) (lf 100062672142390) (lf 110514207752328) (lf 110514207752328)) (node (lf 57731273498665) (lf 1103500665089097736) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211615) (lf 101164197216264) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630683653) (lf 139647305891880) (lf 118754235842582) (lf 4630683653)) (node (lf 1433647) (lf 1035947767908483112) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 1026943867054456890) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 1130525562596212762) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 125353654517824) (lf 891806191687614506) (lf 1302673)) (node (lf 11585104751532957843482) (lf 8486421102795223040044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961290) (lf 954873079279550536) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 16845832272) (lf 3318163) (lf 3318163))) (node (node (lf 14564139161) (lf 8412490000317058220056) (lf 14564139161) (lf 14564139161)) (node (lf 125907840311429) (lf 126457259802696) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101305049) (lf 9150593986731289870426) (lf 15101305049) (lf 15101305049)) (node (lf 3440955) (lf 855758700152012808) (lf 3440955) (lf 3440955))) (node (node (lf 88255274378863047984037892) (lf 900814488306286632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439491) (lf 8265042165009354391606) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742797) (lf 1103486371706159116) (lf 7315742797) (lf 7315742797)) (node (lf 3359079) (lf 8781532959386884407304) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 15301927012) (lf 972862188887408666) (lf 581639)) (node (lf 12819226795) (lf 11543199788) (lf 12819226795) (lf 12819226795)) (node (lf 14967054535) (lf 1026930672914726976) (lf 14967054535) (lf 14967054535)) (node (lf 1153058410315284696) (lf 1130514568150859812) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5435957261) (lf 109960223342664) (lf 104465953521726) (lf 5435957261)) (node (lf 140200551833759) (lf 9150593961442522431532) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241869901) (lf 1035937872572366920) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 138001460822078) (lf 3293453) (lf 3293453))) (node (node (lf 1548443) (lf 139648178307096) (lf 1548443) (lf 1548443)) (node (lf 15503794375) (lf 14227947604) (lf 15503794375) (lf 15503794375)) (node (lf 107598678076773038304280612) (lf 1117018059967381604) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342661) (lf 828752500516749320) (lf 3342661) (lf 3342661))) (node (node (lf 127005875364007) (lf 868392) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 9371900852629469298742) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 137998641578004) (lf 17114718383) (lf 17114718383)) (node (lf 3408249) (lf 76972793446412) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 792714905257377812) (lf 548883)) (node (lf 58827831877675) (lf 136347495383080) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 7114063930) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 137999849668630) (lf 2007267) (lf 2007267))) (node (node (lf 900803497552822404) (lf 1035927978913873974) (lf 7010528451209908797478) (lf 900803497552822404)) (node (lf 12282388627) (lf 900814488306401324) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 1117012562409111616) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007229) (lf 1130500274902138922) (lf 2007229) (lf 2007229))) (node (node (lf 1243006692703223812) (lf 1117012563684425818) (lf 130854232637544) (lf 1243006692703223812)) (node (lf 14161600707) (lf 136351656640566) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424664121374) (lf 1008918473831350348) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195163) (lf 1103500669518282826) (lf 3195163) (lf 3195163))) (node (node (lf 1826975) (lf 8412616101106624823320) (lf 1826975) (lf 1826975)) (node (lf 57729259970569) (lf 139653412798566) (lf 57729259970569) (lf 57729259970569)) (node (lf 127008828350631) (lf 1130496974085505032) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 7305676339897124077576) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 1138728) (lf 93465468026902) (lf 1597587)) (node (lf 11068532859376786243596) (lf 1144024264971190312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 112157300195386) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 1130493676758532122) (lf 958549) (lf 958549))) (node (node (lf 11611021453) (lf 125353654517818) (lf 7453340380972290916390) (lf 11611021453)) (node (lf 1107989974287311014) (lf 7527172396562072010796) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311307448473) (lf 7822338331533634011208) (lf 119311307448473) (lf 119311307448473)) (node (lf 17249067233) (lf 138000521101360) (lf 17249067233) (lf 17249067233))) (node (node (lf 48929945346069) (lf 83566776352792) (lf 999907975236288582) (lf 48929945346069)) (node (lf 125907571876035) (lf 14630469696) (lf 125907571876035) (lf 125907571876035)) (node (lf 9371954918371161129118) (lf 9150593983432754987092) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260715) (lf 6124949611188743929864) (lf 3260715) (lf 3260715))) (node (node (lf 11208532131) (lf 8486511163792654336024) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 918834384642506806) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 134699302060040) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 1071957875511640072) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074084997) (lf 94567328989228) (lf 828753601236353050) (lf 11074084997)) (node (lf 7449485359) (lf 1117015860944044072) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1144037459110920250) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089207) (lf 1130494776941264932) (lf 2089207) (lf 2089207))) (node (node (lf 1433739) (lf 136348770959424) (lf 972878686393663536) (lf 1433739)) (node (lf 35738356244535) (lf 8043735273822407524396) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 8412697192288196706376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 138003608961118) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 100065759117336) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412634141899923931268) (lf 116561923440716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 1144034160576118874) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 999873890375352328) (lf 3277119) (lf 3277119))) (node (node (lf 125355869642914) (lf 1116987273641295912) (lf 125355869642914) (lf 125355869642914)) (node (lf 981896882577490058) (lf 9371846809433940754486) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315497005) (lf 1130512367516958732) (lf 7315497005) (lf 7315497005)) (node (lf 3391851) (lf 8191246156226359771144) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122313) (lf 15436177510) (lf 8781397866791225835556) (lf 1122313)) (node (lf 16040583343) (lf 116559775957036) (lf 16040583343) (lf 16040583343)) (node (lf 16577716423) (lf 981896874993221696) (lf 16577716423) (lf 16577716423)) (node (lf 2056315) (lf 134701181108260) (lf 2056315) (lf 2056315))) (node (node (lf 9731940489) (lf 981896878281670732) (lf 107764488208452) (lf 9731940489)) (node (lf 139650795946142) (lf 1035922479409578028) (lf 139650795946142) (lf 139650795946142)) (node (lf 15101305051) (lf 1144024264971468872) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 134703328395332) (lf 3244303) (lf 3244303))) (node (node (lf 1548437) (lf 83567179153432) (lf 1548437) (lf 1548437)) (node (lf 1646665) (lf 125358956118106) (lf 1646665) (lf 1646665)) (node (lf 125909316706469) (lf 9372063008604333998182) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 8781388844198808289288) (lf 3260743) (lf 3260743))) (node (node (lf 1035927981531652230) (lf 100059853537320) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120960038027404) (lf 8412724203990356328502) (lf 120960038027404) (lf 120960038027404)) (node (lf 17181819056) (lf 1130493676355878932) (lf 17181819056) (lf 17181819056)) (node (lf 3506553) (lf 828753600296828940) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 10201653272) (lf 101165002719252) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 123151745286184) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978770998051014) (lf 954873077803057210) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023651) (lf 16845832214) (lf 2023651) (lf 2023651))) (node (node (lf 221195) (lf 1116992772475125814) (lf 8191147093527231856678) (lf 221195)) (node (lf 34638307581975) (lf 1035922479140782124) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 123152416636992) (lf 14564368585) (lf 14564368585)) (node (lf 69826438225983) (lf 1130511270018580522) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14295408787) (lf 123154631311456) (lf 972881980096708670) (lf 14295408787)) (node (lf 8338874188302428700867) (lf 13690830906) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321423) (lf 9150611993433217990732) (lf 15101321423) (lf 15101321423)) (node (lf 3326235) (lf 1130534361910591562) (lf 3326235) (lf 3326235))) (node (node (lf 1302681) (lf 9371846792941266337816) (lf 1302681) (lf 1302681)) (node (lf 57730333745161) (lf 100059853570102) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720846534) (lf 1130507969201946632) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3473749) (lf 765686710423339016) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 109960223064104) (lf 12348686358) (lf 872488965)) (node (lf 103915728511141) (lf 1026932871938015272) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728659) (lf 1117009263874179130) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 134702523695130) (lf 2023543) (lf 2023543))) (node (node (lf 13758734477) (lf 139647037456442) (lf 891803992664358950) (lf 13758734477)) (node (lf 16644513974) (lf 8486403088396713525292) (lf 16644513974) (lf 16644513974)) (node (lf 9150593986187708924056) (lf 8486421118188385828936) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3162371) (lf 1130534360165761072) (lf 3162371) (lf 3162371))) (node (node (lf 10268876937) (lf 1008889885857480728) (lf 1071965570348154950) (lf 10268876937)) (node (lf 117111747322053) (lf 868416) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690018385) (lf 9150611997831264501844) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 630578721601978376) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 8486529178191163850776) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1026920777310011446) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084331) (lf 137998104707084) (lf 61030211084331) (lf 61030211084331)) (node (lf 3514795) (lf 8191210127429340741640) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 13422878792) (lf 8191102050933888303130) (lf 13221601413)) (node (lf 4228243495) (lf 1144039658134208552) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 126450951569466) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023607) (lf 134702523777060) (lf 2023607) (lf 2023607))) (node (node (lf 1695879) (lf 918844284475113544) (lf 909823888732012592) (lf 1695879)) (node (lf 34638576148527) (lf 9150539918246993887276) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675210) (lf 9371927884122838220872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 138004682702958) (lf 3227913) (lf 3227913))) (node (node (lf 10404369013426501148682) (lf 112160387203096) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1630279) (lf 126457528238156) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 9150612004428334268512) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 7010456377123196321800) (lf 3440961) (lf 3440961))) (node (node (lf 1368103) (lf 524328) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 8486421108292781178934) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438324303) (lf 137998105182220) (lf 69826438324303) (lf 69826438324303)) (node (lf 3309935) (lf 8191264170624869285896) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40134926016521) (lf 16644137080) (lf 7010555471708161441828) (lf 40134926016521)) (node (lf 35737416605713) (lf 126455380754476) (lf 35737416605713) (lf 35737416605713)) (node (lf 135254427451590) (lf 1117004865827602496) (lf 135254427451590) (lf 135254427451590)) (node (lf 1007675) (lf 134702523793446) (lf 1007675) (lf 1007675))) (node (node (lf 11879456905) (lf 1117004867103031372) (lf 1071965575314260038) (lf 11879456905)) (node (lf 21475369022) (lf 1144008871808679980) (lf 21475369022) (lf 21475369022)) (node (lf 15101305045) (lf 8412670172889455689804) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 1130525565414785092) (lf 3178773) (lf 3178773))) (node (node (lf 12684796045) (lf 83569997725720) (lf 12684796045) (lf 12684796045)) (node (lf 40136939708425) (lf 139652607492186) (lf 40136939708425) (lf 40136939708425)) (node (lf 134155788124324) (lf 1103458883646619656) (lf 134155788124324) (lf 134155788124324)) (node (lf 3195211) (lf 7010510420318724866056) (lf 3195211) (lf 3195211))) (node (node (lf 57727112241189) (lf 1008906378532012072) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465227) (lf 8486529194683838267446) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 134702523645972) (lf 974965) (lf 974965)) (node (lf 3375485) (lf 882806691430170636) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 954846692946640920) (lf 891794095449096212) (lf 1138823)) (node (lf 95668988559498) (lf 139646432968744) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396576851988690042896) (lf 1035937872303685690) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056403) (lf 138002265882646) (lf 2056403) (lf 2056403))) (node (node (lf 1269899) (lf 9328656442) (lf 891813892429758502) (lf 1269899)) (node (lf 101717107957927) (lf 918828887084367916) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 125351439925312) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544365527102) (lf 1103500667370799146) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 954846693886673028) (lf 126453166194790) (lf 909834883848290372) (lf 954846693886673028)) (node (lf 55530505183301) (lf 15301640250) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202833862815) (lf 1144026463994724428) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 16845176912) (lf 3227943) (lf 3227943))) (node (node (lf 1843353) (lf 9150503878454858579992) (lf 1843353) (lf 1843353)) (node (lf 119310502125705) (lf 981884780365168694) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720617126) (lf 1130512367248523272) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359067) (lf 792708308187611144) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 126453166161960) (lf 108857020432406) (lf 1409392645)) (node (lf 792728653582860428) (lf 1026937269984591912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51132995625029) (lf 1035947767908483130) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523800679) (lf 1130512368456482842) (lf 8523800679) (lf 8523800679))) (node (node (lf 385055) (lf 112159514787904) (lf 792726999885283370) (lf 385055)) (node (lf 34638576050203) (lf 7822338316140471222316) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 8043735289215570313288) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 134703463465030) (lf 3227907) (lf 3227907))) (node (node (lf 119307280490633) (lf 774702703086764056) (lf 122052770775120) (lf 119307280490633)) (node (lf 117111478853765) (lf 116561655005256) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401323098192) (lf 1117009263874359380) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408183) (lf 666607518621007880) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 1143997876692402200) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1144014369366474806) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609002) (lf 1103473177566429196) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424613) (lf 882780299124572168) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1105927) (lf 14228185172) (lf 882790194729222170) (lf 1105927)) (node (lf 11879702695) (lf 136347495776296) (lf 11879702695) (lf 11879702695)) (node (lf 9003002017000365523092) (lf 1144050653250650170) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264583272) (lf 1103489671851704356) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7600842271574581133446) (lf 1008916277022687304) (lf 909831590682116158) (lf 7600842271574581133446)) (node (lf 69823216672815) (lf 981879283881033772) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956382669815962) (lf 9371954905720602493000) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 138001460625470) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 125354526933016) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 119860995244116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1035953273856082082) (lf 1144037459111002208) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178821) (lf 8191047997842755108872) (lf 3178821) (lf 3178821))) (node (node (lf 88859811084653856798556166) (lf 14630469672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 8265096208204882935862) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 134699570495500) (lf 17114718439) (lf 17114718439)) (node (lf 3391859) (lf 74773770665992) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605864921497911300) (lf 17046790270) (lf 855785095276511268) (lf 79791760605864921497911300)) (node (lf 11879702701) (lf 819749694074175532) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332425) (lf 1026937269984591936) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711434936395595868) (lf 1130512369261789222) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1812111379) (lf 1008922874092453972) (lf 118759604551760) (lf 1812111379)) (node (lf 4765294659) (lf 109963377180726) (lf 4765294659) (lf 4765294659)) (node (lf 1810645) (lf 9371900864724097204300) (lf 1810645) (lf 1810645)) (node (lf 3162391) (lf 134703462613062) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 1008889885857677336) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745223) (lf 136354475212896) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 134699301388296) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 747672310303211528) (lf 3342667) (lf 3342667))) (node (node (lf 26940786647049) (lf 1144014369366392872) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 1144014369366818870) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 1130512368053829652) (lf 974931) (lf 974931)) (node (lf 3473789) (lf 101164465848332) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p35100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aae30a861f08f51d065868b230e8219e495552b3840a39228fec25f23f94aa68d7853c8e831d0459151ab8c72197a3a0c741166d1e863fd87a0936319ec5b986150c3e140c28392b316f91d1e33c8b928e8319e41758b0d172619bc14382c50e8e1fac3a089e7255246ac0fd8ee6935b140c33d86150cf2187c4df89ad0a0e26c4959c49f08e9470e13885d10bdd1d0e8e18742a54f1fac3f45231a45248c23c9c7fb0f25317610f8e9497ff2ffc9538c5ca56319e454c8af705a62aaa957c5a318a5498e032920d03ba498c71952ad9c6238ec31086151c120ac414b8ba717ff19e45ff92ab859e0b646554bff8cf22ffc1698bbaa5534a7c8e3c2f5238e1d0a953c2d5174d4a9604f821d043600b406c91eaa547168c8ae52a1806e00e46e481691bf54a7e14382d905892016403880523a54a7671985b91c8145be8b78d82a537105429752998606004a94bc59308f54a560819218a52706bc0e6529184e24a3e34085f4a3db050c8f652778242040407e8deaa47f09c491f4e539ca649dc6e1528d81de0222945c67b1d36469474c52898fc61c7a943c0e901ca35e2729c22b044a394a942c7e30dad4a0e33d8da1234a367a93ac06503f249d2940c063024549fe33d8403080e3a048d28e7ea49f018c927527d81da030293dc8070e8549e633d91a51e0149de1118dbca33301348cc5275807201ea939ce810b063bf2938c7f50dc1482e905827aa2c3182433f91610fb91b46368869ca4df18ac36891d2a4db1fd43955253a4a61c7a935c6eb0fe61b7a934c0570171492e3428683009601340bd46cb8ee6030436586f48d831bbc06046b981821bac37786b90d821b4c3b6924b00fd499e060835b0dde49963f1876ca4c7069c10f5261835a077a92fc30306bd4976016821ea4b74694782525982024942002c07b000a048292ad2550181494692880c0a4af1f8c38152558e06494e3f186eea4a31bc48ca8120a49f030437786c10e0604a2926c17f03063892925c00906b5492604b80991c65491e2e98a76a48b1fcc37f521f80c6487a921c06b054207a2920c7d50e2548fe34085f2a47b06dc10f52158cf20a84175471da42a1c72904d2091e4148ee0bf8120a47309ac156523780d2022291ac7f50e1d48ce2618154a4631a1412082450142099c917c1b1043d48b63f98768a4570fe403381830ef7030437786c10eda0d62362c70f0d7b1fd4376400b82aa1c3c38986bd0d8a1bb43bd80c100160ee2914c18d0cf2489e13082eea44b031c14152238cf248860c682eea43f040490ec0c10dde486e3608703024548660c891ea8e431c143ea8720a42f048403d86ff242b1fcc36946f98fea1be20eac0a103a94636051918c8d8f1b1c3915213a34a11ea908c8090f9f1fec3e7520f8e46030436386f283ab099c10d41cf839e006c0ea520d835a077213cc2792417030439c87f30dd5482633d80ed04f21ce435c86eb01820fdc1fc9204a40f19ec2028401240b3c2c8d28f16a40709842f75201818e032417951ff80d609ac8fec1af03d1023e034808ea3f701ac13581af03d547e631c869b23ef454c32e51f5803a47ce01881cca3e318fc8f7c69b0da3201436887f78fee19fa8f6c0f5011147ae33d91e9813e05828aac63922a9479e30f861506da104423a51e58d0217b2176c61f0c2a11da175c2ed01b20baa8f1c67904de17a48f0c0db05dd477e35685df0d4d477631a833709fa11628edc635093219aa0dcc1b9037618a28ecc0b107e5475e18c83f2a3ab18ec2d4865ca3a718e48de51b5a36a1d0a366c7e90d9a1d5c17a51d1851a00ca8e7c657239b18c43588666a39718c415986b10cd547260da8032a38f1b443a951c58c821a728e1c6d10ea60bda14ec2f7053a1d4c39ec8070e79470629d87930ff61ec28dfc6350856126c27f811908b546f6338869ca3771b343ab51b989fe1a4a8dbc369062d198631586608f2b1fac3ca470b8cf2191435346cf8d9e1c2a3cfc8070f3d46d640387e4a36703e414151b18c62199a8d7c7e90fd61eca2b8c6330ae146b63558668a357190416a829aa3530064017834ca34f01a407b808888f30c3423c51a58146102c18683d0a347468c7ed837b1f99468e8ce8fdf06fe3f2a8d0c71d0fe61ce28cfc6490cd946761c883791fa1464e8c98476a33701b4329836ca33301a407a813701150006004800500020fe41bc83590246465e3b791958faa1c128c9c18f0c9e14ba8c8c0d101ae00ca8c7c67f0f7e1fac3fe41b5836606d43144dad814636b48c6c40d07a1462e3248666a31317b42fa8263230f105406f518589f20fba8c1c6170c4611d28c0c3f7084145fe07a806922fb050c044517b81ea01a40a283a1011545e609d84b6a2ef13e41f94c5d8cf231728bac06901ee02328b9c41d22e31da43f9878888f3028c20583c888e711e430c8472a2df36842618daca2db19fc17a87f90ff61d528b5c63d091e19828b4c50122cf0b2c349516589ce19d41d985c722c7131c33f879f22c3201c3fb515f84d2086a8aec62b0cbe159c8adc7e70f7b1fec3de515989f21a4a8abc67509ce0ecc26544c989c613228aac65f0d36454e3f29151900e20128a7c6230c3216742cb826d03d1453631585b50916198a8a5c62b0c7a19828a4c42f086200ca8a3c677050e0b3c161420783b6081a32ec62b0cb9) (ReplayFast.packedGroup 6 0x364066850b24c61c8c3d686f30db6062c0be80611c86392407583fb072a0304001807e91370a5c0c7889b13e319e46488bbf0a0e06645da40758cf601d45cf4715a4264bb4969818b25da38ec90986210c2a0ac406c818f25b214144f887151dd2036c33c80d90bd219ec30e86151466167238ac18b1c76025c62e817d01b2018433d825908121c5496591a103be1c8c3d686f30ee2030497780e31dba372426192c1191a16e474a51a18cf6160c76d8a33a34a3b742618a148e2b096403080e925a109f68d0827c8a0b062c06c8505031e1c549118e3a8e2b141490980d90e2a07f49118ee68e2b036428292d92426036c06686830cf6188430a92ed056227c438a824b04a24b2c74a821f258200c46e483d11dbe0fbc76e83d9098628ca754d2331db91c5662e810100c23aa40ef87230f5a1dc49778edd09861c52977c0db019a19ec8d283d11db60bf4202835e9d53036c06c86790af217a4774857f1dcd1c5604b817d0e2a05523efc7fb0fbe18224f8cc5d020205f403089f125d207724f8c0db01b20334341867b049609447548e95043e4b040188dc907a23b7c1f78edd07b227c2976c0d924454ba639187ad0e0e04a296cd2231dc9141690986210c2a0b3414b82b10a0a063c44d928c8dcf025c12b80d9019a018415f8ea3043e086c96081a7044237740ee80e3006e029c3738722a51b19e44ff8bab85a627b244dc1fd1e4d08460d682bf04420842285c18f1c8d14165ff829725b2095c0c580db01b2185433c861f0a061414285869705a6392c2f4847b06ce39245cc83951c85142e33c889b0a06062c0be80610d0619ec30a861f08f64694720840107662f7428580c1249e1bbc00687e30e3e077494683ee8a17062c0758e428a0b140c96c817d0cf6185433c861f012e0404261807505a606645fa8505249e11ec07591a51e1901d608080970a0605f430a86790c3e2eac2858507249e2e840cd8475093a25a403a8b98a427062c06c867b0c42185430f8e312446063c1588e7b1d124ba490992eb8cf619e496c82cf05aa3112974c18f1d1203649118e7b0c421854158818b1c62036c066867b25d239d410f803107a23a042618c918cf619e45d98c9105b2301a974c18f1d1203649118e7b031638c433d86150c3e0afc60392138986484c74052e780c207d401d807a8e774a1439d52e5843608849714c5d81b203340d381ad18b9486e0a9921b0e214b8e01b80a69ce73a9c8d58e72a51b062c06c81f903ea4a3471a52e1814e370296fc0db01b219e41ff84031e0a3ca496ec5930bd14b6e12d8ea6a42f02dc121400580c200143d6872303ba00340039216800b018436d87070009481e2049206a4a7494c0f052d98cf619e45f692d785a62e7a96ad1ab1d490b8606082e10de21f543a752d383fa3b9a968c0c10dd61fcc39c827ca59f4b046db52cd8cf610042028e1f234a3872965cea9052e384a35ec01301821af435d522f814248ba964c2630bd14b1e9638e4aa35706c48d552c7857e3a9a3b1c7e30ec54b160d88240a5871d443b952c1813a08cc10d526ba4d6030295ec1b103994ac615f86c581821b140a952ad84c617b291ec0a1257d48664df82faa37703cc14151ab814208c410e4e5980c2038c053807d1cab4a143714e53820204826f7c2bf04211d1607c87449bd701ac8fe49b18322489a3a2c18b23d60084016809f0c4218549148deb05611a763a080710d3a1d144d88dee9c9f0b4c5914def813e1a143108615031647ac0b2802124620ac495f824101f237ae12f80df0e8e07aa4bbc62b23551d1e2f091e48e8b1a74038809f031647ac0b2802d0e891a76038869d12ee383495289e70e82188430a816502c637bc0968e5912c606746f582b11cba4ac472987471ca937ae91482a11caa07e4727497780e21d044bb81cd1363188430a802d035e486415849ad84ea0bea4bbc09f0cf600640c581608e4f46ec393474784be0a0a34ec69d0e8d1fa616982f48d3b279c101869d0c5646ac3f487eb0eae07fc17d8b368d3b279c0ff869c8e8b1a1412282430e5f097410f469d8cde19e45c98b91164626c459b82fb05a61d543ad87fb0eba1d1440882c50c021a7237fc8090ccf1fec3a240738faa1cba038d28f0dfe37ac0388069009a03dc09b808880e3360c4f38667245225dc0388073025638ec4d680610dfe37ac956825f01f20a0c110923d034a14c42a1816d1c86391c6dc83fb0846025405392bb8f1e4ace3a886e8a47b38240c286150c3e03340c7923d1c8e38cc924825308f61d04149867b234a390420080c10dda1bbc3fa87e30e561c0c109800d025126b633386ff1bd6279c33c807912ee098417781951c8e38e40a089ad057925de37f8deb0e82188430a8e3b12ee050415549778cf225da398c7310dcf1eb4373528d9c5e49de07982390505199e37f8deb0c1a185434086671c72391609c82bc8dff1d0414989e7021a4a340958e390286051c7048d831c8a018c01c92bb1c764ab40c292770dfe1fcc36992b31c6a03e412f8283257a01f40718db9047238bc1018e48a57b0e5c72452bb854248a495d528d821a4af49468d82937f4a9c3ab4977937e25dc1698982a51b01a4342868302f6492c94652bf836e099410f52bd92c604b470452bb9c6207e471a52b984be07a295bc65f256b19fc3f387fb0ff1)) (q (ReplayFast.packedGroup 6 0x3cc2fa526183fa498292dc3fb00c20df41ae522b801e0d6262ec4c30306025c0a8929d0e9f1d3c94541519e1a3a6c1fd80a1257e087c37a81a70362496a0a7c14f02a23174915826f25323b92915d29925b1482601280de98bb482404b867b2456028c20783d105fa4b1c123826f1dbe317496752c7a456028c33d840f079a1a0c1e8830707e60094963522ba412130c76e826f24454826261867b057e48ac011801f004a035406b821f24114b469148eb2a533025c15f8ea301424afc134929d043e3a2478981a70362095c73681f500763c6c030867901d60fdc13c80c10af21bb42f487f508261aec94c8f04a58f000c05880dea457130c0a78097057e48ac96680a1257e09a410f81a70362496c94ec0a104d2087c018867b081e0f4292dc0610cf23bf47868e811cce104c07583fb04ae07d42f4857904f148ae15f814f0e9f1014261809700061a0c33d86f50146103c1e683d100620bf418383f30e9e03c464680df242709a474e46f580c23a6c78680a1257e09a407586f49d1f16742f44c8d812e3176075837d24551d3e123824d01be087c0798e8e8deb087c1be8e810362095c73382df818207d401d80758dde4a1403f400383160b7c0758e4305be03ac00180db01b219ec0c6818f18ba49e437a87050e9e32347728f131e520afc03a4c8d8e9e1bd416f80eb18ba49e40c6867b0cf232346208c4524261a5c96352138006036406d82df01d631743828f20991b063416f80eb0e9e0afc76f474f80060b7c075923d1d391bd662e82df01d649e478684c305be03ac37a47059c363c0216fc0030316036c06c867b05be1c1471f91a51c36484a382c2df0316000c91e924902fa036c06c80610e9e06340c7870525a2030437687f50e1e0554646929c9dd338ac7748101057e0562646c15502ae040415f8e18972f386470f8de71d511d3e16f818b000648f4924817d01b6036406980cd00c219ec0c6818f259e1c1496692d1057e030437686f10fea1f54387874f24b632348d28b9725b738942618e1e991b48f496682bf0cf63c2c78284c30d2e3bf417183d10526323292dc18b000648f492480d901b60b7c0c6870502fa01840c792d101821bac3f98789019a19ec70d8f091e0a3c041ca84c3083e496c77e52d39c56100c70f47058e0a094c12a8edb1c363ba2382d23d1d2a3a6470d8704a5a3036c06c867b25a2481c78292df14654b4670d8f0507f63c02902c67b24094b3e33d8edb1dca46942618edca59b4a2c2618ea2a58f16e476e529d82023842931c6970a21496e1e983cca46704b40915213800648f40c5869d241f4a747254ea98b720efa382c25325b50b7e8f282df080a0fe437ac18f1e350b7e06d867901b217a42bc8003031648f4924817d019a018433d8ea905be3a9478f825306fa030490786ef083e1f8c1e9876d079a0d6c1818f1485bf3aa406d867901b217a42bc818b000648f4924817d019a01841c1920f0dea0d74924817d01b6033433d86790eda1dbc3f187d50dde1c1406082531c663a7420f8e1107a604041e681291d360b7c16b84c318891bd603080db02fa000c91e818b2492036433c85e90af23aa41c1818f1d46094c06086f5258601841ae520f8cf61e343c787e30ea21db437a835b01820bf4181825324130f4474d4ea98006062c7548e3b242a38e2754cea9031a3b9a754c0db0cf203642f485790316000c91e924902fa0334030867b070648240c68edf1c3204041ae87690ed61fcc3fa87890e1e107c1e983cd1d5148260c7818d1dc94686942878c9c3719e496e4de784a60afc007801102b20edc10b4c8d806207a262ec3570c2a187c0c7847a977f08141c186b980c21ae25cbc10102a528ce8d28f12801b085c006815293e31bac060489b81b619e406c85e90cf6187430a859d1e3646941fb8f128e47492471981ad04f11c5637687f50e1e0552373c4011e19142e1be84228a0b141412c825b1cf5141674682571dd10b8692d8f128533088413d42958b063a0a0f0c299052a458203ac5b91881000e0c78003031605f406c80cd00c238247078e25012e01d496681e11c22087c0d88e0d03ea0b8471582590a0a09e407480e3259e384a282c57f1c510b86001818b1c12063c71280cd01b603640f08e11043e383c0d88e0d03ea4b3403a809702fa018433c85e90af2141413c825705c109e690781de83c3000c0c78e25259a383c03a818b1c12025c0be80db01b2018433c825104f238ac2f4857903c2077c39187ad0de60304282c0eb1c4109e60018e0f04a2063c71292cd0316382406c867b0cf209e470f84c30b72353c34b82e1a446386213ec00f02a909e603a818b1c12025c0be80db019a018433d91a507a2387417e83070b06386c01e837706b61dac3b687f50fc61aec3778013018203fc0718de702da36da0f0c1fd1c5101d606c80cd034e06b410f8e108007188430a92130a0a1c5416682b100ea0a5c44d8003031e27c475986e7172d01d690985050e2a0a5c3108615059a0ac444d800304ae018407481e100ea063c794809704ae09e475182bf13d909e60be80db01b2033433d821f043600c411083d104f2100c789407580c2095c14b889b01d207840018097031605f406c80cd00ea09f434b840905c109f690492c70442086a0f0c0db01b219e42f4857904fa0782001c2570316) (q (ReplayFast.packedGroup 6 0x15e49348f1e8b77104420a8f0a8a17049c12980970302018406086ef0fc61db437687f50e561c3c15f850b001a1b142dd83588d8b0df478645bb8e1e025c2dd400d857e094c0c080970b7200322ddc00f02a5142e34085f5024e094c04b818100c2030437587f30f1201d4001867b0cf21b1412f85bb1e2e10542978f0d0a62142a2ddc12704a6025c0c0806101821bbc3f1876d0dda1fd4395870f00ea379c11385ba8d8b0d5c03a861d0c2a19e43628f17082a1ce61318e8e8d8b049c12980970302018406086ef0fc61db437687f50e561c3c03a8de7044e16ec1318f208b77018433c829906be15e42f48f2085331054790422780c20a62093c18100ea025c09383af044e16ec94e86c5240a0ff493c46c5880e0fe479045bb875e4a2c1fc8e9c844f19ec20680a307a20c1c17e8031234a0b3403085bb257e4a7410f850504ba030437586ef0fe61f8c369876d044e1b149268e7e8d8b01841ac835f06ee160c73e45bb8cf619e4001840d0a5e14c405183d1060e0bf41e683d3075e4a2c74b85bb06ee1da43f98789083a3a72093cea7024e0ff42018f0c824f3a9c12d818100ea025c03080c10dde1f8c3b68703024e48f474d86c51d3238440808467024604c475046c5a47a0c0c2ddc0611d3a0a661be8358824f3a9c12d81811d8e36f436280750302096c04b806101821bbc3f18703024e077e0308e7f1c1e0404233812302623a1a093c0a104b6018406086ef0fc61c0c37587f30e720b3475680d5249a119c09381f903be0a6410e41df8dde1f8c38f86eb0fe61b4c0308031034e06c40ef81dd0af20a5c8f38e0d06de16ea093c06125963ac47098131024d493605086ef0fc61c7c37587f30e72096c0308eab03f24934110821d034e077414b8e1ca49b096c13d4ead8142000c342821b043e088401181b1048a3ab42088ef781e2037a756c6eb0fe61ce412d8eab03f209ea362c25b012e060403080c10dde1f8c38f876d06ae1b1474092731d5a07e40ef801106bd1b1604b806101821bbc3f1876d06061b141ac837d1d051b16181806101821bbc3f1876d0d8936f6050809700c2030403a800304ba46ac379821b043e088401181a71b7a3bdc909c4111df703e406f4ef78dd61fcc36f80971cc6373c01d80a69b7b025c03080c10dd61fcc36f8dbd00764b84030858303ea09e26dec6eb0fe61b7c04b92e31b793b1e12d809703023bdc73a4ea780ea3b1c78b8ea707ee3c82753cea701424afc74682cd0a0a060404b8eb31c5539ce37787e30e3e3a9c05092bf1d1a0b3428280611ce607d40d481dd052e38aa763c181012e000c33d8679082a14bc2988efb247a09b470d8e9924263b1c752876907061fcc3c484231d39001614b8004a42745c477e920987ee3c028b8c3ff07f23c3277dc0031d6e4a3a77bceb31c213b1e33c841500c21bd4181835f06b215e41be92130bd13ade33c84150302025c30e861504c617a42ce806d01f2037c0508e9b1cea3a74708825707ee3ace0808d75852e493a5dfc5a10b06315a379c25d25811b162c1835e8cdf3b7c2eed2151d8d16ee01d807e898b03a40758edf24523aba16fd20907a1089e0308e8d1e163adc77d81f9007a0ddc03f421587a6107a0a8c0370155053e06086f30f5a1f5c2ee4075a3ca19ec0a8814f0146469420783cd07a23c141e982fd060e3bdc01e83771e36025c03080eb07f20854123826304da09bc7598e891dca07e40c08074842b0fe407586790bd215e420f91711919078607483ff177d053e0a88f13097e13146ba814f012e01843378f1b01d60fdc10a824704c609b413782691d663a247728ea303f206b40c080c10dda1bbc3fa87e30e561c7c9058217241a089c2dd81e0842b054478d82150d8a3a8c92686790bd215e40a88f1307ee03ac04b806124c23b9416f874f1e0a386c7448f2704a206b4934c1fd04f11d3e1fb806106061d3a930c6790bd215e41fb80eb012e018412980c10dda1bbc3fa87e30e1e1cac3b6871f1bce32347828e1b1d1249847934c8d80c21d3e1be835a8d8b000c34280a10436087c01181b101be0a04260c0af048908560a88f131e36085477280030cf20bba16fcf1307ee03ac04b80610eda1f8c37780c104924b4210ac15108263c141be80cb01a20fdc075814f012e01840c082df1d46094c06086eb0dda1fcc3fa87890e56107c1e983b307aa0f6410a8ef71bba088493442df80c24afc10f8e890362095c16f8e6c897b03a42028581177d05460a8826f048e037406784c30cf612f49678edd1dbe0f4417e8c8c897b05441368263048e037406784bd0982130c0c1814f012e018433d86c50e9e46941e683d107a60bf418392991d063abc7808ef103f203a4202803d06ee01d603a80c0a533060c04b806101d60fec64680c11dda1bac1c48d738fe61e2420f474f80c219bc6b98f0d1d5a3a0407583fb035a07e406082790dd61bb437787f30fea1f8c39c872b0e3e09ec10b81dd0b92154c0f046c582a209a406a84c303061d3a0a8c0030d0619ec340929902a2028c362415182a2130c76e9229251d4a6630a861f18bb104c23d415180061a0c33d868102a2028c20786c5879a0f44012929882a3054412984c30306053c04b806125b63c3408080eb07f61b120a8c4c30306025c33d815118ba028c207802507a14a6606f830707e6) (ReplayFast.packedGroup 6 0x1eac37687f50eee060400680971d0e39ca287c0970302018406086f10faa1eac37687f50e1e00340078159057e38347478e7284fb1bb43fa870f0302003404b827d1b9e143a66bcea91d45143e33d91a500da1bc43ea87ab0dda1fd43bb8181001a025c00186791ce6398c34b850f19ae14dc6f0928b1d420ee41cd83d51d2d244633d86791e0a3c2c34b8c4512220afc74c8de184ba3a9a008c00d000619ec33c807704c617a403691a50af23a9c0088de11d1639d41ca82bf06ce30626f0c181001a025c00180610cf6095c06086ed0fea1ddc38a83951e2a3a941dc83d9057e378445580f301bd1c5603080c10dd61fcc3c4841f000e07f40fa8f151ce20f6493b8de0800f018406086eb0fe61b4c03f800704f100460c0809700c2003c0088e750e2a094c0604ea78142086c6f3c28101bd1c5600680970e2900460088181012e018412b80c104f21bb40fe81f50fea3c54738870f0e56379c96a4dc1824e370476d841323c93a8e34b8f129d0f1a0c33d86791cc61a5c287841b0772342494586f307dd398e7898ea307721bcc1ec8ddc9b83049c030800d1b820fd404b81810a0a030473186f10faa1eac743818107ea3834747d2631c493a1e0c083f51d12498c7464e638dda1fd43878181001a025c70dce731b9f0afc0ab427d8dda1fd43878181001a025c13e4dc183020fd406e80d1012e103c2098efd1cfe095c06086eb0dda1fcc3fa86df0e1e1cac3bb8211077200246f387739d321bcc10d8dcf044202aa108c2570196034404b83d307aa0f647768dcf0de6015c74c821101711bd60c0809700c200246f3807f1d3207d48d58e62824f025c030835707f20df409380770a0a1dcc77281830de91dce1ab812700ee14141be83f9012e01840c086f581821bbc3f1876d0cdf0d5c1ac835d05fa0c0c5ff92731e2d049e0938ee51cf6060c8f283f9001a025c030840f1dba0c0c337874f0b023b9a337c76b0eda1fd43f187770dde0ee406083d904a213166e486f31d29049e1fc809700c20604093850501821bbc3f1876d0dda1fd4387818106fa0fe4006809700c209f41ac4127881e060406e80d106fa0fe404b8061024e030412982570dea39d418186f304360d646e082210ee60f649598150824f018437686ef0fea1f8c387876d06b201d60c0800d012e003c1818159057e1bd2006c00d098a4a3c03a800d0d8901d600681270cde01d4709d1e5000619e4136850b05de3b6a03ac07523c930b676d84671c323b8c080817f0262487203ac075001a049c9478bbf8cf619e4001868300ee098c03691a5242617a404e8367245237241f78ee71dba0f641ca88d68cdf19bc947473984da2efa337c00d0e7219bc39c825f000619ec03a8679024e14bc298806106fa47945dfc3f90cf217a42bc8bbe8d8b48a476f4295880e0d5c030829505fa0c0c5ff92730d8a0d725ffc67b07a3028c1e84295880e018414a835e977f1adc1ae473986ae049c36bc07723c91ade3b487f3084b1e2421143a586fa01841818358842f174c616412780ea048e20a91e4801b01d4001812301c203a407180eb1d5e02f415f8dd7013a0034037822724f201bc16686210c2a3c047868e211d0601b41588297042e2e9c2dc8f2080df1044780400d80ea048c07180eb1bae02740748eaf017a0afc070800300de19ec30e86150cf20d5c006852f044e01dc0938f210b420f3474183e70a86160c5ff83a5183d089e035825f01bd003603a840d0019049e1ab80771e1a3c842dc8126817b375c3798e9c80ef187430a86790e71003609180eb01c603a405e807500c20a647868eaf1bae0c0c3798e9d057e16e400687f50ed60d6403b8a0c801b1c3c395800c824f0d5c30e8615177e3a0a091c075000619ec33c8123081a14bc1138127084a0ed49474425814619ec03a840d07a20c1c8d28eed0cf2000c2978531004a0f341e98e7f0d6e085c755927903f200f4030838900fe1b5c3f1878d08491ade33d91a5075e48141fe8f00824f089c33d80750cf2000c091840d0a5e049c340840707f23c8435b83b50be91ade051867b081a0f4418382fd004a000c10b86b697ff0e041bb8ef48d6f025c0308e831d5e3bc40d681f9007a0ddc03f86d30fe61adc00981011c41089e33d80750cf2000c091840d0a5e14c405183d1060e0bf41e683d3234a049c1298181012e018406086eb0dde1fcc3f187890eda089c7769279071210721dac0a30cf60f441838025079a097c06f80f322ed089e030822706b20ddc7784123824e0afc0c08075012e01840919171076a3bf42338e1f1e220404098921a8a1709b470d43b5824e048c8b883f5057e100c1fb83b50a163c8413687048a170b34310861505622ffc60742178c3a185433c82630bd2484c2ce4123824e094c0c08075012e018406086ed0dde1fd43f1870f0e561c0c2858217001a3bf470f810108ce048c0988f10842f142c0938253012e060403080c10dde1f8c38186eb0fe61e2403a85bb1cfa384c0ef82171c1a387a709c67b0cf2000c29785311c264a3a73ec0611e1638ac2338101024604c47924e1384be1c1470d8423072a3c2210bc67b00ea19e400185bb0a5e14c40938253012e060403080c10dde1f8c38186ed0fea1cac37587f30f120afc0ef81ad042e0ecc70691811c4138360c080971d6536f603086790bd2)))) (q (q (ReplayFast.packedGroup 6 0x98c0018efa853319e41318157024617a42bc80bd04a6026400680610cf60d5c1fc837d00ee0a6428280c105b61bac37787f30fc61e243b6925b083e391c78983d3013e0f320abc00d01c603ac6eb81651c85048e00684150a0a104c20783f501ae034405e82530132000c030867b01821bbc3f1870302460edc0ab8e4302c2388407d81032466380a1dbc00d0006018433d8e3f02c2387401680fb020637fc096812105264ae20abc00d0006018433d82db1c82058470f80fb020648cc7004123817a026412984150a0a0fd403080c10dda1fd435d8413081e03441db81571d06048c78643b78132003434e800300c219ec71f8e7f1dfa05840d683b701f6040c00980391bfd055e00684150a0a103c1fa80d1000619ec16d8e411d02058470f80fb1ae902f6131800d000602f435b923d1d3a38cc0ab809f0bba19be07c82268bbb00347198e110cf6027c0018161020637d409680390d3a018420784130cde1774362c3b700eb0df403a807c8d7348b436946b7817a098c00680030cf619e435b80770bd201b41ab91a50af23a9c9458e9d1c6639d4752809b07ee027c12b83952426141438a46b7817a098c068840f082a104c35b85dd0cde141412b8122817b038c07580bc8247026c1fa806101821bbc3f1876d05b6048c92f45dd801a000c33d8e3f0bba3a6235bc00d000619ec71885dd1ce919be00680030cf6390474d85dda4ba058216dc00d0d3a0ecc16d4505830a062471242db81360df4030827d818235cc37540119d3646ac733400d802203a40758eaf2452000c006801101d2038c07585050cf6187430a86791d5e3b7c79080bd057e0b6c6208c451e3616e42e98f0d187e4694206827d0b41175e91a876a8a0b004407580e301d2038400680030cf63abc76f8dd7017a098c15f809d1152077c06f43b5a5d63242170c2bf052e2e7a008c011251d01d636987f30ed20d62008c0030022097c03a83f502ae0b840ab83f507fe101413ec67b0cf23c6c78683b50a5d055e1fa867b0cf20fe41fe83f704fa4814297850b076a3bf203ac07502ae060436242e18e0a479216dc67b0cf20afc34b8c4482af01d400885dd02ad084606083bd0dd9055e03a8011247a003403080971dbe055c74e407580ea06040bf92291c3101d6108801100ea0b3470980750022084416d91e5242a0a6476742db86ae185430f850308f501d603a91e50422004412f923d00d60034001867b0a163b6c74c82bf11563bea14cc37d0006018433d86790a5e14c439c4075a3ca0844008825f00d6003400186830cf601d407c80df013a028c6e483ef1dba0a561ec88ee80eb004412f82110cf217a42bc806b001a025c00180610cf603e406f80a31156244c03a82db018108460ef91e482af0afc12980c10dda1fd4387815683bf104c20a92aa80eb1bbc3f1876d0dda1fd4387874f191a01d476e4011800619e49138010824f494c060406f84a24832008c0111dbe004400680030cf6188430a867900de0fd4093821103be3c048d282b125a63c8493f829717da175c5f441df880e3c82093c3f50cf6049c9038f29080e100c5198910824f0fd433d8077234a1b9c78d406f83020044006809700060184093806f0422141406086ef0fc61db43818f21052a077c093801100de000c00682110a0a3834710406f801a19ec30e86150cf2104420a829900de3a0c2d08583187e35341698c8a824f060404b80610022049c337850501821bc43ea87ab05c23c6c0c0800d24c519be001807704c601b47538e831d3a095c0d68dbc824f0604008800d012e018433d867901a20374093850501821bac3f986df1e363c8434b8c45057e3a7497280bc85c3060404b806101821bb43fa870f001a386a093c1810022025c030840f08263c347418f010606095c06086ef0fc61db41af81238b023c7a008c011024e048c1fa83f907fa0fdc5df92048247049c00880970006018433d8679024614bc5df85310a0a30b41be86b705c116ee3b583bd8fea1dda093c011001a000c09383f507f20ff41fb82112409049e0c08011001a025c00180610cf6049c108850501821bb437787f50fc61c3c39587770eda1c0c17083bd1cfa077c03691a51c1a2e5c6f08ec68a1f028412e80de877b000c0068211012e060403080c10dde1f8c3b682e11cfe383470e43a581460f32170c06106fa19ba108c67b00ee098c03691a524263adc15f88aa824f0604008809700c2104420a840d0a0a030437787e30eda049c73f83a51d01049e04b818100c2030437687f50eee1cac37587f30dbe103420880dd01a20034093837d0b763bf410883bd077216e40048772824f025c0c0806101821bb43fa87770e561c3c37587f30da61054208840d001a049c77e82110dea0ee2093c0970302018406086ef0fc61db437687f50e1e003409382bf24560562093c0970302018406086ef0fc61db47398ec70b0646ac35c874f03ea399a008c0970cf6049c6e0827d00223b9473d8edb030601b48d291e5000619e413185e91d4e15e47738e95072a094438a427d8cf60fec1fb82e080233704093800d000619ec33c80110a0a2444036827d1d123a3434b8c4512260afc73a825d1df509f633d91a5012e060403080c10dda1fd43bb800d0cf209f42878dcf057e311466b8181012e003437687f50e1e3ba26e7c6f10faa) (ReplayFast.packedGroup 6 0x88411292a51b1d0036006806b0016027c33d818b02c200b43a292b8806b00bc1a9400d8016027c33d818b02c200b4397867b0016027c0c581610032008407c86210c2a0ac400180bd001a0b6c6cb400d8cf6027c0c5816101f6006401080f902ca05343a080770436022409580c1052a00d434183ef001a3a6c78b8e1f1e1a374c04c818502420ff40739254852b19ec04f816101f600840a687410d06098c06f83ef07ea105428281031d36387c7868dd301320b72081c103076903060608e168437000c6ca407781f245f41da80030d06362c6d08d81052e0ecc1f7807682af3a4c2dc8ed6801b0ed400683b300ee0a5c73a85b91d19040e1d9807681830a5c73c407781822eba01ac06300ca383a005c00b247a01dc7208103043638fc03383ff02ae38d471d8e390006360c07a923d1c66094c924806b028600440448e2f006a012c02882231b7238f470480e507ba061414a415780ee002c91e81030006360c03580f7098a012c04481431c7101de03b8ebb00ee002c0018d9701ea01ac0ab42db8112050c75d4077a51e479407c800b00d6000c16d8da1098a012c03b808885b7002c10d80f900d60f3416d84c50096022430a861f028a11da262c0f904be48f4342868307de131400882430505131603586210c2a131400d82ab2571131630e860d098a15cc10d80f900d61a0c31086150c3e023404482ab028a04dc95c845b0746142e0188352898b01ac3108615055647f216dc2bf04360b6c0018d9f098a0c0c10d80031b3e36946d8837b00ce0afc12980f904be48f4924860d0cf6187433c828324ee08846c38573035637bc39687e30eda0d6c2bc85e9082a45bc50285a7187913160018da501f21a0c33d8d7907de0f644528c2922de063c20a8226879b002c91e80031b1e492c001923d1b1e03e4035808902863a4a1dbc1af03a10b861b3847685b70ffc904427986f6499a10dc4130a15077e050915e824f09a42f4412380d2013c04640c18cf20b841698bdc80ef050c761400b80164a3a038c3f724f90046027917e801701c406680d902fa002c71d8e411c62026c03282570022040c72591ab0de6086c2018e2f1b7208840208077052a039c721407787b2390a008ce3104ae0194720809b02fa036c06c80cd0cf217a47248e430af20fdc03b91ab0de6087c7178db9034e07dc00840779c82390c1fb80d901b619e42f48579013638c40018d8302fa030407380771b71030671981ad04ae019406086ef0fc61c7c0f182971c11004607382788017004473d8edd0006365c0ef8071018e036406980cd0d06183430e8edf1dce002c10591ab0de6087c2628e5d0ae60fbc00d83d903ee023451b839d0ac63b62005c071031e02f40088e19020201c476f8edd0006365c0ef8357259e002c6e480778096065c8d3400b87ee025c0be80e707b2002a008d1e500e205f406d80d90c42185433c85e90af201dc7408f150562387c14b8123002207dc94689ee82470a5c080825700ca06b4091407780e2188430a82b1076e46ac37983b5031e130c06c80db0cf217a42bc809702fa39b416d8ddd00ee226c7448f1b1e4e07dc031825701ce049a1dbc071031e188430a82b103be0d5c00186830c3e0edc1da916f259a01dc02582bf05c20fac8bd8474876f1a0c16d83ef076e0afc170807707690ede33d8e9d1cea370c96683d9052e2f4a170c67b174e2e7c1d98b9a83bf01c406d86d680e3479403881df0142097410f80231d4d0b76073924e85b71a0c1f7867b0cf24b6c7108db707b230a468482d917a50a5693580aa80e301c48f241578286492c0444123a5d2078a03bc4c325b60a5c74440718c42185415880030d06098c0ab80711c7639046c18e311c12390c03480f7052e01dc20980df013a048c16e415784c6188430a82b10d0619e40ab807700da0d5c20985e9052a484c04e846706ce0fbc16d8edd1dbe3b9c6e48ee307b20e4446b42db8cf20a6615f888311720b5444f429584c6188430a82b10d0619ec14c80f701be02741f782db1dba4b3c76f82951b910b6e33d82bf110622ac45988a525b60ecc14b8e808533188430a82b1000619ec6c58d811b2e45bc170415784c6188430a82b100061a0c33d8d8f1d2a3a6c73a8e1100d203dc14b80770826037c04e8893111a048e1f783b3111101de30a861f00ee11ea081d20f00e102f605e825304a239ea05ec1231d2901de20a807680074a3c9148002801b0034715400380064a3a03ac3030ef5000e00191e4801b16e47084003801a000c33d826302ae02f471d8edf013e05840108efb001a386471d867b013e000c0b081031bf604b4950806107ea103c2098edd1db60c0c03a40bd84c60034001867b03be0a640ef80bd001a0b7416d80bd0c42185415883b485bb1a0c33d809f013a028c6dc83ef052a390216dc0030cdd048e12b8e74817b055c131800d000619ec05e8e3b1dbe027c0b080211df6003470c8e3b0cf6027c0018161020637ec09692a10d3a01841fa840f08263b743628eda817b055c131800d000619ec09180bd0533390c04f816100423bea05ec157024600340018299017a142c71f809f0cdd02f633c826302ae048c2f48579017a094c105800d0d3a0184341867b00ee469416d809f013a38c47208e4907de0fdc1d981fd114a23e416e872285b7055c091807700da)) (q (ReplayFast.packedGroup 6 0x17fc3304e1d823a117a70dc5590aae00ca70cc48123ae111270bc43309b1379e13f8de69c271a942f385e51c1938462f380de9c1f26fc17b4e0d8342066406f4e098c9e1aa2701c7750e25380616682f69bff19fc2fd86609bf74ad432e4df5895a47326f7c2691bc306c410c4ddda56a19826ebc7a31ba74a9c3304dcf8aa2170a6e4c09d1ded370e00c81cc9b8313cc26e42e3857e0b8a6dec3a507a20c1c8bb4db980b207426dbcdb902fe36da6dccdb9204e061c82e4db9830a06040c490289b6f060c0c0903c8d731ae403f4db18c660742290c5211b5b10cc26b4da98c9e1a9a6d2c629036a00cc2ab81d29b4310cc277851309ad367e073804307be02aa403c17102de201a6cdc1730d25365e2af86289b2b05d40b988069b2307d40374d8f84761a4a6c5c5190a950c46188830f0c51361e04c82532561360e27c83ea82af0a5c0ab872103b9030606090de9b030c2c1a64d7d885611626bcc5e50d4935d613091b28e3b06a4973871d03b935ce1cf808a99af1b4c1fd875c9923193c35785190d51323601b838907be01f4645ce55015131161c9807d0dba1d042114c4182de1a4a61fc5eb0d2530f607b813d809a04f2616c4e30e1d2fb6131828297d313f43494bdd857e06040a94bd3832a28ca5dfc497085647725d7c2ff06b12e5e1658242946709bc8c34731806e038c39849f187be02a2489c3a1011d244692287fc8d874a048ca86c291f30c141a648a980620d3a44fc26f0bdd226e2218110827b04f491b480190020ba2444c2c122c1220e0da81d2900f15243494803809e48da400c26f0d491ffe32786a48ffb05fc08092808ff70ce42b846a184de1a8417747f9a31e15aa3fac79f098d1fce18283508e63029c39882128fd7495c940430b86160c2431447e38d5e193c28c86a48fc31b4c3eed24525011f6e07a8137009a48da3ecc71f0f0a14ea3ebc7770e3d1f5693880a68e9b195c15842afa4da1d32153c2a70c360aba3e9c037014d04a608081288da319c436841e18136078225ec24b09791f3604c8dee8f97100492f47c98ce249ba3e3c0951cb11f0633891548f7f18c48c547b78c62467a3dac3f91919054604a81508f5f19dc94f47ad80b207323d5c67123f11e9633891c48f3b0e4c8ce47998cf636b203fc06100fd01ee030807a80fb018403e408180c202022e0c6730b81170e33985c28b7f19cc2df45bd8ce616f2263c675098d15a631685688ad718b42b54153812e054a0eec06503b902ae04a80aa842702641094155812e05520acc09702b10d6e033835a814f025405343bb81360eea1acc06706b10d7e033835e86bb019c1ae41e380ca078a094c0630251049603181248243018c09043b981360ee2054c095015102b604a80ac889318bc22444478c5e111a1dfc09b077d197e315865e8d3319c434c42c38cee0b0a265c6750995132633a84c8859319dc16442c78cee0b1a162c6770589198e3158662888b18bc222469b8ce21a6a34fc6710d3d15b6316856c8acb18b42b245678c5a159a0b0c63102c11e3e3f587c88f0f1fac3df47158ff61c523c0c7fb0f011cd63fd87348d7f1f8c35f46fb8fc61bea3aec7f313e11d6e3ae875a8e971d743a547378eba1cda394c75d0e511e163db87b48eff1edc3d2477b8f6e1e623bbc7b70f0d1dd63ed87d28ee71f6c3e5476d8fb61e123b4c7db0ee91d9e3ed87c08d93201c3644761900e1f323a8c8070f8d1d3e3a887d88e8b1d443d747418ea21e3a39cc7510ecd1cbe3d687d68e371eb438d472d8faa1eaa395c7d50f391aee3fa86ba8e471fd43b047198fea1c6233fc8030cfd1c7e400867e8e2b1fe433f47138ffe19fa387c7fd0cfd18263f086088d931f7430440138d92004a361c6c300251afe35f80128d771aec009470d84ce087a037c06500dd1c16080806324751c0e077804b246d1bd603592b88de719248ed46f18cf2477a377c63123590f2605183c88173027405c45738c6615ca0f4c06b03d10f2e05183ca879f028c1e741f180d607c20f6c06b03d907ae03581ea83df01ac0f7421f8142087a10cc0a104310876050821c8d4f19e435346a58cf21a92354c6790d51116e31a845a89b319ec26c44db8cf6136a26ec67b09b9135e33d84d686db01b41b6408b80d2022a048c069012115de31985768aeb18cc2ba44618c6a118222ec63508b9116631a845888bf18d422f408d80d20232334c6310cd119b6318866c8cd718c433544df8cf6137a376c3af00ed1bae00192828dcf191c8e646e1809e45d236bc05122f51b160018da88d6f000c6d0469d8006367a337c0031b3518360018d908bbb000c6c745058006362a262c0031b0d0f360018d80876b000c6c142dd800636c216dc6af0d250a560749274849b1ad42fa41618946462a0abc18100ca0a5c72941038a5e10cc26e407380e61c4a060d0a1052e40d205ec7510efd022602791a680ef48a4005400d8fe61c32005c00d1d86002c0068eba8017002c006818b029a188430a82ab0e8201dc91e867b013e0584010802d03d209b40ab4077801605343108615001a0aac3a081650d0603041f7810280e30254072822b0082029a006c00d0016027c001867b03160584010801923da36846cb809b02c605940018d911b024a1c6bc8d7d049a018c0c2803f00ee029c37087f50dda01c46d240778006) (q (ReplayFast.packedGroup 6 0xdbc97793032279167e2c492db0b1201b480f459b8b3e185c2cd4d8f8b12363c982c3832205363e03690f08b1301b403493050b123e8c47ac39521e920ae31986928b134bdc47a93050b120e541c9806d028e44ca1f4c3e91b1d16261c4839507264c1420d836f25de01b4414881d0cc61f9c3f687e50f7a1dcc8a88589104644cc88d8343096d209e32992ce8b13162441288270ba2177c41588158c721a622c4c63b0a9e16242b481f51029209e036806b0ca616842a685650b8a209a47ac41b25de4c2423e848b08fe123447a8903105213f409c8e52a6134c14034806d26023f32983c0b707e54c161be837b00d23eb41bd837d00d20de47f0930181a6031498053038282115425b5301828e0692108c21107714bfe16991d2a5fb48d40aa521f82fe487a6e0c4f31b8205ac1f752fb8c9e4ba297cc06d00d23e8c1bd8faca5eb01b403492f4a5ef034c062812b03494bd679f837b1e754bce37792e4a5e313a429e4f5180da01a47a8837b1e914bbe97584a725b14bb6358920c8adb17342b648fd89c61b42410c37d06f63f8a39dc06d08ed09ee39d827a9037206c97488fc9037208440d92e908fe207a975c64923994ba6036842b08ed23f647e84870906237247ec8fd091a2362973c021002a047a972c0d501a601ac17782a6a5c70b543d292e185ea4b7e3ad88109f3f07cc7cf52dd8706411296dc38320453d960fd8f64a5b3034c06281a4a5ab1aac0b052d389ea1a4a377c6450ddd4b460fc81f520e94b3e036806b259b15542ce50298d1e40a2965d237003607a2963c6d90ede0df41ac800900f94b0617f837306b13896712811ea57f012c077808a9227014448952b9a3220db2959c41306d935e63568d78a563032c06486a30bd14aae18383c8a54b194435344d189a247a2950c1b903d11df61dd85d90e5e1df20acc4c302b104a60bf8128a53f13cc1e185208e9f03bc046473384261ccc3a785d8a533383c331528d893a152a945c40f062a0f2a943c5190d5e12542a552838e261dd42de527f829a0b1293ec7e70f7a159293cc5df0c9a1a9293ac63b0cb949ce215926f8cae18a2930c5cb24c149ae026808ea3bb12b48ee52698642499e2a88564a4c710cc26b8e8d08f5498618f85af0ac9366e0c68d9aa4bf18e432e525d8aaa15c2741c5730ae2017474143e58e261db41f2525b8cae11c292ac4e30a0e131a929c2cb016e0902926c32f068200ca01ac0190069492e2e681c504ea08ba924c2d505ed48ee84690a10b7242aa919c1db215148ae2aa921d86ce167290dc6731165484e8628fff044a4342378c64d0de1483e274862f050e0b6478b456d838a15b28aac5c722a948363248668a413153c3169160a40f028c04f920589ea136a8fec2510eb947e601481e8a3e313d478a51ed9d6e14f28f3c4f922e947963bd8444a3bf14041f748f38b9e23ca8edc4a508e945be277916ea3af0b346484447888e14f28e2c5c7109d46b604e8017014200a48d0c1d10485467e04e80a1048146762548458a31704340bd51878856460632982e09ce713dc739517f8c560b643e0517da2f620f42d1883ea2f716ac2d88918a2eb028c04e83eea2e315442b3516f8146027c28a84da91e71724479515f8766131a2e0c20f0b814176051809f09e241728aac551041e0ecc2e1505d885a137281ec09d0142090a81ac01700520732814cdb104851d263ba8748a04f1c4c3b385649e531dd42df4f278aaa18a2792c2431e43005c01481d09c07380c2df4f1b8146027c219852309bd3c5e33b8f009e2b028c04f843309b9395601b807d1caa054248bc8f1090223b2480c9010902245a14ec63d050e0b3c14e4e7f9cfe1112789c62b0cba1f9c3de87150c06159a788c265036e07aa786c25f0b753c2e02b80b89e0b19c42e485d323e13c062e4820f0fee49ec16141bd837a06fc31445bb835e07aa1dfc3ff06060d7c2dd83be9dfb0f2c1e88efb89e6385a77bc20521513bd631f869a9de303e40c680de9ddb03e4774c18f01bd200e07a88029dcf013c0454805900a1f92772d15b0cbd15ae2a8856a9dc701b42394edf88261a9235cc3f906fa1ae41ae4edd806e3b6e1ec80a89db303fc09687ea9daf016408f4ecf82fe04040a94ec784c20a0a761d1a1083d3ade3c2871e9137011c44d45db8b72176a6cdc0a104ce037a37dc6fb022105d60ba8d9a9d671f5436a4eb180c64872757d23502a51fae0bf87eb0e22054a756c05d00653aae35786a49d5303d40a2808a9d4f156c32a86289d1b102c7464ea58322099c1744ea3892a12741a64ea185b2452c8a991bc9d3b153c2b34e9b89ee1a4a74cc4f708b13a5e3258e958d6219a2749c57106321112747c42d08b13a263188e889d1b0c341b64e8b8f0e1f421aac0b704890d2e1a5801d06a93a2635886929d0f015c1f38e83860e0d32740d1b10c2e15ca73fc77b0e3d39f628384e30a7939ee278842d08b539d63c987bd0aca181c2224e738856125422d4e71885a117a736c65708f5399e19e8e638856117272ec7130eea170a72cc6230ae615c402e83090699394e215845a9c930d0c2ba4e478d6a1a4a721c657055538f63d8853a9c77195c24d84749c730cf42b84e358ab200ca717c68b0bd938ae2158e2589fe1162710c5c90b85387e31c86608f67099c17744478f621ecc3c992a7088e) (ReplayFast.packedGroup 6 0x134298cc6ab263147162e791c4a43719dc90d52798d5a49e23a7c04b0e9d1c2e355870aa65303741e55327892e35f2436c5830b4221b2992c6710e254c8e254854aa6434a9c32f531da362119c2cb5317835e07a2987c4ab0dcd4c16254842d1d314c0e2528472a603169c0e285cd1d394be612f81ee8e4b1ef439252f5805a00640e852e7835e07b296ec6250b3949f631382aca3fb10540ca86a30a5d47de32784330a4611c28d1c5231c2d44be35786a8a24b43f488785b92189446e191856aa1e313dc22d50d386fa446280fc6550aaa165a1c0c38123451e761c08fdf0f3a3f821c0c381203d42de32b82ac80f700dc03d44d182121342519c06901de28ca0eec1a904ae077285ac42d09b14076314830b1f0b15740194f7f8c7247dc34c407b81c63acc03d4f51881a134c2974f3b81f206941418f3789f60b2c7234d958ca6165a2a4c25f03d50dde2e58564852b18ec2a7927d0cbd017e02f829500d23d447a64295852a017c1be92dc80bf0a542a4837706fa0e0c02f91248a930a5402f854891eb3bac25b454980d2407222bc4ff08bd050627284290889017e02f836f08ae23d414a8141021a36540968549004a00541a8882700d601a479b886b0b023dfa79bc0691fbd365679d881699af13942148cd690431a648a9866080bf017c14a837b06fa0dbc973845711ea01a42cf8d951e6d017e14a8f3b08ae050447a810d00be1526739930080bf00fc1b792e706fa009406b80a5216a2ffc00a834d25b20f4c073809506f60fe406a806b00d2017c0118f850a92150c8ac8821030e0b2c05482190dbe47f47cb50b586de009400a834d0a02009400a83ef06993ade75b853ea07f07342ba4f498a020fc279dc457028e23d266bc7930889115e22b829490271ab434947e181fa4a0238ec18725010a567a4806d052a43d41ca90f0852b0a5438e8f488d3b39ec1a6429582823d240a3869d00da01ac79d812d01fa204c980854319ae0e5485a90d3225e0a540c387e099af04b4036806b00be42dc89890d5226a092c0758295030e335a79dc06d207d3bae27f8f3a8d3b3bac34e5119a2320e241c79130a23344641ca911a8d3b01b480f93010a8e01b4034869d01aa4c042a48693059646ca6cacd9526013bae1b7806d25ce3baa81fd03f072a4102977c4ff069943ae27983ee9f9f0b4c98f4eeb9dd60e3c7834fcd80da00540118db11cc13d26036806902823d247d14fcb813206b435d4f4980da01a47e58fcd260201b40348fcb1f9a051c7a485431f9e061c87582bc9f9701b4034879d1f954b6e27f8e52a1d701a40368fcb0a863f3c1fd85490a8e01ac7bd8d9d0d3a0dbc06a805f004a005401184ab21d60d3434983d302e60b2c79a8219012a00fc07380a91f1e47f436f52238c46117a890c4fd1e7710ac22f41419e760504875c06d00d240747dd8fcb070e3f4280ecd8f25e93f6e1c38fca9f8301b40358f3f8ca616726c7c37b262d0bb6280845e828305041c783891e7e363a055c22b0155050679f80031e760bb403690eb203a3bac403814125b13efe3f686629e7f3cec1bb837d0706449279ec50d0e8a1c2279dc8f505da008400a930f1e7e3cec96d80691e793cfe79d806906fa0dec79f4f3b80da01a47df8f3a88430f4c2104fbf91ea4c0c1764fab841e451a620c06d0c46185c23d48f580d223d462093051f4d310647a837d25f123d603690f100d201b447a8fa285db0bb42818ee28b3f035c06a802517fe1626911800a88af01b403483812346115c1bc8fde87030e04977445780da01a48d18fe085db0dbc2cf85891f560bb400186b51f7e0df41bb83811f82310422b91209f834b9c7794fbf9f560bb438ec06d203d0dce0fa871c85db3eac2c4859f06de01b403482ed06e63f347e583851f761ad4034806d08ae3674620437380d20bb41b783731b4e3f6c1b88fc108ae1ad4620437380d20bb41b7837906e63efc35a931ca63f20144bb531d88ae01a46d18c4088af009400a845709f20d3298dc42b1d314c6632291b085db01b417652e7804a005431a863306a13eae98d859f00d24b9c98e8fdd1f560dc40a093191f854c762a185888d6f1bb435b52e7a63616242cf806900da3e8c0a092e6a637167c036931b028223d498290f091eb01b41be88f4a637167c2c492e7892a4b9a98cc45525cd4c0e22a9302a61f11540a0811ea607050497352f59f8a0dc47ef52ef86fa0e0c89e512d89fa35f22c4c58910c5407e80f8393072a44ca80fd12d072e44c22cfc59f00da01a479dcf3b203e0e5481049218fce1e4c224459f8b3e0df496d49038c92127c35991b08b3f01a497a8f3c8b1301a429885890b3e3cf4481853125de167c036806926063e8c7e681410579240e29892ef0b3e035c069806d00d601a423e848b08fe4c3c481892108e64bec974852f0cae39ec44a93031ef6076c421531786ea3efa98ac5510b8a159a981c59f26054c4e2aa8572a61b188c30b84769f3f3e7c7c253038b124bbc0349303261a3f6a981c0690b123e9c1b792ef26063efc1ba8fdea623153c2b2400584ae0012987c48b08fe240c985c65325d14c261bb91249b1f01b4898459f8b3e363c2c4806d26124c2c1cb930122594c2e977930b261b122c23f848d12060464414530b80da4c0489953098b120ddc1c1912507020e0c2cf8d8f0b12))))) (q (q (q (ReplayFast.packedGroup 6 0x51842e385c91599518657b85cf1a3d517e247848b237e265a92cc06324b12bd657a85c70b922b2a57acaf50b9e3472a2ec4ff023212bc230545b95be173c68252e1a5c21a6aa23c42b288d12ee2d4897726861f948a884bb280951660da81cca8af19c433a8d4ea8ab19d4a0154538aaa15d2a28c29515dd513e18383cea79b1aac9e6537988564de2a26c63b1bf5512e2e68294a8931264373537989324de2a23c49908b1511612f85eea887510c27384e31a21510e6a384eb1a0d51065f58c8f05aa3542a1fc6550aba18a2a1dcb5309ce2db209ac07902690d1627e80b5068a0fca684d43b09c613ac684543d8c563772a1dcd1309ce3522a1cc41b0a7531be6378c7109ce321a637c4e309d631ba509c5af142537ee3158dfaa86f0c647725435a2b61972a19c1c513b51f462d487d1277950c631d8d5aa85f18e431d8d1aa85b194c80e4aa78b8a2a9a9f8c0dd27e150ae20785f0a8530b549c7853305ee4b7c3d2542789e210b4a12c05d00b2117aa11c5e303d145b613a916c9a4f349c2738cf8a423174c9de92111de9508669584e719fd33de2e385c519ed507e56784e315a15076366865ea837178c7064ee58b8a3b9493354198b9a1c52a0bc32123ca499aa0ac3211ea247968f287c2a3b314048ec5413a31e499aa08c4e509da2d423b8c72f0ee1503e5c585ab13cd50362e583231cfd502e23f83210889502627284ed1a11501e27d854aa80b174c31f8698a80710a473f5401864639d28aec1c522b94ffe27284e916d9340627284ed09d234029fec4e509d23522553c5c9154d4e9e95693a6a7f7103c2f653f989f2152a9fbc61b0c4a165a8cec0f723394fd627686730eed4fce2f8859b0aba1bd29f8c0cb050617c29f7c47d26314a8e2a7863b25454fb62e285c914e94fae2408b7a9c6b15dc2b983471c694fa62e88a32a55b4ab42fa52c9a59217d29f3c65505594f963ad89aca7c7129c3df53e1965216d44eb53df8c4a15c2793c6571e4d39fe3178e7ea7bb10cc9edc65708e94f6632b91daa7af2e542e98b8ca7ab194c1b38470a76b4ed459d53d38b5e3d429e8c5b313c9491e9238a7ca79f2e042e98b7aa79b191435252838ba24a0a9e5c6430c5a168c95b532fa07e4cba9e4c5d10bd94f1e32293c5896247329d7c63b275d4cbe9dc83ca946709c42f847778646171c317871f0e1e4cbc3bb878707c608a451953c38e261dd49de53c18d6217b29dfd3130b3617c480f8deaa77717149dd503f8062007481f53b981ba032c9dc53bd8aa6174c2de4d158b92171c5364aeb84e217d2564caeb0b9a172c5644aeb95d6173c68a53bb8b92171c56253b985064ec281fc315060e40fa9dbc271047949d62d19274a76b174c59a4d0b8b8e171468553b38b8e171468b53b1881e17ca9d7c5a30cbd4eb62e58294a6cf171c9b3536da6da2e4a186c30d08160f2a9d5c9e513d6279c2e98ef4a7530e8c02883aaa74f103c2f4532188524c829d2c6730aa217149d1d18f0acd4e8633985510b8a4a0a9cfc5550ca618a29cec5b50b52294a9cdc11700654e66245848f131d46be29e91af0cb94e5e01783d09c3b13f41a28e1ca72b18ac3168b869c131ab4704534d859e4d32998c6ab26614e4e02f88ea91d3017c474539180be22ea9c7c2d52699239e02f88e6a71b18ac43a537381b2036c9b9518ba3d2462a9c5c19105dd38662408e190cc54e2619c8e32a70f11c43118d949b9f17146e74a618b6229829c2c2bd1cad4e0e32082d50d354e060cb80dea6ff0c541e84e198a021f9c3c98e18a6fb1ad42f6537b8ca611c2990c6730aa618ec3ef9320a6f31924238537787a24dd618a83070ae106fe0df81b10ae54dce10f803107a1375e31c84811bae4d929a5d34b10154dc621b8032a6df0ce492e536d85aa2c329a1c67126854c863f3865e8fa318e499087d0a6d71f9c33153698aaa191c2cb53678aa639729b2c42924a91e7621b862887030e043ce536388fa11ca9b0c4371cd94d7e311810aa6bb10dc085535b80ba074250ecca919462eec7e58a1ca6b300740e853578046035410f535581b20692402c8050cc14d4e06a8032a6a301741f94dd39ba61d5a9a7c775101a1a6a9a6ce0f22954d2e9538976a69318ac3178b68a68f062c06f5345868e0fca9a1c7150fce25da72ec6731cb94d0633887150fce497a99fc05f10ad4cf623f848119c94cee31c915ca67348bc12253378fce197246cc05f11b14cd6316932ea66709a42f753318c8a1aa2627cc490ba6313a997c6730b8a154472e532d8ce24cae31c8ddca60f4ad433152cb8cee19cc59152c7856e3b2294ec47f09022d2a939c67124d319cc5c9477d8902120c4b2440388061df2919c48f25313a863208ea09b0f06046c342958b460a5288dc0eb258d3f2e2d592328d7303ac35c42e384a60b8a0abc25702ad28ce2e2911a9037027451940ab88fa206a020c041015501960328fcaa33b097c9654d8f8706363a0acc18302b13d462e292689de318d493949f181ce27c2725c2611de11fae08087ea991b039c64647cd84a61f323e5c0670f951f1e01b87c68f8318ac3e04e4189ee467271fc1931ea138ce28093068ad717142b54e3185aa1e920a8c0e302a11e66001879890db025c33d809b1c82469471f80991c6648f4718929d1c96187430a886ca2d718ac8b544d18326) (ReplayFast.packedGroup 6 0x50452485ab1a9952463bd87ef24bf2e045a6914d13d5248633089212935337e92f8cdf2921560e9ed8473086a0db2ac0d1fd0e9930c66188c36aaff4e0c1698ba10a0e2e7a618cc31063a308aabec0b723bd523e7d4807b1ff92f96a478be4a84312045ce4c87990e31a4641847f1931321e64384850902319292fccf11a8611fc6b04cdf890a120466f4c8fa4be50843d54c77991e31daabcd57924be1f9c3c98141176645fc6034979859e25e27ccd09525a23e62abdc05b023d2ec660282d917612ea616a82d3175155e65d8917f180955de61b8c4318623134a688c22aaeb0b4c16186ff0d3d323e647850719312fae5f58bdb17ca2f34a688bf2a84350843f382d30f262e740a08b9eaae70b4c4504107820a041c31455718196036c0d2556f89fe051c22d419d811a0674047556d833a4e029a5d34b212a07f47cc413b827605eaab5c4f509ad55a687a8fad22063ffc1be87c6aacf2e545c78b111f9627aa18bc435062d2256466888f906a16ac4644831911e20c42d58894aacb439c854903b052e220444282d3113131de63b8c8f19065344634556396622ca45978b2b165a141ca6855618c76329a723c4fb1c8d557e21d84d8aabb197c4bb948ca69707ec1028f74902b4d2c40a555b815e0902a10c2d50f555026a049420aab310e41e555578c7218b4772844126850f061f78dbd07824632a78cb49092253c24a0d557090a12244a05557956212444a149a7934e12142448992934f331c24889a6aaab0c84a0955538ca61662aa8c3ab275248daaa7cb2924c315449305541a8f62dccaa08b58aa9b13ec19b846102da0fcaaa5cb5d09ce2dda425c05f1095552610583af0b85551e15e82acaa8b152c28e8e0caa8715442de42df881e0b7aaa0c4e71bb954fe24e951aaa7b19c43398d40aa770b5417a429586320a52366c6cd229554e628c9278a82f1394a0b4d8b8d5e362a9e2c64b278954de93880acaa6b4b7c34d4d298c8e4f12683cd0709ca139c67e4d079a5213b46835533863e16cc2b6553186460c846584e138d5e384aa97c4ff08b554b6283853caa57154c2df51b7866246daa34c67309ce51a2a94c6530c523e162ad8f84aa4f0cdc1f54937891224da8aec63d22b954962d88a50aa47258ca90d1bf16cd45762a885c522b9201631c88048acf3efc2b351718b8a45c2a8fc47d1ca5547624b8e52a2bb16c48ae551b86ce0e8aa8cc6570b31545e39a8754883b4aec20e551581da107aa89c6ad0bbe17b2a88c6ad0d4d3efe3b38fbea54b1ab4952550f8b6227ca8add15b0cc554362d185b114992b562e685c515a945c632e915ba2b645c23fac7f50f75542e35895008eef19cc3bb53fda7fa34c216fc0a305bd542615a86ee9a5713a42718d2aaa0f126472955058d62191ca81c2b30cd15406324849923611dde1d98776a9ff128c33654fd89d2507a9a7d34f29f153ee2e98aa8a9f315442df54138ce6504aa7bc4e909c62d7aa7ac1c512593ca638985511e5153ce0ed8586a9e346fc4b15417864251529ddc47f282d2b269dd8ac8a74b18b49d254ef88ea11dc208852ea9db09b495054eb8ae253a602e81cca9cf12d498c54e58cc2454c34d54e3891a3322a70c48716854c762aa931ca9bf174428193cca9bb18ac99653e5a7ca19faa6dc6b102c1536620683a4a9af10d431444bb89761f42a6ac3af06320faaa69c6f90ed538f623f8e3ca9a30c7420d847f238347040a047a38f461e540a054cf859a4cc2a66c05702f5532e27a8e88a9930c7473f54c7a49a15c2a62c05d23e60d32a61c4eb09d22d3aa60c71510121a62a5fc6710ce635c2a5ec71510121a7aa5dc4330c5152e620683caa96f13ac9a154778aaa51daa5ac5e50bd952ce6ca94b184da07a2a57c367075552b6560932ca8ef0d9c6ca4d018a061aa2679cd0119e538f6214831d083651dc0a083b30f26520c71e54ab88520ecca54c47f28ef0c7420d844507c21db43cb4bd98a0649e2541ca830b9e171c5444a8397b217245414cfb99f6173c2e38ad499f733ec2e48abe9a2b3454a3b8a78899310a426454a782f603c405c54a5957a16a457951578852455aa51c31d19d533cea5184eb09c633caa51ccf509ce348a66bccd7158152862ff8e7e9e4f18cc793545b8766375aa2bc67328ad2b06a2d85c70b922b02572cae50b8e17245614ae59a1e173c572549ba93616a42d58a22a93f141c5515493a9262652a4ec481090a12244c6549b998a16d452054998c7a18ec5f154978ab20732a4ac05902f54d1628080b52689524e241848719b95246698848b199526ae698848f1355523e5f9847f1799351e27484e51a8d321e6438c7ca91b18ec5c7548b84ea0bd2a44cb4b171a16b44f4529da53a2d2c5bf847f16d14a76a44929d09162cfaa44cb43090a2d82643c48b18c1285e5da8a171f9632524d9cbdf090a2f1a4d4c4e5190d26564d9899508fe26a29e7cb7d17022dfc9e78f7ea90f18e431e863b17f952162458954a9072e4c2838b72a90312445a1547f89fe04640ce8f0b02f551f6206840f279951ee33a867316e53106069852f188151e63159306a8ef173c5ac547589d6138c5a85473818603340d25471813e02740bd546f82f603c40d24dff8fe237faa36c25d043151ae2738ac2a8d31fdc3cf9156a8cf18cc40954658686518e18383caa8c3)) (q (ReplayFast.packedGroup 6 0x323cabc46b98d723d9c968906aa83b10b4ab553fd8916305a9c6cd47264339fc2e48b909a57320c1698c3691bb515c52488dd1ae24c846a148dd8c56198c46e87e6949334ac9fe48dd8f26111438a85c91a8123660a08a489177032406382ee914323649c9938d00be22ec45088e311ba239c27493cf85a63c12990c5c91cfd440625b8fa3828e0a9a517cb25041e2e42268c62b0cc61f9c93993cf2b2a1c5206bc0570e9e18cc06b84d104e203cc05c828307ce0ccc06c80dd04ba098c12f82610d6e38bc7238a2e95e32bc42da9320945f0db43a786332b5607340d9941d07021d3415b95b1145e56cc7d1959722013e8e1bd83951f4556ce2318469036956c689290f52152443c2c18aeea83b2a7455e8ab7138e2aec547863f0b560b4ca0e55ab86da14042b986230c2e0594081847aa94b195c3ce44d181ae13441f380f11e154c862d489cc95e32bc42d689ce945f529457c453b8c564c82268c0d7109617d435a86890d0217c42e880570e9e027484b80b906860ccc26892b32b564af4973853b145e11f4a7d838115632acc2408ab0945f0adc517934b138156ae2f892b30bea1ad434486812ac315cc71a86230c2e11ec3c0c781082a064c0af852e89a3212c2e88057063218ccad58573039a00c40d992b309a23e7432b8629084e4d8cab08d4d14f618e4a4d866110421f9c3c9914502822b6aab0d56114f913463c084d10cae06d2ad5c057013a188c31285570ab24acc019920b1cda1e040af95809f9f3f3c41055a58c56521c6ee43d7851a0f5a8e8d36123a23bc2a7dcabb15ce11fc56b4fcfa9f63f3cab355938cae53bc23b80db06d9559e54b85d3153153eea7d8aaaaac329ec31c88210cba1f043f38793228a539654a82d315494516a7e8507088a2b3a84bc0c9019617a27cec4332ad53e66573850715c11ae6ac98f9881af1ae411c80d71d0e50aca324ee3a28a445c34b914288630d341828e6c87af0a3c01940d78d7208e40e482cb00ae027431983d7066a035c218914923220354652c5e90be1035e65280d6945f3eb487a90d1221a440c85491e306fa07e41668a2d0f5628ba25ec4bd212e08147c144bd83f607f47ce40d789fe015c3a7809d237e0af410d84bd2b0a116c06980d71dc605a408144bda37e13fc22a85f102ca12f2500c2d505b2280225ed46f2ae212f292dc05f106d482e13681eaa3c73eb487e90c521a2439c854806101d2026c20082490312482a882c16521090f5e31982cb0d7208e46528235039202dc72c83d6994b1ad472385ef18b3478c005480f901e26242478cc0901f1224240898c87cb18e4a7243d780ae0d3418283190e9e17c42fa85d10d021a241f28381253a0f5a3c0c415020612f606c85e887af1d3c0528b4d07ae140c92d82eb25ce0adc85290c31f52442486790f321c602640c484bc87af19c441083e307ae33721f2c5d100ae0d3418291a90e9e11f41f2853b2ad639b417592e7056e0a4418586370f02203c3308c771752439c866909b21be3e8481990dd0136061c25e480f99e61f948a8957f2ac51e068728821175231da29dc4150bd203640b2810287c71a6434f863f18b20b4c65243d79012203c3c0878516b613ac1eb853b07c6106c2e38cec904318e441043d7901e1e148a884eb0a76106c1eb8cc90c5e1fda1f2c057069a0c1405283e5220a39b413681f0a20b0c141f28e6d056e559a1f2c47d0632140c1f28b8098f331e4ab08cac87cb2d74aca83e516d6524488292ef8bfe11121f2cd7119e252fc1f28d42a20b19843f78b4d0f0a50e280cc5590ae51ae6165874f0c6656ac35c8e47202f0af410d4b9b89fe10b426e81691cf51ae6ad283352b56015c04e842b17361ae42b9861708f655c41b64b9b8ae6185c2ac92e92b091ae628195a52b6209fcad58057016e4bbc3a7847d08aa119c23482bd0ae618942ac81eb055a0bac80b90192ace1ae45cd8a1d2b3e174c16c8c0c97372e6c5d446b9a1ba41fc870909b20223e842be81f7008a1ae25cdc6390cc21f943f791510f0a38c48e982d317362e845cc84eb29c542160c7946ea03342ac84290f71f5e441480c81f70b0256ca80bd0a921ea3eb488790172206420c2c181f52b6700e435c55b180ae02dc97785f0ab5f304416c8bbcab4f2fd4ad380c0a9c7106c29f54938a0655aa4cad493132a538c6974c978b56238a64acc970ba63252ad6d3b5102a2ce263cccad182631e464d8cab0c5619dc27585c71bb91bfe16991bd0dfe0b1aad5d1bf2b4956a62e38c70ab3325dc7bf931f0fde0b4c3c28217189e13acacc853aab4f357c68983b31a91569602b80b72b470d342ab8572ab433dfc98f959f05b25672acfcbbb0ba62ee2acecc0f0ba630329dad3b5166d566e4bb931f0fca0b4c16a9151174e50145d24c4f989e312aaccc6710c724c7c1698dfb042e106c2e38c20842f085c6175597a20a1a5c87043e58b8e18bc20d83e4ab2b13a42758cfea957171ca55559383fe07cc7ba52ef859618ccac8823d0bd615cc30e855725de1a4aac8c269037f06fc10f4a07941e24bc2478a06a41707e4905558f856e4422ac6cfad21a207e4854558ba49a562632b8437051e18a2ac3ca1f194e16b4635557f8d3655fc34c558589fe4524019811708b531de6798c77193135be2d489d89a9b35345318cf10b5a35ba6a6d49b2922) (q (ReplayFast.packedGroup 6 0x2a0e53d948b13d11ebe3f8875b05ea27ac13a8a7c8b8313d44bb92d10fce140c333956b09b20ebc0a685c12b3e1ebcace45c192ee1f9c3e785c1151a303460785530b9216f22e0c9770fce1f3c8bf8a831776170454047d185aa0b4c5418ba717321f445d24c0799562ab46568ca70b9251325dec63912ee454cabf49c7818218cc16589c71c8e18742b849c7977a15644e380b3016e02746038ba9267e00ca603c0b7177a271c2ac80b30182497404e8bc3047217d43448781979a0f3c30b861d0c46301c23d87810be1301e8c88c4100652f3695985f0978703042bb4ba989ea2ea25dec0c10ae12ece8718baba20e1a5c8854ba98876057c57c8b9ba972137257cc4f52ad613641e5815f2321271e06088dd8aae15c242bc15d09b117e69da882088974f5c5c84285a906141c2e98b70846b2f0c5e384811799078657889c681e716ac55b40d7945a293c20d8a3a8183035c98980c10d6a17e411c85f48183035c9898057013a18cc060822103c203cc02b8285069a02c40f080c10442035c989809d0c660734011802d036606bc57c82830be217d42e885e10d02037c743857900ae0c643a7809d0ca650b4213843328ae08d45b4929d271908d611a929d077f18e470f87e522a21a6c16682b104fa0efa11ac17d19be237422590cf21f643fc7d482352149112e0cb82bc850b030411080d72626015c8f941e18182088406b931300ae027431981e10686112c14244bda8ae0884a308d090e29030606b931300ae027431980c110ae12f4079c4ff06860cd478580c5018e032c07995850bea00b40d986810d1651945cd91e9294e113ca1644bd8182215c06b85552626015c31981cd00620d340588af9050612f257cd313035e15542f19552897b015c0e681af06321d3c2f885f50ba21a045d484270c321674236843315f22eac4e794fb1f3212f48a14baba53a18e433088210fce1f943c99151228a539434d4af995f22b6466f8a49292211125d4c057039a06cc0168023013a50b242bc0d72626015c3a7809d03922ea419a958500da0e0442b4ba981ae02dc02b834d1cb228761828a158ca611da060c0d72626015c04e863303c20d0c22580c1050b3c2c06280f30bea1a040e6802d036650b2060c1e10896115419a834301ae4c4c02b82390be21784a3280c0845f19541eb862881834c4c11c81c9015e0b2c27f85790e9e02742f185e1045e23a4019938101be0af40be815b220a194c23d84dd0216164c147818d01820a1439acba92b5d0a1686690df21ce43847d0909b046b092c04d83f7269603b41ca8006818330046b88d211aa20ecc060422fa62608e405785e10bea1a042f185d1046a15540e4847d0c6613fc3a7809d1f82194c8df803301be18a415e815b051e137417581e9045e09f441091e32696275a117c2eb1a12569c5a6822f229645344ff422f8fde1e14a718b5c83c3035c2aa93130ca6078411c80f30506178c12f859883c3035c32985551f824c4c02b809d0c6607840e685f5005a06cc0d786811b4a11942ce41e19d0e035c98986530aaa3f0425b847d0af2015c18c874f013a18cc05b80af03920d348d48e59060a165c2ce85d10bc617840f480df08624a3c0be81950a061494a168147050a33cc1179577172a31dcaba82d3219a437c8738fa121ba09240f0422f9042524450040d781ae088411786b50bf317d495691ba88070b4c5cc43bf8c72198441087e70fca140c3c991511f3a1a6c6478bb10282318c2da8a1484fb18e433088210fca140c8a88f9d2afd08be06b8221045e0d0c78580f3212e17c212bc5b50b56307a117c0d70442015c18c874f0c663a1c117827101e602e414183d30666035406c80dd048e0974131825f04c20db435b8257039a06cc1df836d1d0e4a7413e874d056d0efe0d9802d08fa353c3a695b328ae47a415b85f9177a100c1df8d2b2882351c2149320877f430482c90df2136437487290e9098616e42bf83be880718e4a4d86610fce1fc43c9875b0282100c50b8a1d1766483c603440385ea54ec96b4257813a15cc71a86230c4a095c986427da216442486190f321f60c0c2be85b90805095e25b811302ca042a117c0d7044217c402b8e87212e02e419985f50d1222848808ca9253a088402b81cd035e070c84b80b906664acc1e985d11d0e0c643a78bab070208bc66e8ced199231a46748c2309d218bc9e7422f8ce21d3c052862b0c72208433085030fce1f9439a879322a21a6c0c48257293605041178715088a1724213956b19a508be33e84e9045e319413a8a2684af44ec7f0913d2176436404d83f700c203a412b827c9757088402b81cd035e06cc7438c590ba20c643a786331a9e3044ab082eb056e2ef49a58baa977b0adc5de90e6aac312dc0a390b698233a1c18c874f0c7219843f387e50f26454434d82cd0e9a304415b957f29364d2c0a08a14a203088402b8e87212e02e419992b318b20c643a78633195207342fc8d4f07022d326a7d5b31f3917e666f8d4d0bf132a69598c59013a5582608c31922022ef22fcccdf149223742fc85ff1822350c2148d509823515c3318ddd0fce17243c98d410282353a5d5ca43149e27f4507920f14bd28065b5814116ed27be5008bab13dd2ef6abc8ba91a562ef464c8c11241e32a2abcd29d25a2140c34b8f9d191d4b46acd95a0991f) (ReplayFast.packedGroup 6 0xe660f08ac107322ce4142842d164a0b4c2fc87550ea6199c8a8884b283a1374281814d058a18048de428595ea19c4a218b2505a617e43aa87530e2a45442fb869b050a46f22fcc2d315050e660f083190ce218ac70f87e522a227141cc941d0a0620848e985f92b320b4c0798217842e313c2e784eb26550e6670f87f10eb61f948a883990ed2095e3ce881504ae18ac5068a0b140628142e484ba8f3b387c3f8875b0fca4544acc879d102b0b4c600479d8c561e745728c4b1876312425d8c1a8f3b1e742838c288ed318ac0798fcf102a0b4c1f28add0a0e51ac63443999c3e1fb43b4862b18de0e64524d32d13a3173c2e48c74873303cc1cc49c583c2212ea3287ab881e4fc23cec62b0b9e52da1ccca9f153a2714552841b073201e48df893e8897194c3ce43e3831a22ec0d241e183c22e541f181e1297e23a4319884b24ba4c4c18c83471a5635440e6802914f61eac225484b83c229ec9a48b6916722dfc2748b25171a4f3c5c8444b96d2351c990842916e90f8e0f08b9503c252fc57a934911421c544048e3d109639644e8956b0a06112c1f149d191424d2463b8c3116ea2dfc1698ae092e70b4ca4548a1914234bc2758cfc914313a42768d10909740fc1e79101297236944b947d7883613a4a5483e10c0a1f5a3abd39100be55cc42544d1ab2a34c42768d12877f028c67841e18eae2b0406081e1077e38f426883ee8fa327442da8abc89a34c4c71e925d068e07340148d511a564e4c3e843bf83c22b040608c95077e0fbc64a8e5928c22924ab5850309a10efe1d781e1221a198a0f0c75703c2497498985551c7a0d1c6a881cd035e2284aa985d10632194c1df48a1a62638f492e8347039a00a40118d511a561f463198cdd0f5719ec60941e18eae22840f08f9d0eae07843d58e8d27c210cc73687d11c3e1f948a883e527063b8a4b9ce592ad650ac88047ab8eae1eac450c50310421f462e885f08f5707847ce8ac103c2451490388a10eae030481f8e8d0fa238d46b687ab086639b415b92128f572b040f091451142481c81f87d11c6a35443ab80c114d20fcc33d86330ade17c42e887ab220e29fa3e8d03f03c21d5c56080c1193617d434587d083c318e43ab8ac1018233741f781e092431a2c2f741e18eae2b0406085f519e61a2c4b981e101b2036c65241e183c215dc2b88d2b0ab247a4a4a81cc83c30c648d4918b124103ce57880f303c1337681f942b07a12ece33d914c94ff0b541698a7e902b205454a47d181ba036c177840f29721f440bd91791c8a2eca3e8d4b919ba0c341d784d5181e39b43e84c0f87ca303c9238a7899bb43fc66e51e39c8a05ea8ddcb3b1bff37fc5934ee385a63b8a8c8c0c3019e0a0a8bfc0c501aa0a0a64dc3cb180f155c74147579b4a2b0406086330eae301c92e931306660d1c6958d51039a008c0148c9b07dd301e3ab8ac101820fbc603917f0cc2198c31d8ceb0b6a29728bfcc07075e44363f387cf1c432c9c5c78b9314fa154c1078e20980f301c138917e9dc727b42d58ba49bff0b3c5884c078eae2b040609391180e0fbc989925d068e07340148d511a560ccc6d2863319370f445ff8c13886650b2603cdff1936304cac38c8509d219dc6034dff9b863c047bf80f9034a4f848a98b9f9dc6051c886910f0d2e439a3abc2710c5638f45cf917f28c20bec3ab875b254e37fc3309595286145fe90c8e1e992b2d342da85a914b92e7e71e8da5220231e470f87ef0f0a39645cf956b0a062084ad68c9525e2526a5cfcb9f18f1454e28185f8a29b0f5c883514582be557a883c43324dd441608184daa20340fc1e54da581ba369287fc4332ad60c347364cdd88661702654c62b19be2f146548cdc9c7b4974a629312988701440ce4973949225cc5cf4ac19c7a43fa4b9d34912e60b4c61895990d2e2b02618caf5186e30c4a2a8c42a1ff1a242fa4bc5a93612042428cdb0b56289a4face1f29361f9c3f2879322a205049c18bc50b6a27d2879c27504113e669c9939111d2017c3e082d5110d3dfe06c92249c7b140427f86891c7a17b46e194c524b93c0645d8ec69c7b1a2498985ed1b87425c5f64da581960a0a6b8d03f07a127c602189f09adb06c410e4ac1958233726a8c625036653aa6a7c19123d134ae0168dc29a4301742b84cf1860e00ca66ecae526852b067bf850715824d0a655ccab1836121461a4cab89024ff2647c62b268125ce9a4897315ca4d045bf4973a69225cc57a8c8e9953120467d934298bf350c62f8d60991f2da45ad8b751c7a2d2a4b9d31f0a0e52b24b8c973090225c262fcd7119e23484a558d5095c32bd457085072aee1b44300863f1e0235b2570cacb15c22b5c7cc8c5e902b559c5498507102931a6572932c97e74a443064a018f2628045b58b4d063a2d724d9cbff00150c4e18983c8846b26cc245823497d731dc679944105aa2fcc2838bea98bf534455d484b9096496ca45939095bf174c4714add95be174c56e4c41a16e390c60fc26b03d5304613785e8981f25dc3f287f122a21d6c600d48b27552286450884a978710441b64bbb85620ada4e3c15b021503065e18055138e03040e685590ae10a161428b7e974f317c1678c009493337c5244b9f99e6558a5ced49f15492926524945728c251e45ca4b9985a60bda264c2d50d2e2e7c5ce84c91741)))) (q (q (ReplayFast.packedGroup 6 0x2804ab14469856e1da48f14431814246ac9ab803317521e0220bc0c1015609f472c82cb109607240e5812b044218cc8d4856f069a3a0c0158025060a10c4120827f0dc23c3435b86930bd62714ab48bc5061204ec9c582a7052236042348416938b0adc32b814708ed10c68d595910be10c263708f0d22123ea4a4781fd214901ee0fc807a84fb0c2427d84f509c21a2405582cb0442030447381cb03921f44ab189c50f561b84786843104fa4f7c85b427da79209f45e28bbc886304ac1a68e59060a10c417587a314030b541698afa8f471e8c87349c589ea301c1e748e781560b2c060884ba032078240ac05f1f322b7c47347a39fea426c7d081fd00f5105e23584172ad90c2618488dd0f451f4666f8a010fce1984331942f0c763534a51949a8f5f17a42f647ab84824ccc10f47a386120adc2b8879d89f613d431181472b251da69c5874c8eaf090c122857504fe156410f44bb8cae535a1c0c11302150c2627d84f506320c2466f8a011a9a4daa184c2b70d120e0400e8305061210c632b843108ee140c23e93c910410e0605582cb01820e021e0d0891fc207d485d439996c205045b64381869a006c0e581e18486091413f821e83331e8c9b240ab815649740cc931300ba078456086331a5607346a88023005211f41cc8768833302ac92e931303c22b04060863300ba11f4a6281cd004600a494e86b501e646142fa92ad0d0a4ee40cc956d1e7503ce35a8e470cf60f042a540ab81e623a405586b503c211f4560875701e62e5431980ab15820e0407984ba8eaf479c37fc54b0bef068425ec199231103ce31980ab0d6a030425e86331582078423e80ab01e61bfc35a85f68ea7083c11646ff9c8e0e6430f8e98870319ec7238167070103ce07980ab0c661ad42b8861d0bee391a1c0c5131c2d03cea6280ab03c20304079819f057a15cc2ac821d0702526c2fcc489090a25521c0d0831ffe08a48624285a8222d7c2738b4e81e7067c4a040ab8156078423e8ac101e64a740f040f3868635f2055c1e10156337c5ca945f170102ae0f0847d15820a140558e8f253902ae142867b03c211f431980ab11d22ce494e905d085a0cd41a495850ab22c9416985f90ae6212c3a981b5283a454431b8503237902ae14281e108fa2b0494e905d085a39ec19a83490232212ca0e84dd0a062f0c0a680f308fa185c2ac80ab2b0903ce23e8e7b0232023c15e86390cf618cc2b98d51039a06bc88387572b3603cc1c0934b140e1bfc10794f0870309c4971838115fd1d5e50b848b091e25ea142c1e108fa2b043ab8d7d05091d5e3ab868b0bed1d5e0f08ac101820a141a4833508fa1e7404f87570c46185c2ac845b2b0a0464055479d88fa05eca3f844f2ae20db48c984728eaf15cc69591e901b2036c7bf8ca48733187c22d8c431c8a086a142cc8719e632a414241e18182078435a839923ce46142fa92ad277245fc706439987324c4c92e805d0aaa18cc0f094c51a5607346a88023005206bc3ab86850ed310aca1647579c8e18543a3941b0b310e6631981e10d6a03041cc84bda2ee461419993b91b7a2ffc7238513097917de2e08e2e897b059c77e439983c20e6493494610d6a4cbc5ca8da1097917066e185f4897b18ac4f58b4d2a9616d498344bb95ea12ea1ccc1e10d6a4cbc1cc8af51b4212ee59c8b2505a62dd45c68b5b17220ecc908439983c21ad499783990976368470f87f10eb612f42e0862b0ed24cb458b84e7163512f631589d1265a2cbc2738b2a897718e431580f31f9e140ca0e85f7097a18ac54c8a9315222a5c25d8a8e8bef18ac54e8aa915462aac54f84bb8b8e12ea1ccc1e10d6a0e649978da08b830b4c1f291c305e912f616983e51a2a491caa0439987324d246838af50ce22ce433f8c310eb617e21ccc1e10d6a4cbc6d086390c56345499695412822349c5af84bb167d085e11182f483c307841cc925d042e4e4c9898349068618cc6958d51039a00a42e08b9524d251843ab862b097a1f9c92f4399842e078456080c10bee0fcc5ca9461073210b422f85710aee0474a4b47578c562b343e88ae909d64c1a2fbc21703c24e4c5608b95068631e4a308349066a18cc1cc867b20ba10b442584dd02be00cc2ac8573036a18dc33087af0cae46ea1ccc62b28ae3424a468ddc842f0784319821724ba4c4c1a183491a5635440e6802300520e642e0c67b085a50b21ccc67107322bd459c8b7528862c945bf82d30bf2141c3aa87530e2a45442fb91bc873319c43158e1f0c721fc43ad83990b821d5c169948b1a2a27844ef84e31bb91d5e31587691bba1d5c61d84e718551da62e785c9185d1d5e27184eb1851170670f87e522a2299c16991d314e6141c53843999c3e1f9c315867118de29a44e88714842f078456080c1042e095e1a183f2842f085c59c8b2505a617e43a99151171a2e449eb8ef4842f078470f87e522a2095c3b483990b825074281882123a60b4c3158671042d17063d5910087332b041cc81e104ae10b422f811d022e417433d8e1f0fe21d6c3ab879d207e0c34a5c93e1006617042ac91d08f3b454ca0e476995820e640f08257085a117c08e811720ba387c3f8875b0eae18cc0798fcf0a06507481f80330ab22ecc2e08a7f181d095e70f87f10eb61f948a8876904ae18ac6378a488ed303cc3b48b9d1f9d) (q (ReplayFast.packedGroup 6 0x208e9d6882290cf122c95491d490b70c6499f8bbf067a216c9d6886697d7189430b82ac97cb0a1c167829a979b488c2ba4bc5867a49725dec1bd043d2e9e2c9920a973f0fe488d42e383020b8a5cec0b71e912bd62e2954295e31714a7c4ae189fa549a56fc67928cd2b7635885f49037171493340e5832a206a020c0e500812b3627a9144958313c474744b38c961acc15984b2952f46940054a9380c64942541c647263929261c4803d00f9287604b921e942f18b4a0c4a0d86ce281e25283aa940b139c3874a0389ee4a1a335c04d011512ce259866a9403383c32f49f58bca38424e2c3c309ad147628e8d7892d3098c77648e9a59217b2473d0151f5204b481c48dd80a2023a450c09d01460fc2425c3d7294920c64e394ee902b189c72147d186d61ebe2f08d948f57178c2f840ef81de02e23d1d47528751e862ab83350ae11e7627284ed11dd049e27a81268f03568c2bb476989ca51523abc2d316291d1e06793528b23195c23b45218c4a185c155446989ea1e02230c5910c51105e169896884af1f9c66b8cfa846b06541774127aad61374290819301bd030632a859c815708d45f2407b818201ec27f825700f6049c92e833501560b2c0608633082e02ac0939313039201ec92e8349066a155427f82cb01821b84230846908aa3f04ac24469859605ec0c581a5050217c409d824088c346fc03d412780f602ac16580c10c66049c3ab81cb08c211a4723819f011e086a234c0c101560b2c03d812708c21d5c0e481cb09fe1b8423492e50e8d118627f82bd0232051c230446988d202ac06082cb024e1d5c0e4807b0dc2072c27f8747a292117c08b88dd0065049e03d80ab059603043198335024e105e723867b24620f3c005412780f613fc05582cb0182105c093802101a64b9415e91e3023247a42168746824f02ac165807b0dc2030427f833509920d248a48033022e05ec3a3876901ba09fc12081270be11da69c581eb054d1d1eab782bc882f02ac165807b0dc2132415b82eb03da105c474805f24b6325cab246e189fe51c408c9472882f02ac06082cb0992310c10d86e10482105c12246e189fe18cc05582cb066a0d2406084c90066045c0bd818b04fe46fc79d44c98ab207242b94469a72623a402f925b192e2052079d23d0276166203dc0ab0596030403d93130aaa07240798241027648f4aa9413b8bc6087a079c07b24ba03cc1998501262602ac060863304fe1b848ef8469057a086c09d80db1e7511a698986e104fe0b2c31980a30992086c34984690e6301b41b5956c89934c4c0e481cb05960adc8f18655259e00cc1eb81970212379c3a38f2681e702ac03d9313039649743198e5901e60b2c04782bd0436391c25b8a1d069903ce03d925d01564c4c0e5834d060a39640e482cb018218cc079841704821b844e2821b0d2611a62f593be81e701ec2aa925d01564c4c0e5834d060a009401581c90596030434487ab04fe3cfc6f5901f0bc255b203dc0ab05960304319807b057a03cc42581cb011e086c72381c9059655c4234813b8392072c280863304fe3cec069818f2afa38cc1df8333228a0f42079c07b057a02ac16580c10c6604ec42581cb0392023c10d8e470d2655c407984698482087c218c0c926a90c260c591e881e702ac16586330396023c10d8e47044203041188f0d0bd6326c25b80f3132a269c5e29124827701ec05580c10d1213ec09d81c9059655c43d5827f0f5d03ce86190fb214a3ff47d4910b04a206b42dc873080f702ac16580c10c660c2428080f3018202ac03d88e9061204ec0e481cb0a020b2c21882410142087c06e84691e9215c42ab937f0066057c089817a88d302ac06082cb0862090403d88e9061204ec0e4821f04d2099c06e80d90142072c2808333179a00cc089817b02be2e54297936329122e7a218c0c1061214041f98309018202ac09d86e10392072c03d88e9044255f474683bf086e10c2184c0c101560b2c1848245048206c420b430980f602ac1658221018209fc26487690aee072c0e486e11e1a067c2b886250aae23a40958469216e0c243c0cf15175200ca184c8a10612317a3b4c4c900f604ac05582210182138427a84fb0ed21b847868c5f0ae20c242ab862503921e7462047698aee132603d80ab0442030447381cb0dc20d3472c8305086304ac4e294892ad10c2615b82eb17d61e8a13ecba7195904ee165884a80f709f405582cb0182239c0e581c9027609040509357043e037403d8f490ae2188c312855726fe00cc0af838080f709f447380ab03920304165813b0482087c064812304ce4d5c78880a10c660c240e585010256088418c8333179a00cc089843702f62714153814d02be1e8c26490a91ffe434403d8fac827709f428080c107e60304055827d11ce18cc16583090392072c199813a86131404079c4a101e504ee18c8f0d0dc209fc280812b05960884218957d01463a34ab48bc5061204ec0a6938b054e1e8c9f084c902be00cc9c982d5106113265e294870cc21f9c9f087a11a9a27d416984c888630adc8f184690862027c03683d6886311a431389c4882f46ac10f82690be109f60cf80c1015609f4165884b0392072c0958221082e15c431286170aae10c4120827f0dc23c3423482ad05d61e8c3b48f15175200cc9c9939100be55ca3b4ccf30fa2) (ReplayFast.packedGroup 6 0x19c049809f04a63e2436080e71eb93cce2bc80a3013e3ecc7ab8f331e8e3e247db4f3381463ecc04e8f330c8e00ac00b8f9b1a521acc1a88d8f1f620fb47d2c3dd11ad3e6e0518fb3013a3ccc068802b1366033400b809f020614bc34484f320ba05841a98fb51f1f363c1ec88d69f1305fc08084c30f964bf43b54e958c8e3a527b5c2d310a93cd63788f350dde249c05180a11f123e942ef85b91f5d175e050809f1eaa3e543e585d702b13cd62ef80cf0052490c2cd482d813a005c050802903a23dac5cb809d1e6a02847c78229232220b41008f9a9ffb169c4224fd38056005c8f383ab1ffa0e9a7bdcfd30afe3dea7e4c0a11f1e028c7e48fd30b72249c9b4891ea37b13f41a192231c9146ae9ab850ea32750d440d4f078b5e3c4a16dc67905b51ffe29187fe9c4f0b4ca9a8b98897b36bc25e8f1c97770e3c1ca83831dde464c77f473b893a362a25ec37d1e0d0d8e39d84bd06c63b4239dc47d0e750d8e8de847d021a182c3088e27137211dc1b18bba9d6b0d8c23b4e27a356050c8e9812b097a18c46d78e271d6a00e407e80e923a946f68de86310c6a4a725ddc68d0d1e03e4a388bbaa3ab01f43699245024a0a4c15b4bbb8c16184c3188e4b044e2eea8e9d1bd0c6218d41b7929ca3a303f409251c787f20d728dec19f235546ee5c389e9038a29ea8dcc9e116f20714539512b8c1644aa8d5c4bd0c620af476851a9a56a4eba8c9c05d0fe545ce8b98c06a3170f9c1a9517f830a1f828bdc54f204d45de0758a48a2a71714a09514d93ea1f8a500c63d140145162958d789a77336499e8cc29a671cec37f47f38c6618d43f949b98c1618440c78474934b34b424789a4935f120424489ae8e77182c308873a8dff1a3434386fe926725a42f644bd88fa18cc69984bd1372121424084891a7624cc49c85a3228a24ea69dc19f0c66289c52591452a1926e625e863113d112f623e84bd0b4e16c42d989b91a76451630583672257184423b4d3b8c622e324dcc631169512f623e8d330c6618c425e8487090a11fc4dc819f1aad12f63198631170e11f46998633090216ac2448d3b228a44ac036847d1a6612242d586330d0e18c431a8367195226dc8bd81a30979451623e868d0c661a1c3188635228a0d9c2a58ca8a28b18cc895c98f033e336269dc6110c1611f423b4d338c66182c31886350c2244ac69d8d370b5616d469984769a77182c31886350c22169c2d885b31a760b84664512b8c66182c31886350c2228fc52185af0b46288c1708a409a6718cc31a8cc306ce34ca88dc36b08e5443623d8475092e4aca321c64329e543fe64a92f90bdd43eea3e93750795430e854903b052e439a85cc2cf228e0bd410593b6a16b18d416591b8a167071498a4e759cea4cda454c01b11513a6674c8e52a1334264233859aa13309ac15092a08c9b177c326906d86ce165a541c6ab15064f32824c4fd06861162425c84b006525a620a8968a02b193c29686a89f3f10cc1894f6da02a3e7c7b65015a02a07e40fa907ca02b41b40ff90989ffb0d4c254834e9f9f05fc0c190489f83199415e4f9994ee2c841078b8a9e9306bc6dc4f3f88561642406c4ff101903be02580ee9e5326cc183800a9c7710ac71d47f589ca10a42a8832306ee0ecc3fa4f13a7a61214a1a4ee39ce613dc24a8e9980b61162747c2d9050e0b0a653c62f12b1303686e858121352ee66538c0d05b22ee2723c0e300fd09a6134821e97cb190c0ed8be49c7b451c16791c69c230c7c1bb4e0fa5be4922359c6b3095646c26eecddd216615f485c4ddd8b0215fc8954d7d838a2e1a6a6c04f28b1351e8fc80de9a5f08140404d1d807601f2151c1ef03d60a8c0dc4d13897210349554d1186060ffc1ad4d09806e01f2683c3af09ad340600c8d00858b0a1c16241d380ba00cc19a81d29a0300bc1a74cf18e721ba2132c04f0ae207420dbc1b704ca07a266ed317009e032491b4cd7809a047a656c0f5034932a66a98d330902358a652cae709ba13642ba8771860e52e22ecc57d06be1dc42ec4c9b89de145426c4c9584da07ba565c4f1234509ee074827b00fd2b162ef859693932b144e44ac787ee107a0e9c05d03a52b1664a8acb0b5616c42da8ac7158a2abc64bc3670ca6155492e8c97262532564e4950b29b6325264bc3412526167264acaaf0b5a16cc5638e3d158931e632494fe98ef13dc35a932298eb140c26b4c698ab60da42ce4c5f8c5a3c4c2fe85fb2745313e31d85d30d312b9e31184d909ba0c54a5c4ad78cf6532a3cdc79b0eb62bac17d4945881a0f224a1cc4f128a12044a1494b95ae2b9c241894a989f123c2448ad0901b452422c47738ee62032625c43708ed31262918f9c98874c6423e871523da1d5428194cf05ed31063168f288b07160c2bf90f498634ecc6b385cb1a3930be0dc81ec847f028404e823f105930a60c387e0982710149604c0f87f24b02603c3ff06060d6243dc4f1216921ae852829721c5217e1668d0090b71924431887b10ea123c2408653267e21ac42f881710b6517243dc87b0c9221d244cc649119921ee43d8899267d2276143927e9133140c06980c500da4c0c0d2488189d61c5243dc6570c9e21ec44288d1100a0b6444e487b8cae193c31b86610fca454443d8c0711320b4c4404c079c620b3c45b487b900a21ea600c20f0b85))) (q (ReplayFast.packedGroup 6 0x138c484485589fa0d0c450484989f60b6a41fc8ab114a0ecc459483d8cea19dc45546bd819a030c35e81a4906720cc47884e311dd20ce27384eb120d20b603b8bf28f532184273885c8f3b02740508b968d9712a487846bd8d7a000c365879d0b6a16bc41e479d800623842d888388d971af400b86cb018648dc1b38fd28d9745f400146bd8d961af43aa885523ae0bda35ed1e709f618cc36582db05961af40b7921b23e2000c31587151ce619b2365c633019a0344067802b05de26cc79d824c8d7b23cc8e289c88cdb1e7447d84e711d917667078e308007000c43b45d7867a4c9a25ac0a3013a0ce41f644018cf6034406680a3013e4412106c20f1881000e001802b004e005c014820d29b64ae2106c20d0186033432381a5094e46c433686890d1604e4a38435f84a62a4a106c90310ed081631693a082b313ec39d4075825a404200fc3832231000e0ac8003019e033443b8631003e192c1068075233e1ac425a866880eb20bc00f80c3019e0a0c101820500c2028c04e8093002e0284014809f039a01d483a907b209641e47f5907103d60a841ff83030706038c2bc902b20ee0d6c0bf82530d9508364178203040a007c32580cf0186005c0508029013e1a2c334820d05960a0c0e68075209641c415082bf20ed08361658203040a018406780c3014602740498017014200a404f8283039a01d482590791fd641c483d82a107fe0c0c0718037205641dc459817f02022124129820d0d79007e417801f05334c643d492ec80eb033c061801700520a0c0e6837e803f007c1af80a3013e01d427a84dc80eb10cc1af401f8146027c902801f019a034406180cf1a8e07f42eb82f10146028404f8075209a424484784c31156230c167888c80eb007c06680d10186033c6a381fd0bae027c1788db700c2028c04e8093053241548298fe920a210041c180e304a601d214cc0cf019a0bc40fe801f01a2030c6a380a3053242bc85684c30706536c46d45d7819e033417880a1013e424c858829920ad0dfe0fe8205040641a2179c6e324ca301a0acc15915ba21da0acc37f02b218cc06780cd014621dc32582f30d6219a435b84b585663cea1bfc15906fe034406780cd003e030c6a392cd0c8e21da1bfc1590bb2034406784b50d621f2c32285d70bd20dfc7e447cba36219a43d4c1470569176606880c3002e023491b84b529ce144635888e8896b0adc06780cd05d200a40f88897119e22d449182cf18190dfe06780d10bd200a40f88f7b0b020dfa0acc159096a144448d8ffd1246034406780cd003e030c6a3859b0ba2177c2ec47a78c364b722ecc8971256190445a8e27119d1446061801729b6023225ac15910ee0bce32580c3002e023491b84b523950b8e35685ec855f052491b41598bb20bcc0ac882d10de15f42c086950526033c04e8017014200a404f81eb03a23d8c7b88f531e5e3e1c0d582290a223ddc17182af0f99144634a86a31e8214447c145d982b2033c06685d9124a22c417788cb05a6033c00b802903d620fc0e88f7703ee3da22ecc159105a16042ec85a7019e033401482ef03d6211c4198f6b1eed176606780cd0052247445782ef118e0b4c0f58f7686eb3d947b142f382b220b41ba82f286ff033c06885e9019e00a40f880a31efa02842ec4375819e00a40f880a301420dfc1ba8f7d0bb31f2c7c3857d123d0dd62c089230d564c642c080a30056005c0508161093223941a883751f1a3ef47e3825107fe0c0c2dc85d886ff0dfc2c0891912461aac0b087a68e5b039c1ec841e86ff033c01481f106fe248c355872d26311e9e47285b3107d1cb6015801702c21264472835106ea3de21bfc0cf005207c47a080cf005207c434a85111f061a8c0508f71013e3d4c7bb82bf02fe04040518f7d06fe0dbc6038eaf0ed50dfe015801710b216941bf837512363e047bc849906a1144604f8f5302fe028c7be830307fe00ac00b84c30a221ea43d39265077a0d641dc836f06ea0f4c1a78f788baf193c179c0cf005207c406682f30bae224c48f89291166160416c8f768baf033c01481f101a202842f485d70e5a1f2c2c08891124a0b6445847cb9ee216e47c3472d9f1616e47dc45d7819e00a40f880a31f663d2c7be8ddd052e22420accf3502b2033c06682ee84f337d41a941599e6a15e441680a3013a024c050809f10ee3ccc2eb8db702b23cac7a18f4f1e96094c20283031e9a019c07382788baf3ccc068802b13660334051809d002e028404f835f20ba175c3968f311f221f2c081868909e605841a98f8f1f251f2e05080a31f220274798802b002e34a41a887cb1f191cb61af905d014602740158017013e0afc7968f5b0e5a34a41a88f590f970fb46c78fa48e5b027c051835f01a2033427a81028baf0d7c82e80d1005626cc06680a3002e027c39681030d1213cc0b083530bad1cb682e802b002e34a41a885d79b1e228a1afc0d1019a240c29741599e6615e4050809f02b23d7c7ca82bf0bae028c7eb830307fe0d7a0acc579014600ac00b80a1013e10140ac8f5b1f220afc396835f06ba0bfc1b78fbd26f20d42396c09f01463d6c2ebc76b246a3b3a0acc579013a027c3e5876b246a175c7a38f2d057e04040ac45d78f961dbc3969195080a0614050809f1eaa040426181290bae0b642884f478af21f2c9328405030a) (q (ReplayFast.packedGroup 6 0x9416b8dd48a1f18c415e8dc485af088416b450b857a3af216bc6310f8e04ac15e8ec483b300941108dbb0706143a0a9c12b0f8d01963189384804b08e445c802500ca0dbc1c488b11cbd019601288b90fe608e41198e51013209fc0b2816d1c5a37b401c80ff00da027403086870bda39bc2098969116637247258e6b0da605f47058e5b07f64914006875d02a604b416b8120804b08e4730827f05021fcc45c88bf1cde009472f82ff007a0df41fc82331ca20274030816502da38b46f680ff1166361c36a8e5b00ca06349108e4d0bca089a012c37d07f208e41198e5101320274319863500ae1c647328303016e142c1a9802502ca05b44b48e2d1bda39ac07f80390986060c0ec871102a922fe34385ec8e33015c31986350e3122e611c8e688fe708e40758e688a1f143c3e34719860e462a287c6310a1d1bfe1ea8ac68a1f04ac9c2450b8c6618d400d850a86e718cc34782811bce143c04e8f24806b18c41b9803502260af20eeca230902289a01ac373006a0774071816d1b890776010802703ba379c1b980350c664bd472b803b05020884017801902260fd4319863502da06946e28531014e3b14374874108460dbc1c483511d79077601a863325ea395c01d83731c2a0084013802d0c16184c13f822101b6392c0b682ab1d7237140f480e3014e39dc37181f5052e4a240ee4611897a04b470a437386e6184c30889c686e7184401080271bce182c34382810fe631742f640bf852602fc05d818506e63b841508e848c1f18c496344bd8c620af46fb415781d631120a4c3631bed00d61408019006a023445c8021004e183c305868704fe17b40ab85e101be487434385ed005a182c30885930dea11dc30586130c22052409f82ab0322042a0abc27f0502006445c8035005a182c30981eb02ae20bc1568c3d029238141b18f2282af09fc01681eb0d0e0a0400c80350bda023431992f50042009c25e81571c9a16047308413073e26e406f4157897a09fc01681eb0502006445c80350c16184c0ab86ff0e320524156471984fe00b40f584bd0502006445c803502ae1bfc3058613055a30f438c85811d0a0d8c6f847199e060d8c6fe46ff8c620adc75f85811ced055e01681eb0d0e17b400c808d02560084013860b0c22104c06f91db032a1fcc0c9813d1c2a39dc75c8e37035207dc0ab44bd84fe00b40f58281003222e401a808d0c664bd401080270c16184438c839d073e1bfc8ed87f3027a395c75e856309791c661408019117200d48958019094a023225ec6330c6218d45298ca903ee3a1201acda30c6a18cc38c803507a6006425e8281117222fc6bf8293025603ec01080270d0e17b44b48dab07f6061c09087090e82107c07380b71aed1c661408019117222fc6bf8063052618cc97a8d85025603ec0108027005a1a1c1108d99009236bc2f6856312d236ac0c381210e0249c438c8d9f1aee08cc6c6809903561aec0e382ff03ee36745d38d889183051c09c8da706c635ea45fc631056e364a45cd237115922ce318807d00fe04ac10193848fe7008401386130d0e18448c4819302150766030863124ca4a1435f835b00fa01fc0ec8579025607ac15e8e7687174aec20f438385020dbc25e88b907163c747778eff07061af46d1438b8fe60e2c45c84bd06de1a3c34385ed1b463bbc5dd88b11166090a45ec2bd1c851fce45c836f0d1e09fc77c87f31162006c02e821f048522e625e88b9071e3c7245cc4bd0716368a456c631057a364a417c631056e3b423a7c031003a40a21c5c4bd06de0a0404680511dde0dbc25e8f1d07163c644178ec4897b0dbc25e8387070a0e247918daf105e3b4225ec36f115a1d3c25e88b11df20e546cc48b180ae1fca25ec4bd06f60e546ce48ad86de1a34319868f0c6a09fc458834b115a0fbc121830706a2006c10f48b38c1e182c18287f32566006c07948b186de3be41ca83911b323bcc4178ebc915b1a343198635069601741f7830706a1176e12a85da914f003c1ac48a39146420c85481f51f59228e45181fd03ee3d9a451d06b04063dd2449d34b2b19105e20b896a912335440e7487f83ee07f47b7437f85a60b545d043758a5e100406f42019eda08041bf837490d307ac158440385aa100a42ccbe718720b3c64242019eda080410181f71ee5211e98089d89083192ca81483b86fa0dc47e2482f81ee052404846bd80a202322dec0f701210b8e00d803106a1000e41780030d7a21a417188c30b6a16f445988a31162231c92e9513114a0cf445c83b3114e375c0cf88ac8b7b000c2da88690b7a21cc2e3885d096a21622dec8730b7a544c171886e8b7b21fc35e88c3000616d444886750c561fdc3cf82e310d216f4214883b117e0ecc0cf9255118920ee00186bd118616d444886750c5620e638a8755173116f633a862b0e2a1d545cc88cb117a2f1446045a98b8e51a2171c0030b5621a442088c30b5220e425a883b0766171c2a986bd112219d431587f70ec216f49de85d105c6211a448c4b901461394271889111262b840cf88329127224c33648cf8b8a173442748c791464dbc45848bf917e232c9b788bc918747c443048ab8c4618645624869800622ac43448afa29646d48a348ab8b6220ba3d4c8610f52138c8f388649127479c47f489189ce138c46b91e711bd22368f38855122a) (ReplayFast.packedGroup 6 0x153c2e5918f1c212b165628ba117260b4c5a48659092201ec5c285af25312e864818b9095271d6c5494ae18b6a279a562c49d0bee2ab635a9406953711f475b48e78c6a239a549cb99164517de35a887110e617da546c34324b9220ea138882951713cc1e2833307e12a062e285cd155529fe316862f1985294e31886491f3e18a2524c55d043d24ce49985f4946f13f422c4a3381f20692513c67b25a526e635893e2935f05dc1f9473585560ab41358734934b0bac87149a18a9e237a4cac42b1ca6116402d834f060a11da4bcc63d12db18ac95b494b8a464f723efc677050e1f7a4a1c043064a33c405449299c3e24a43f8492b891e387a494c75b1731248e3d78598923f0adc9f182b4923b13aca1c491b8d46105460849198c4a0a3c14694c6922b1714aaa490d867215da463c40d118d242e59e8323167d24269778660900320043544907859e0b6463546038e1e180c2b247498b7e1d2416146f38d621bca170c4a505c123fe327951091f712046fd48f1809e023a477c4fd1d1123b635a915891cf1ad474d48e58b961714682487f8b8a3102101c203217a422c0fa8fe4840721fc7c3820320dd23865b789df14e24c045b848df86460dda462c8df118a1f8a46fc8c50c724df46a448db8ab60da42cb48c5918a18e45bb48cba1ce431415f905a918b177c46248c7860e0f42462c63b1a8a18ec28c890b121a18dc70948c3935e2692460c0a3081a3ba2114c2291fe63fb41118ff0917340dc809812d1f4d04ce47388b9200a04cc7a248b9826204bc79c454380d6150a459c42d0c7239ec22f847d0632464a458c42b209122b624d8e5290af083c747482f94660bd2407c3191c651fce04485f48fd754946ac47cd8662115a3d7c6250c2e0aa238bc0690742561216bc3e7289d09f613e82d705aa0b644b743b9809a35ca05ec3fb01ce0f6426181550e2e490405e86e50772002405442298f5e42fc114907c8f5f08ac11290728e9f06bc78681cf29d2497238dc3ed234a13cc1f946db80ae0efa2a1c1af0a8512f62dc84bc848706dc6f58242838f07d40d4803b00fe071c38d86da8e6b06e40f5473380a248da397c40f04c6094a390c28f26b91c661e883cb09e613622cac58f0b2a18a2230c58d08c11c461fe825b0d811a361b88bae8c231c24961835c8bb7061404c435b86060d6a0f1c1e30e4204a2129c06901ee037a04cc09904a61b022a1c30b1d59143e0c68f3a80ff03ac03f450b880e0d7225ec2550e6511ae1ce86bc88cb134c8d2400781360fdc0034421932a203ca4e84910916268220bc42b22190e0e5dc8c5b059e2ff21bfcbfb19420b3c62a437386e62edc16c8c0a86e70b541698ba286c72ee416a82d317490d7e23584650c510d2e1a58a81151a0b64556434b94fe2a2c1678a9a85af09f44bc898484fb105c4b642318e6a09f2113c22705a60dfc16a9420844f2ec42408bb505b230220fbc5250271076625282bc837745a47bf41538a6e00e41fd81568293250c4a5414387ae390a09cc4f510ad04de3569014824314041f54065806206ec2b98352806b039c1ec83f70716029a002c005006a22b446080051b2600d634686330c62048415b80350c1e051436b919d10061c0c032850f0a1620bc73b8ec507e6158c0fb83df146d00d63188121056e00d2090c6310242050c15e41218d1a18cc0908e57006a3b240a286d70e06143c2858ed11d8a0fcc2b183df16a900d601a81488243182c309804f00e60ab201ac0350c6a04dc66b40bf86ca1eba039c633076d009604c835e800b01cc31882bd02720adc149812b004a08cc00280bf1be637940b28de90e0a1fac38382bf0d8e37e41508d911be102fe0398631057a051c15b8293025600941198005007601841b18e9f1c4602640d580fd017e048438086bb05fa18cc31a80b3016e0d4c77982ff06023c0c1868f0e80e70094119809d000a0a0413f816d00e612f47488e1502a606940b2818d1c6e3ae415f8ed882a70764298812d00761a343438ec501d6054c764854b02ae3bb41fc806d1d7d0766298812d00760fd476280eb02ae054c7644073825600940b68233013a0014140827f04423a440d58df702ca065c71b80ff03b23ae43e6807317b9076670a8e371d22182c30982e905de0a4c15686950e0a01ac113870713ea0fd46bc872f1daa10342ed8ec082a714c42a18ecd07f6076436987890842054a0eccecd030e49143f041538c6618d468e8a4906de0d2c75e4025804a3714287814702a636cc1b18dd882a718c4722402587061c6416b80eb0706001401d8631044204ac15e850f1da2080c7598e46800b0e0c38880eb004a0764118874f0c663c8413f81530a1e04ac30880051b96292436e8741083e0fd41fd83f91bb63f34776400582a61a1c2f6802503b218cc02e81d1035e36fc388868d0c6a08c43a7835307de008c287812b01d63c842078ddf06e6392c0fe8db502fa00146e346118c6618d41e9861100ba0d4a308c3d3025603ac6e583d51492374436986110f8f103c1e54611a45a378c18683fd175e37320a9c711004a0764118874f006a08843e3861107be054c285c6310a15184607586310c6a395409582bd1dae18423e3c0eb0c6618c431a805d06a60f4c72a812b057a55ec308475d81c63952388c3830e210b5e6ea838305ad1c6611087c68e23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x432486b9113021303b42ed40e586de15e407281090e0b1c2496191c6821337442c682930fb6013c03981af00d204a4401812b03a247447038109201103966e8858d03ce15e414987db07420e741b7804f00e606bc0348f092266408407a8011025e074419783391bae042483183c902fe1c143848741258644a41fb80e48793028c20783c91a8a3732072c0fd226604bc0349129153644d420a80e5031e37246ea80e720010396072872d20012a6e0978a9a82130cbc04f924d021208ba6ebc339065e04bc784865501421f1c6a2924d045e44a4155810907ee2f4c8318fcf226a2a6e2618537153537568e390c7222244a41fb80249ba337441dbc04f076d374680f839d24b9015602a81d0842706b4128821280eb01d47d04dcd80d600cc0f581e908763c9a230c40f24164aac21d84609b9710ec08541fda306554a003c1fd072a001a5f4c63517d1371e2428481156535f66be8a0e9b8b27ac6dfc1c514f936ee02883529b6f19c45d04db5a21e160c8544db38d4e25a435449f7a32e1ff24f9c9f713fa12044f94d7b9af613249264daf8c3618942cc4dab8d164c4c11b85f49b4f16942a78e109b47140c8b2448d8a0e2d62241c48d090653845b0448d92aa257423f8958890712342418b3e9b3f18b48a94d49893222c23a1c2cf0e86352209ac48d0269335e327830519ae0db26cec42b115a126c5d48c91060a11626ccc4031849364e31d8b709adf35bc5a385b513c9217e31585af22a514f616989be85ef1ec43aa82f710be14f2662d5131989364623e8e53084135be2d58d6e9b1b193c28c86a91b1306344004d878a364f6a44fc2ef04c2227a6c2c26f05dd26fe17b89bf12ed35ee6bd85709aff18949af4a13942616c42da8c669427284c50c4d7b9c36072c2bb4d798992531a6bbc06d07564e420a1c0cf07ae195c91c81429ae70b341554d49859e0b126a3d1511de930ae3128734984f309c2408c2a9a8b189414794c69a5f48dc1d44993931e17144c94d298d222b9c2ba4d1d8a261efa684cc5110ce3272565c5231596193c35481911001341615e873490b7216c974437f85a620121b9c37306fd33c630d86130c42189c5de4cd78a563b7a079c6250c36188431381bd01e5324608a811b00652ec62e58bb085c3194c170483b89d2502a1bdc37b10751d4e2e4875281d303a46974c6987fa54525b3c02d16cd3176254954c83f307e477b468d87f21a32462c5311189236e32988da877304fc1dc472f81461cba620c0e31a112ee601b8e469753126c79f4ba78ca631a25c9c4971ccd2e462158ee29717187430a906c970b1714aab47d78c5e1f5a093c433024d2df62e2934e8eef13943bb4b7389d24eea5b3c01917512d6627494d0969319ec8834b378a6253f2591c6ad29692c36146943e95c316bc9ce430f860a0c3c22f4a9b9e7a1f8253cc05923911f4e11287d293cf015c18383e7069d1a5e269918c8313186493e414f83121a5c0a749638bc20d949df4873823a045c7c2487186720faa3dfc6b527f11ee613581ee8f3713ac19184811ce917de2d18ce682d717dc3cd816b1722544ca0745f78bee2df459b816b17222ee45c987b90a0e2dcc3df938f161a10cc3cd8b2310ce258c9ed84a515c22d22433cb99137e24aa3dfc5f716fa2e4c3dc850716e610cc0b58b9117721e6c23e848b09022d245b393d509e22e2c2eb85a317091e6e0b58b910bee2df43df8b6709021e6c1668ba68f7f1e6c166816b172217dc5be8b37237e48cc4b1479b8f7e2e4c32791450d5a05ac5c8862b0bee2df409b86f10d522e2c28185230c7651ec5b984e310ce2d248d7848116ce2efc95b887110e61e6c68a47bf966e393c59b816b17221a5494c816b17222ee459b85f716fa12042478b6712c638ec586936d1401048626383af02411e6e6f385f48e27109c3118e928a7f12644ca416b8d6217dc5be816b16b214fc20d94db169114fe3df950116ce17dc5be816b16b213ac62086310f361c4c5b9842909462d2418e84450f261ec429f479b82d62d64a808b67259618bc2fb8b7d09d62a6a389c4f50cf6459c68a416b82d654045b3416b82c22d240b58b850a02310431885f716fa0c8438985cd14f20b2c05b916915ae19e45b98b9303320ebc1f7471382d62e140b08b49064217dc5be84e9259618b462087131cfe1d9c30385650b66279a3acd1dd0c3237d20b5c161164618c42fb8b7d166e21c443989b912c631145b3879b0c9205ac5c982d305ee1d643c28bb70a06141c5b993450cf610ccab58acd22d240fc01981b51c6905ae4398871188a2d9c2808c412a2631ac5b9934502820c642808adf0ae2188c3128c5d07e6386c0b5810a98d71924291926298bb14044d74c4586861e842b886230ab2115c70e939a988317dc5be94db1692123423f9522981707ac7869018981306c41344bf38a4e35e25ddc4ff264d2ee628187b895270b2c74447b98f72258c4dc8b91152617dc5be84812a412a4e59b8bb917251ee62fb8b7d166e2e4c5dd86b10f7e12645b38bb715261ee25ddcb370bee2df45c98b91091e2ee6727880486ab0b2c1aa4bb789064bc20e0c1e503812ed63298367270d2ec62769400975f18ac9a14ba7a5322cda562cc91031a45322fbc5f7158a21c44398ba58c9e384a562cac5033e258a562cb23158a2cda5d0c62d0b4a) (ReplayFast.packedGroup 6 0x82c6d193cc84170ecc2e380c52505004e53f82c1195e005465884e5196a305446b8cbb018a004c2ef92790de20b340ca8cb90b8a1fdc93d82890c0218f41618f171782082c55782e516460b2c6f3955b01bd0a263a785b11441004e65d842909ca32d446a88d3018a32dc2a785a30c7632e42e293a522a61c7c3fb92090e9e1e6c024831b0efe1d4414582890ba2004c26585852586301a2d4d22f048115ee2d885a314550b0653f80c50582333c65f8cd52a62172c276870f254e1e5466991530b463344a9c8ccd09022422160c75314fe139c3ba85cb058233243ea8cc48583544c53f84290d5a031430485f719da33a42a883b30b96139c72e82050b520b042bd91608bef172c062865b0bed182621483230b96139c062881d076615443fa881b102e140c3dd87670ba21a943cf87610c6e455c2e182c10c112076062917b19cd205e1d984608fab03148d4477589ce1d4c53f80c5198633942148ce30b8e0ecc2d491650a0649e4670863b0aa622249b34753983a308c60c8c17064613b42e58c2107661da43a98204898f0ecc273832308524c6423e81410f2e1e443ba879f15ea537c263479b8aa203143a791610ba20b0443f465b8aa20ecc214832309da39fc8a985a9266a196c44447538ba21f8c655474f818a23ec3f18cb28bb74fbc3b4459fa24e447c261906081ab126c73d40d38a2a3aaa062c6770ce63082036c67522c501ae1988a3680d3005405b835504fe0a04280817b079255f41e181e1005a0c2202fc1e52a31008e17f8324804313c473840158046005402f802100d601a406280d505060734100405f81aa01b402f859f01a6001479d405f8042167c0358069002a008c100805f1b623cda02fc06d25b1008602f88370042176c25188428bb74bac0108842842f0b3c10b91468043008432c806d0579111e0b5829d8b8e25b214bc675140902ee05d807c823f172c3cd4021a67e1d4c010811f00da20a440f829709ee12a45df931b2616175c40e83191046209214bc021023e01b440f933f092e216a036d33f00da01a4503411f8ea621d40108817023e067c431411f8042205c99f848109d201b425293030bb6140c086844680434cfc0348021002a04ac14b843d023d0a5e095933f00d2008400a8297023f047c099849d25ed0a5e14b933f092e4bea14bc75310ea1d3c3ea812b267e035406980c500d60694254882705260bc414b886b20710a5e06a80d3104e0a4c17880690e9e01ac14e81311f420a5c7ba4827a5ca214a3eac12b00d601a40108015023e2414099863908fa19849c787f111161d6c70082a6853b0a7481982d5116d1e2e22a957a8ea74bcc63c80d501a61bbc178874f0dde01b4035805f110e23ac16a86b10f1619a43238c0d11c51d3e3a988c90e9e0054011882703a11d3e3a7806b00d2228c41a47538af21d4c32c88950e9e1f54036806b1b691f563a7806b10960b3415388850faa1d4a425c5d10e9e01b4035884b110a0a9c0c4888f11321a8c73648998ea61f04468488f8af2223c3a9484b8ea61d3c03587d59f9620d23c5c06b21851d4e46686b10e9e2264334474f8e9e4e4425181d88e9f01a46bb473780b65332396c72d0e6e358c2d98ce88e6f16b42d38ce48e5b28b452a85a514b50dee1bd8fdf261244c2382c63b0c7a27e2308c6250c361884313859d29da4fda2edc06902950dee869837b1fa116362d38206895f12bc73345498ab206bc2b944cf85ce04da25dc3d902a1118640d84399d162bd2203c04d01190f2604f9346876f1cdc3a9435d8d1217b20cec2cb0489009602780250339025e04b92588627133c206831286b7195c23b930d0c3e189c0394125a292117a039c4bb1095009601281af024a06bc03942658cf618a421d826484db0b8421a937084cb10e40194125809e07442aa8264821354dc3c54025835e0094039c549006b482c2f84025809e06bc03483a1004a000c01a839d02120edc926858d00e6562430f8a14821306bc80f81d0806b0e741d081af00d2453c50a4025804a411402781af03a248f401a40e5807e3b6a01ac1af0212482c2bc803501ca0dbc1ce87db004a41041fc8125013a401c8219031205e3f9c1ad80ed007e08943ea876a824b04241369317035e0094027807300d24934905858d1c525622084c04f00e606bc03481091ba207ac60f80cf01ba3ca40e8856f2b1504260d792e7073a013c0e8856f1b2903960d7804f01ca04940f480dd03a20c1c0844125860e06bc0278dd103d603740e8810986720f2a072c307009e01a40d783bf014601cc1369317251e0f5c2308339076d00d60d7804f00d23c346f5825f03a237441978339006a0f242078bfe806b00943ed874f044208e41b790071fce410c01f8034804b1f6c1ce836f035e00940db8deb03d233748ff92e704da04ac072801121e903962bc806301ca0fe4382835d24ca0494806900f0212406a092d17f0022439a072d023222a45048bf84070c2100963ed83a1073a0dbc0278073035e01a41498025204644f48988f1f025e47440e88709065e0ce49618c072272028c1df8d4508c2407c99481ea804b0a4c1ce836f035e013c03480e50a923c440f58c1f2416033c06480dd246e04ac0e8832f067249341e580fb024a44dc86a90c722220ff407681850049049609283f900c61c2492b92c3180e)) (q (ReplayFast.packedGroup 6 0x7f62c5800303fa446c0f388428b1749e406a8a130cb20af44b48e1f17561fc43ad882e8a3749ac10d41dd93264df20cdc6230b1e11ea0c4c5f70b8e32d206ac47d0cb2000c0c4819b085607741ae85df0bc6164c5d3851b1752162c06a811b831e4a6a06ac63501aa046c41b451b8856164c15e851a8b27164c50a451b846a0a9a1aec00306ba2ea41b5851b03ce079444c881d13e9146e215865500062884aa981950aba2264278951329dd0d7646d842b00060af423a8a150b1e0d7431a845b1d3249ac10d822e88eb36bc85b41dd8312066c215847d0caa11d20d1c4ff1d31066e32c8a0d1a7616c40ee4189800606240cd85170a364df42f181a301bd066e23e81890006446c9be8a250bc6066a0c4c47d0d6a196400182bd26fa22140c44a2b8d6a2bac17a41898bc617840018a2501be361c23985930311289635a8a2381f217d2510cdaf0e99066e0cd80de941b16d42d78485147d281e35a8003140b22143df49f58d1217ba4d3cb91092a0d3c98d49938bc61784001877e9323225422f498b962a16bc58f49878bc20d942cd4969969a16bc5c44883885a220a499c677142d021e00182e106ce188c98180c10a36145c0f380df010e2832491c65504c2098c491492b83ca0302484c15f1b95241e1b3842b092e285247ec1170065220e31a867b1105005608b801491a717441f248d18ce247ba464c6710ce635a244ec67318a5216e9c191c32a751e9621a885a8e8702cc1a7454b83ae2d2a265c3190537125498d41d795fe075c1628b150996152c63291bf12f6123c4958ea10fca141c14d8c628a9746fc4aa88671685132e57f8b1503ae0b1459486b509fe24a423e854b0a0617620ebcaff0c7a004c20182c5162a075c2658743190e319475086610a06141c3f38c630cce13d444e8e168e871e946608743263e16c451147438a06141c3a18cbf029a13d470b47a5925212045a144cb9986319c265892883af2c54009840315fe0b145a28b29167e067c143862b018a24a423e8489134e2e144c985a31322075c27284ed131634744c342c580262d3214dc2d922a249ec3d2850305360b1239fc50711f90a6e0a6887a83af190438a86d10e7e2024281829b0d36075c2e881fc8807100c5d68403120e300a201cd99059e100c5e7421d837a0872106c62d204d004e10680130c171ab4a8044bf8b9a4f921bbc2cf06ed0ede33c86ad21690836464820d12a90c6e2d58ce0841b182c10680130d5a193c46988d118921ffc29183c50bbe105a145c4bf1b9d0836305812b0d5a004c33c90b5041a0a2c18d89090b9a2aec2478ab286370c6c2e68a9d15764d34547431b98ce33949a68c1c85170834095831b12122d2c247828a86374e5406287150fce452c5a5420d8cf2004c35690b5041a0bde18d83b7156908361068b4b091e2d0a106c013272a0bdc06287150fce2d2c93a86790d5a42d40628b43162a47b4281820c85ef1ab40628c671792336432882f692331eec3b08af0921333949cc8cd8920b10b473d8163193523ae1078dce8a5714ac06f48e391c623ac1ec83d51fed23ae87683df1ff1238e7fd90f907ba43ba46bcd4f23d2147c8974309861205ea46ac3191cc50bde38a82f691a72d0c2718b4091a32d0c2758b3c919b456c0b548c9a37e004a460c2cb242d22de0da935a8c17280c009458d89f6182a092c1c5260209d43e287290b19005600a8124879300541e4435b802a0d6a132c01504c901ce00a807284db00541364899802a367244ac01514f1223e00a8db2911700546484889802a35ea0a1c0150285221e00a8d7890e700544394885802a24ca43fc015188921d600a891890d700544604863802a3e1242dc0152a511b6e00a86da845f00541174853802a386a1bac01506e9074e00a81d2901b0054406484b802a27d2423c01512d111a600a846890870054ab64127802a049a1dfc015077d20de00a8bb2906b0054ac24829802a384a1ebc01507ad209e00a8e34904b005480e4823802a493240fc0151b35207600a8eec8feb005472547d5802a379a3cdc0151b911dfe00a8e0c8eeb00545e94753802a462206fc01501bd00ce00a80328e9f00548a7428b818a4f2c145471f893e362a352c323130d182e00a86af2a89182628a8c9b2ab2136a009c01309ea193c291927924c517de2e585c51971176e00a86511c25161600a916f0a2a2e921bbc20f0e910b062768323023e17f42ff91e506ed04865d8933680272cfc090863100261ab453f867922d22d145a084e5018a29aca8985cd168e1c3c3c388468517544c66d412182422cfa106c0c524f20a2c55b8ce70ba20832145c6ad24f21a943288bca82432d0400982c1051629fc94e812089974cf466c4121968a0c6c5a584e5085203143b487f70e1e0c643cf92a724ea2d1c5ec8120876f172467142c1802606c6356867922d2182c002835524a606c410f826904ce1a9a145c01305822d145a084f905160c6c062801509ca10a48f38e7f06324764562431b8b9a171455c42c180261ab433c9169016e55f400293b11b790a2e23e8d8a8417082c98a4013967a004c59f4289a602071413a820b876e1f12009c01314fe082c144828b2a263342145c28919a60c8c2768a250b4e454a144c3230b96176a105cccf0852082c93c850322ca338a105cccf085213b46708ce30aa6) (q (ReplayFast.packedGroup 6 0x171c57741d783ae35ba4fcca0300f5273652c89f9139a282c2da8a1a94972b7c03d4a479946172455448d789fa0fba00fc01f1b1e3f6c7dd469b8c721a6a0aec8d702ba14544004a4582d6172453744458c0a1112520c9ef0d35075e0eb86592a2601ea303c20f1cfe181c7014a3982d627044f589d5241e27824d1cca11ad22bb462a85b5841e22ba2d7c491090a268a0ebc0830cb2075c2da85af13c528d633b86731531274659b941f09ca2b6a042cf1101090ea61d492cc8107020c35684cf16460b942fa889d236527264e889c90b8e2aaa518c4ff0bad28ae411925c9443148c278926285cb0b942f392a493cb148c6d64909822624224c8d3bd0a06341a043ca5d14b228e45238a4d28b62902042c1eb04be08f2041c083010a279400189911112021c35a849d086e4f6c28b88e893eb1274a574991810602144f2937d0d6a4ab41268283146a425a4b4c6b511d1227e00c834914421e8431980030ae2188c30e8617132108ee35a863326fa17d444f93a7230a316411d88ec913f4df4319925d262617846d5833311da227c4d94831822e115a350c1950a5d0e8e58e82d31661064e41188530ae1021632c808313ca021c4fa8659010627941d1800310ea195c25286a1010627940018875032612940438d2b01090a96152896909d213ac2d58a308d4322240178b67086e044c4184085810a208c2a4874d1e0217d42f886a101b63042042c0030ae20eb40428852854b28ac15284ed0b56343249acd5b0b5629420c9c0870cb2020c4f28577065e0e8c49a8b670ae6185c3118a19057a4f6451f81130a5e064c6bf49f5800621d432b82bd13e924de0f5920b288924d600185772032208a461c8c30b5624dc515848f126924de2408936947f129475a4a3d82d6171c5a74a2b9a5a16ac51e49b79a7a16ac5224087810e020c4f2925d0caa4c4c515800310ea196415e821b136d28d692e8341262619540e685492455021e04389e4945b19542f181e70b3128ae1ce802525991c6e572848119f50e8e1d187fb0c2e1874311936f000621d43198d0487471fec30b861d0c460ce4486936f000621d431984a5075a0e8c01282b11a9a1c6c11c85f108263042514d3db178616420c8c1911b0928961eb8ef09433189450c4a21800615dc2b9834910a5284e3128a12943f23c446e85769433185c4fa4a15866615c2413c5770666209a509cd510ae527d615689f50555222e2ac888a941b126c4584a098cb201ea151c25f054527d62a48c1e93cb196403d8082936f155432a8633000656242a19546913f1a043418bff113e17d41f782391efd264e32882e70a3e1aa24c5c5c707664f0a1d4c025075125a627484eb19f124ee2e585c51a3124e694d85ec92430cb441a48818b962202455c4ef0d252276001857a904318e444e88210b5632747138c50904318e45048a1905a61a6c4108810913b18e42d185b11416389c50d48218eb628aa041c82113c6020c2d58b829043020c238457b8faa17d21aec8210af60d7444e85ab1a1122765048867143120be1ae86390cb220bc2d58c9d18a232a46e987e8905f18e45048a19147e1fa42408dd29043168c2d8950d141624ec4338a1a874f12041d38ca88f4f168c2d8950d09022902398cc9d0b5628621d3c5ab147d0d961b283a68bef127450345958cee22721aec35d149515ee49c85ab136d11c62d185b113c9116e215847a874f295c2d58d6486cb168c2d88a5c86bb16ac6a9433baa1a2de20fbc43303ed0c6e570857b15c20c6c514432b8866149473642a589d213b451a40d58c6a19ec21686288107020c48380d4810703540438082846b29142d88d388237248402a40878caa0d9c043930305c210cc1bf88ab0235020e06a86550b2a020c2f083650b2e544c06e8659057a08d4290408388b607940f3859506ba035400183670e62189c15293f7142a04ec378847d108e11c40c785d10006037c28188210006020c1eb832b195a0e9a195d27306320cac2688ac90bee17fc73f8b6a810749cc3158083074e0c6419d84d1159217dc2ff91ed1cfe34c2398c59508b6079c32a8659057a0aaca8982348bef13449398ac92879165606a83670caa1654313847a8b2b116c32c82bd03ce49e49108e428b1f1c0c5cb44758d0e17d2238c2cb00a9116e06a83670f4e196415e93e686bb0d7406a436b943e16c4650435d80060d9c24e83ab074634cc9d48a071b7600c41ad4189831217dc67141dd89fe188c439845a80ab08f402a824081ab077421580d50caa0d742e885df12d22084281929703ba0d742e880d50bbe25a441085030cb238ec15e83e5059a0a9a1aec1dd0cb24df41ae836b0e610d7671d849b06b90dae0ee88db0cb2000c15e847503ce11c49fb83d706d610ac27f811d1c5e117c39b83c901f217c2238c659057a035432a84710a0635cc402447183ba236c9be847503ca1a54215863501aa195400184710b1e4d8401984ff1c3a047422f80571c5e0c24a0e95710795163e31a836b0b1e0d7c4d9821b11760242238cecb0b2a11c21bfc62308da165a0eec1dd0a060354509951312d20dfc4c54731aa2625a20eec1dd0ba249e406a896914260f94169898a83fb13942748c3a83bb077432a8659000607f425b882f03ce066c3988596905f077432c81fd096e051c23a4593a7da05aa2c5c7f50be1) (ReplayFast.packedGroup 6 0x107a09bc08301ba036c17885610aee15cc3118617026e28fc46141378632020ca4386610fce1e4c09b88c906c621642d588d8826f0dbc87190e1213641fc1d081c71f41021e0d0800704b218cc0eb8003111200bc5b383cf010602f406e8b2301b60bc40058f370992521c0f68659056e17c40fd85d10826021c6068935044e0d2a05ec1a104b218cc0038083017a19e43568f37113a17d4956827109a204dc166817d0b560a9431e8b0a854b19843f8875b05ea2cd20bec7050cc21fc43ad82f513ad05e60f081791afd02f604181a1000e09640eb8003111200bc5b383cf099207b407d8659056e23a44b482eb05aa09fc3ea85eb09a205f40ad8383054a49dc0c780bd05f323241b185ab13d502f687090df21ca416405e8ff4854b068432c8083000e521c33087e70f260a9417581d700060964444802f16ce13240f682b70aee15cc18c83a10736188c31288a3138e021c0868c0d0892232442c42d58342075c4b486590106521c0018889099207b415b85f10ba217a406c852f03f624d423e88c30226460c981814b073a15c20fdc08305d616ac1b1909b03f6433212cc007010616c405f827104b22c8ca4383650f92020c19d86610fe21d6c17c82d514b6274a12cc1a1000e02fc00282cb04b219e43568f370d260cec1d34259800e02fc138836512d206de238882e817f09342fa85f106761ab42e8837306c9001e04181a103ae001c26480bf0dea29e205fc1d70342132404185f10bc6234a003c1a103ae02fc002800708fa184430f9180800f02fc13880070ba2544c4ff83e513461b341b540bf800e1744a8981d708ea17d4340861113fe0f944d1836b269a2842003c1a10cb2020c15b81d7171617c445f827f0c2202fc0d085f12a2615e40eb808300061f540be81b70b360c344ff82eb113e438486f909b21d20e7c12c8fa101d6001a0dbc5f1034209fca8985790442020c0db81e90062069c1e589ff05d6438486f90e921820ff425e49358cc21f948a88a4113d51346001884311850e9e27a84d1010618ac679816b074e168c49d8b5716ca2dc432d8b20874f2d542e383a68c2311f4041865306ce1842469c1e914f102fe4c381e90aba02fa1b9c37307c9232604183630b5627ba1c1c2eb214a438c885857f06c70d8c1c1489f810627fc4d24857992613a463f480183ee148c40043a7874e50f20d0c1a10d5a17d429ad2ad23650e9e2ff863d0c7652641d38bd689a319dc33992af14150e9ea068bf68343068446481d70a6a20c41d3885728c2134493981a101060d2cad24831800613fc71c833d113e188c4188852874f06841d388c9a6fa370c12643a7874e068446443a790ae068415283a6919323242e785ab1305232604186590a7216ac4f948578a6a075c410c90d268a525c3fd453583420d9429a81d70006208435a888518ed208629a81a106bb46fc1ae4535834214d41b248058852457a29ac53503421f2641085d126f90dce04183730b460d8a29ac67101060684a43833b153a0bac29a87c88e63020c5fd85a317f916c639885a30b62286a3d3c6732a7a12046af474f9a7a12046ad45cfa7d62d9229ccbf109022f8a1d3c1a1010653744e4938f074e16ac2e78bd6874f18ac4e689ef13f63c144e1434b926a12044db433b8f4e19641d3833a8343075c483951303ae000c0d0896306961ad44f6434b8342075c92e832f26de0d2c0018cf316ce25bc4114235a9862d842768b528343075c11a8539033e068452b4539846a0d2c0e780830cb20adc17589ff21c241fc29c91b88bef215c4b5423583ae08d404181cf0bee067c24e81a10e9d1fae3f58bd509da2f7a3f5c4eb09d22f4211ac34b046a27fc0eb808306ce234c40242358fd613a411a4805a7e6365229ac0830cb2073c15b90e120fe46e42748535100a08d21a5c34b2a720d2c35a81d7000623244b189eda55a1dfa464c34b033e23240d0847d14aa075a4d1c08314b123261a588c9134617dc0eb49cb97ea12045f349a3959229721a5c1d72a26325c1a5496f8a9229e21a5c34b159249cc0eb808314ba11f4a8d94af1b7600c446d9423174d1d3e1b3865308ee188c3a7859d0036019469747c9a87a25bc540434b8106544c0eb936f13fe268c3e4836b06961faa3e4c0832a26075c9b792730f922a0454c896f0902272c2e485cd1aa9268e3158a4d14c227b478b860114a10d2e11a84810695260e51c89dc92df4e3c54394dc88132a9c550434b8c7a49cca1e914b0fce1f948a8834b04e217c42e893831346285c2e28af68697452c3f8875b0fce49cca9d82f51346285c1a5414f8812053a42bc983127e215c4b74a8795522a1c2e28a88955317242e68bf8954f301442b8c808f9327fc55494dd0f92174423e850317692a065408aa7193d27fe0418373153a16c41b58a11059e27fa554c62b0c7247bc54ec08313de16c41b94a11942216c462a4a9b8bc6166a528c8c9010619645268a6114a2172454d943d0b6227ca4e5c9cb0b622b8a4f6c08313da16c45d14a9b97f62fbc24094dc95332b5456985c91a6929e6329922a94c3020c54385b11385297604194dd287a18f452c4611a7521844a8d830b06a5296e2d88b0894b327fc2d88bfa94af11f452ac3672aa12326338867314c22322528c0832a1e2f82526c08317f216c44fd4a0b8cee19cc62b45cf8b9e)))) (q (q (ReplayFast.packedGroup 6 0xd8c240897f02b20bac13e8eb91d763cda1aec659057218f41ae8635076e3cdc175827d1d750d7627f897f091625ec2eb8bbb286e26020f7c06509122cb4032848f0922196427f81ef038e13fc16581f5149507be03284910cb2152c0f781f598ba18d41db8f3718ee0bac33d94d9001507be032848f1661071e2eb8c648243132c772408788e218142cd406582d601944a7808700ca048209ac5c914c904860038afd0cc61fc43ad89d3135a2992043c12100ca196404385c7160204ce16585010265021e32c80650242001c15d808728e6005430782cb09c21fac099d38914950486032800702422c2433187e70f9e1ef42e285510ace206c58181c306322ec437a41218cb20aec0328133059604841db8b071622219c57d413380ca2bf2086c7e70f7a132c40d4065821a196415d800700ca04cc12c807a8267127488440878c663b4c79b4065800e18f432e87e70cce043432c82bb010e07bc09a8d2b0fa60e9c0fa8ed700ca12dc478813280cb35b400390c5038e49749b78a7900ca06da0fac6330cb20aec0fa807b0cf213fc215864f036a50940e641f59ada001c5e290c5038f4b9c7e58f98826b043432c82bb03ea071c32c82bb000e04d20e3d3130c66001c2b98ed30aee243431186170ab2155c1a08c2f08d2071c2e4834a84d7047408b885283eb0434056865909fe292c342807b262607bc3198007057610ac3278c2f087e1f4a0f7c087000e196415d81ef1ada2c4c534820f218907be043810d0cb20aec989835d0b7a01ec25b908113ae07d485281ef192a09ac47f45bd8ae615dc48685590aae0d04446846906950d76043810d0cb202b403d835d237a392408e811710aa214a1aec0070ce62234a3c835d18dd021e003810d0cb20aeca3980150d9e16f409a87d3010e4b9c7e5934d16411f4e9a689d48d9f19640869473002a001c15d85bd026a043432c82bb010e4b9c4eb8fcb166916f616586330b7a01ec33c86ad203205d40f045bda62608840e384c903d9005616584ff149602b4444833d0992072c00a41f583ea07cc7d485bd219d071e2b0836f221215dc84190a912263eb40e39102887f44242bb89131145048627b88e7113e04847654135896e442208fce33077e55f2086c10d023e4d3458f41219226086a086c0070c7a19743f387bd10364c542a885c5023e1fc43ad87e522a219cc315810d024251e441784e9087e46e43ef88590d6a275442d8dbe8243047c08680070c7a19743f387cf0e5a1fc43ad87bd262a070c33382cb21722c640908b16821b001c31e865d0fce1ef440d8319023e1f3c215829b1776115c3e9810d0e5a0edc46188c7026a255c9308954826b1fbc3678135271e2d32463cb4324c22d4a461c9db24c22762307c67328f1047e003865905762ccc31e865d0fce1ef446187cf0b8a154498a881b03860c641b9811f0c1e1274463460f8c1e3b2c79b411f90360c6431e88c717762cc4595811f1659231eaa78b2a91872ccc98a88bf93ae0714534489f91ce187c10d845f1c8249aa44ec4e9160d22362e485c7153d0d763278c490a460d7243fcdfb08e226a242cd14b0fce001c31e91930aa219cc31584711bf610fc12c87df163920c61438b1287470e8c5c041098f9e199c5508109180a083c4998dcf09c20a2c1d789e4905f001c31e865d0fce199c5378fab16311f4e003863d0cba1f9c33387d314ea3eac58f47d7928e3eac4ba47d3800e18f432e87e70cce1ef433985c5103625e418c83a705361f4c5398fab16391f4e003923309c650a49a68dff16361ab45654383870629b23e6c3af189114ae296852a8e5b171439647c98026332a396d1710aa2464c38bc1c306320dca382c4eb12f11bd61b98b008c27097c491419b8c2e066a1bfc65306fd0b0624082c080d30b2c034431b86361cb2072c0e701c903ce30980f28dd3038c3e94065835e019202fc55d00bd1b360178b668d931abc4c946618aae2852308c42f0f99180e34281e08b63006434286830cf6012c02683088b3713a470c453f8ce6380a268c62d0c0512f6324853e88e313a447d444980a21c5a20fc31d0fad104e12f8c0a80cb006c0324409a0ba22321fac5c516e50f9642a887e874f24f47d5895087073eac58b4373918255245ce436b9562371c2458ad086cb3c4c2ff941486c70d8c244848512f50d8e4be849118c10d76186845a8697001ca3d8cf328f10cee134859a85f30c8418f899885ab20cca3c42c98c561544772843f0d910a9600591a5118e11ea145c2871f56083c164828b18f509663578d8c844f088c57841fb9b1244ba0ebc4a9263506de53c94b128ed06865bd84e916c905f66a08c39190a3eac56c413796ae13b45b241098812321205fc9e10902277205ecb0709022c0a043c36709921554a598a78800f001c0d083b703ae001c41880870c6a0684041865906ca0adc17589ff1d763cdc1ae40ad867a15da043c1d7120e001e00381a103ae4e2404381b106ca020c17589ff0cb20adc05f8ebb1d7209c479b81b6810f001c0eb81a1271202dc1e980832a260bac4ff822106de196415b90e11fea039c05686e90e82107c1fc836721b9001e0d0822103ae0dbc041865900060adc00382590c662224264802f03da2d9c1e780bd01ba036c1fa8b2305e2002c79b8087026e49dc17c90e121be3fd41ec80e70212) (ReplayFast.packedGroup 6 0x227458140bd8e2e206a055c0bd06ba06c40438673000e196409a817d150a1724a3c896d015618ec9b78538826b0d7405e81b1010e19cc003865903de04d4a3c896d015612049b79498826b021c09a41ef859602f40d88659080502f61ae8087017a021c33980070c56198c3f387150b8a2c220d8c087002a07bc339808706ba07d40d885c7010e001c4b68baf0c76272ca89853883eb001c043867328f2171c58041efa37e1faa0d8cbd109022f52084c65f0fce4a9c3de84d0810f05ac0d880150572021c506863d0212001c32f87e70cce19cc32c819f080609640f7868b00f60b240fa81fd12da17241b5934d152907f64e88fab03f907d631e8673090211c42e4934d14cd07be0d880150572021c506819f0c7a0424003865f0fce199c26086730cb2100c12c868b00f60b240f78a4512d907be4e884e31f5630ca0d8c2b9010e05f632c8132810f021c2c980150212021c0cf91bf0c7a001c32f87e70cce19cc4bc817d08e206c46238fab15c506c631e800703ea07ba0bec015033e46fc08480870c7a001c32f87e70f9e199c260942909c605f435682c918662b3c1458d24810f0ae40848007002a18f405b91bf033e11040d8863d0cbe1f948a88b6316f22c7c5c48481010e22bc2db93828883171432f87e70f9e1ef40a4c5511dca1c5c98a4109802a0ae40848a0d0292196412c819f080601ec643868b2a260b2441886730c7a001c220887f000e1724523853b154511063398aa118fa31ec2e484e312f10b2632788008213052454086730c7a005400391bf033e197c418896d0fce1f9442b82c90211052632c814902660ae2201c50104b2292a0a4c2b9002a001c31e91bf033e100c32f87e70882324c6448c7f08520522220c7bd101e206a201c2cb235a18f40fb929f0faa0d540e1865f0fce1ef498a8b328707154c2e9864285730ae40cf801486c70c349bd42b988060d8c31e8015000e46fc1c1865f0fce199c24e84c10572110456144c195a23eac61a449d8c7a197c3f386670902127455f84419f56309a201c015237e0d8c00384410982100c15c8b52880718f4003865f254e19643158cf50b8e0a5c2018d228983001c00a8363237e12045a7849d8ce6171c38244418ce6110468584ca888319cc240856687070d8c00a91bf0c7a001c339865f08821f9c24095a909810d8e00a91bf093a0d8c8a587e70cce001c1c186730b8e132a24ec01506c6001c2cd82cb22961f9439e86730c7a196424e8a4b00f61384a898dfb0b8e276c5ab8be5162d166e00a91bf000e166c15c85b50b8a2d522dac67309950ae633982b88b3719cc2b3ccf7099708d44bc4363802a46fc1b1888d0c7a001c339865d08821f9c260c62b0e2a11c42768c70893b1294ac744418ce631f463685c709d625b21b1c63d000e0d8c3398659080631bc6fd85c7165510fe3ce87d50982037a201c6cd059613d478a83a79112292a1b1c00706ba19cc31e836310ae0a7463943638c7a171433982351bf50d768df801483eb19cc2e281f51dc90576357815c859f417441942b98b8e13b44bc429581d601f213eca6f09d229ca12cc7fb121a15649a28133039907d6220896c83df18f4003865f0fce1f3c3f28673046a1cb40e382870b6a0b2453741c7963213a458e4149816e166a032c42d173621ea00ac16b002a253c032848902920054581414980ca005424884ff0292175c57f414980ca13fc00380150922123c0a4829b0632280c5848ee50c722c420a4cbef178e17144839327052a2fc200ac1ef038e005431e8065000e07d432f87e70fca1fc433391510eb6052415c82cf1f56096413e948b125d0b3e4a08159129a4e0c2e885d328ee252215cc065002a071c0f781f5029218f4003865f0fce199c3de867305720b3c2e489790882206c3eb42cf800e25044a38159170a253215cc1c703de25620a4c63d000e197c3f386670cb205247d5897083eb07bc0e3806506c607d40ac8985002a001c4bb87e70cce17da0f7c1c703de019400382cf09122c620f7c06509122cb40e3c1ef038e005431e806508fa001c32c862b09fe0d7432f92a713f20cf462e8ac112b6345414b895683df071c00a81ef0c7a001c32f87e70cce0e9a0f7c1c7002a24fc4c0915d1261071e00a8065000e1964248848f03de071c16782b909ee175c4fc42b9800e19cc23e88b115ca306c2eb84e112f1071e0f78065091e124400a863d038e13dc2eb8b28838f19cc0038aa5038e1724270896c83df18f400382b90cbe1f948a887e70f7a019424881ef0536280c18c881b168a2e2448393830ba62e0a0f7c065000e07ba15cc065091e001c598863d0cbe1f9c3de829b0632206c59941f592fa12044bf41ef891e19cc15c84e109fa342c4bc40158c7a019423e800703de197c3f2915103ea005409084fb12b2362c2fc89671c624e0c28185d10ba62ed44b0412192b212044ae40158c7a001c32c84ff06ba2064090801512bd0486003812086bb18f432f87e70f7a11f44ae848b0856255422c833d0632206c4af41f5800e07bc032848903ea2c64167c2cf140107d60328491000e07bc165863509fe07d41ae88491462100c500435d891e12442eb8b4283eb13fc0328491000e196415c81f50a950ae6247863d0cbe1f9c3de847d0856116418c881b16f107be32c82b900ca001c0f7835d12fa)) (q (ReplayFast.packedGroup 6 0x96e273825a88df11bc23681b4880b49149168405114e1c7245ac18d031e4cc2116c2750459227e44f817a91671c0c39680908b8317049e047c181061f022c0c581124d13062e484c08f671ecc913824091633c34120414386820cbc0a18822915f0cf4455c26b0ae1213660f920b0e15209e26480330396209a0a1c84d028607aa44fc18b1465213632b884c913b18c433c86ab22d1222e19e8e40895f38e425787a11115225619c833d046922362e98b80910310b433d8635284e516243fc62f167d01ce2b8857300ba01ca1a3c333068e0f5a43dc62f16c5219e316888090c334fc2748d5c90b7293c2748a42833338ccabe8319075e066242cc1c514d5215e1658ad690ab277c0e28a7090a353d449e484d851e0ab240ac18f102a39b239ac4970e6a0cfe08e833f08ad21266b084e91a8520d61908b4e90672dfc2748b689063320c2748c98905f219427188608fa71f4c24794809053196494e82e10b9d20365c084e916d50306524923d0181049e09384688ff3133c59186ad0af50c26059830885531c3491e82a88f4b036406d85e88f3b4e940b547359242203238dc501016a4d4238cd3ff29ee2d821e3c3c7135501ae03588348a4f10b429389c48cbb4e5c8f4465b8c0a2252303d31502d504860908489091e2d82302c03126b1176e4548d010db5159e74e8d470f75042631581090bfa17ec813442f991e371462f42c197022dac1608b5c85f30be42ed42578ac2095a093c02b024d07f68f381fc80cb13c40324381a4520e02173c28f05cd07062ae81c080d710bc035450f8cf6469403b44b78c5e181a224c6750cb5096e339898a829f096c0a7444589e222ca210c64f14410e06130850e812f05fc04b4363865a11221a5c2a305610b5623e88d485171744a954265810625dc3f38671142d095e191831f0f9107be16582c882f313b4242831d0889056e98981ef0516005480c82570ae61e7444482cb05ca2b7c591843f02b605e212bc28b03de1e7444490190ae6005431986590c2e189431182cb010a095c1c082b113621c6a12bc6170acd07be1458a310aee00540f790190d5a15cc49b8257232217d212bcb230c4a0b9435682e71446037a0f7c71905160d0418c80070ae64064312861704ca33cc0f7825684cb18cc36684f508020992145ca09051619e435690b520320b2c0f080b30f010a2e00a8a090ca21c64003865906961e94145947b06c615d413582cf0b6e197416a4363802a0d2c1b1842108fa1fe2210c659057a0d2419a8a090e32005400382d507ae194433c863308561cd21b1d1bf06950b562db82d485171b3482e828b10a6181406a833507ad0d2e38c800706960d8c2bb865908420c6412b43638cb21c641a584b706c628221a5c57710521c6450480150d5a001c319831919ae095c17286510cf211f42c88b230c4e20bc6c042578cc6095c1a5482f802e210a414ca09002a19445f9910118911cee96594788e3320a427d873b0e3120a638c8a03002a1c641ae80170f0120068b7851510511c6e386823c8e3313ec32c807b0d6a17b44748415251919764b6863b0e31159e15e8800888b18ac22287e70cba17eca5044458f2611120f7c1ef0e36159c4b6481381ba4782407c1e5056109ae311826b08ad2006311861d18551fe6215833514511fae1a4833505710c2627f8019023a0c2216ad05d24360b520e0c28d03811f7e22580330c4e0da423d47d7943215ca3e9d1bf290a25723d3c4ff0aea09ac5e647a589fe02b4525439996c22d4c5a1831d07310a76339829c8e5b03dc1224719968e122c5bd437da1ba43841be8fa08e2f10dc3278476888b111438a43c789020f1a2bec6b50af914ae591852b0faa556a173c65105cd1c1616692a484530284114426590a60992114c003013a08a237ac68915cd08fe3ed83aa845308a4100823e8d9f00a4015855e8d531e6c8c242e785ce0ac2352c679102508b61169517291518f648c93148c1f06d46cb43c1a17642241e081f3187a4362304c62d0ff118166948575013e214a185c8a90616157a0efc1df03aa1a9a294c18d0d5104e629481388943146425095828bf3349c27284ed1a0505f678d817c8b0f153c2c345f78c5a45ea19dd23d0675176e4c486a5131d16f600e8031014609941d245b58ce253022cdc59b0b6a34da2dbc8f3238a21322dac31d0642345a2cdc31f064233f22c0c851041e22d226fc4df27f61c622bec67b1155159e33887a6878f12244da412783ee0f1c0934311862211da03ac075206510e6341867b00163ca421c453b93fa290c5278a0f139e483c531453988ce0c34a0e451389863f62225c44b0f4a00ca277c3eb1d1a007a1e3c3c701bd13462688f7487e313f41f84131a14a04c481644dd89ba15fc2c090f689bb427c2be90aa89a3427c1be90a28997016c1a8443987e60e921bdc4392629007e00f837a8983083c29f449d838a082a238c4ef0c1111063168914880743dc8558581221d0dae60f82ac86c7312474691f686bb14642ed42c98cf613d441542b990a62892145c349023a008212cc95709ce256a0fec6b5140907d63de87cf1036535457a4065885a019418384dc83df18ec31c874e836319f49de9405075e524a0bec9e523460f14055c15f0065005600a816a810f144c6d0843306c5005600a819f0156021c00a91bf026b) (q (ReplayFast.packedGroup 6 0x32c853879b1fde08ac8508235018e0324065879b1fde03e484a81c7018e032406590a30f363fbc07a8f7507f604d4070838b02a108ae85180f9212a031c06480cb0f363fbc07a8f75026a08ac17984ba845703240e3c221045608940e3906a846b428c06583d307be518c84e422da4ca142a0fcc1f9177107de0788fee838f378484641a1872242a209ad0a321520e5407a8f7482670e5c85441218eba0104110822520d602fe6f7908c811f023c0e38133024205ac7d5820f1c7a09d405f874b102209c414386b10bde17449c1827b0aa620342ef81a0817f023c149801510b5023e09a80bf0e32138420081f70d6208d40908221011e065c2e0408f83ee2b5c56e8e2f03ee048411082350d622fb4058808f23b243ac1e2816106a107de11a8121044209f40418849045a0fd4145885b03ee083c430427d84fa2032145c82100f509f641989770fca1fc40e3813322a21d6c169869b27d21fa2116c3f505a620c20fbc1210cfa20c421781c5045902fe05f8719010607dc41940bf817e20cc38c81f7aa261384a6d8c6a817f07dc0b580bf0fce1fc43e7827c817f02fc331427d8eb604cc7008121038e083c33e827c83ef048433e81c7026609d40fb87e70fe21f3c3ad82f5059a05ac107827d8de24a9414581a083ef1c640fb86628243048411a41f788fa252a090c33310660ccc13e83bf016e02ac20782cb09c246b4090844503860d540fb871882431c6416580ab235a02dc270812103860d540fbc3ef078607dc3ea41218cfa4a8c21d8120888b19f4466443b886620a21dfc0ab16f213a41df442f9a6e13a46ab440f800e20ca1facc3709d231321e8c2e501bd0efe0558b6286ef22d40d243698aa219f45be86010e910d8e1aa8c0924a50cce31886b106660d8c2708a930cf61c621b1ca2713a10cce165827c847719ec74441c989c219f44c88c4e832f192c318867b24ba15541a394ba82672cb42748b30822714041658e89026502ae05b8501059608ec0cb934523be45d4089817b00d20724055840f278204ca089c23b1c660ccc28091750226209a11dc0b70a020b2c31981331d121a9456b92310cc2002c1e8823b2ae102ae32e8a8b01550d2e9b991ea868b10a41fa433b8bfe1cfa195c2d304590c5e0b58f5110b10c4e00a82308613134c4a242ed8c5a21ea16cc49102422efc16242d58cb21f4c94e42c9923e1bba157c4fb0e3d0aae33c86ab21690aa616c874884f717241bb425f800e2eba129c007267509263168b4483cb189c30c880e81e74dd41e7937501e61f1c2f841278eae2ca2079c1e5024e047c0798e3f26ea028c56681ff1b4a0f2a0ffc1cb039200ca0f2c57325164dd49e08559024e135408f80f31c7e01ec2bb834115f1077630b862506961482093c1e503ba1a2c34881271c2d07969ba862329721bd426f41dd83ba17ac16441dda6ea15c405185ed07961a2406e80cb081a019426c8e830876221c141412789a60c4c2668ca50cf617b4956882b251614942b8805d046e103407980a30c66094c44881cd14a611bcad983ab00f5047e35a85ed2516103ca31857081e7382429194d8816b019c04d83ff0d81023e28080b507de0d141f9871b0a6a00746d283d11efe014434586b10d5a1ad439b9227236628cc34b84d504be023c08f93db056e03ca08fc147054e03ce451853b14bd023e00a8fa327b501ae003803b802a19548df803a80ab017402b81e0807703cc01d8659057a015416586351e6e15f430f821b06121b2c0474055807603cc08f812706320edc03581dd0cf601ac07983b7024e0c6401d811f03ba005432c82bd09fe18d42b0842b1ca62c3429c832b05960cec02a86131e75077633187e70f7a206c3f787850f4604242e588e51a1e54b468f412780763baa08fc4ff2a3d03ce2b0806b159200ec079811f0ac205ac339812709d6139c8dc8855088a20046e2412782120b54a3c411fa86629b2079c6590ac2073c15e9082807705bc08c8117023a005431a8659023e113c15e803b03ba2c341df8015024e03cc1544127a24a05aa01dc1190cb2158400a811f089e0af431a811d08aa13fc2f18ed3161a30fc5de81d1024e420c86290d122123eb4111824903fe00ec13d84911259049e08c811d246e023c0618362823f38ac08c806b002a158432c82bd024e00ac08f41278232113400a81270cb20af408e811903ba045c31a8b0d11b600ca0eecb8b0a35049e00a806b0cb2046415e85df0bc2178c27f86350ac2047c0188605043e049c06388bb087e177c1558621187e431484190d121ce22fc6e2822305a6299a093c5e10bc604742ad803106d2049c1d28316823f046408f94730952269a08fc117023a0f5c01981e527cd01ae31a806b0cf610b482e8e1d002a047c11783c5236d047e035905d002a10b470e886310e6057c390406b80d6188c2a6811f03ba21cc176831908fa3efc0eac81b02d5047e27f91e711421b8418c82cb119e51ec417820c80d710ac70e84ff0ac245d400a81d500d60abc27f9175085638742b0801503aa01ac23e86350c5208bc14783310c22047c1f9817711da1a9433187e70f7a05ac2c99315085e215427191b8855f1a0416e8ed30bea03dc157485990b227620eac63500622c340f281d507a24694463c5e10b410756005957d03aa073c0e048c3a8da4cca453d2b30bd9) (ReplayFast.packedGroup 6 0xe6c1d0909f1eea428c0758c4107f20024369878d245a02fa04ac0232016010404a803708ce429c81681870fc2465436c8c410dae3dd204ad0a3012a3dd4053849b122502560738095213e0fe4011900b007e0c1c020807d0da61b749168741017f0d6400780b9a05a01045cf919507f21ff438e904f214e085418440a79d0e3fbc0738307213e0fe436b804101c240b4239886b048e287434b904e812b427c1bc84d10dae429201bc36f01c202540538036812b0dbc07090a7012a1af405c4095861a102c1f390a31fde039c1fd902d012a008c805804101c203f40c38eb1048e0f2205ccf75014e0c1c2058efc814f119c09990a48087008c80580ff0da61b54006927102aa03840c18181214e426c206881f0fea010a040cc1329a6226a029cc29205900de35e8f74804739e473b8023006e3fbc0708053010200dc7f7802302ee39dc73c88ec81033cdc05c405b88d63dd2021d08d0dd2425201bc7db0086427402d802302c6413c816810102fe01043ee90a31eea00dc07180410dbe1b4c76e80a9188242841e98393060e3a8c85240438086038c0984043804614c40708043214a02041dc80f52146427c1b783f901e1020602080811ee9010e021902c8103323485140438086029c3b786e5010202a484f83d307ba08d2053c041232a04b2040cc0f214500f662080e31915008e053902d010200f411f8022807b008c851803d213a041c08c836f00820ff41fc841904f642ac84f9095073a42a47ba80e90daa49c409080be820f00f484e80812146008c816810707f20fdc84f90a1073a028c854827b11261edc0038a4e820f046484f813f02fe041a08cc12f214e063c01e909d2146008c02080e1073a10448548f75000603ac06f8247023104fe04090a52146008c1b78041000204fc36987db052a3dd209fd22d248a0d640079280825f40b48518081214a008c09f8f75025e053a09fc0810a0600f484e813f0045053e1b7814e825f0104097414f81d60fec29b8424827f0e742394135a14a428c81683fb0a6e01040c187fd026a1c2484f87450a1a12e426191a5214100f63ed902d214601047ba803d22ed04be922812c8103008c252812e801342a41ab8f75008249949428c4100fa02047f780091126228c3da84dd04c649da09ac9f70d1904be851802306de04bc84e83a10736428c7ba80eb213e01040b681631fde413c01b8c410da61b54006927101523b741e990a10f1603ec816817f080a055468990a6825f04bc098c7db1ee904be020816d025d008e9768022825f32347f740f5827e19aa011c0f5004645e207ac0230f6e4a74852403d82c61b4c488904e8047428c0988f750046429401e902d025e01040b1904f0ffa465436c80f4826300f40708406825f03841c28393213a3dd402d808c825b1ff40834119943a041e0b1904e807b046401187b7177e2eec19e90a92146010408383ab295e00f418690a107b202fa083c12f177500f64cd899f0b462672011c4972146008c24d81068047126c8518455213a04b421e804101c226343358f75007a45dc36986d5248a1c8c01183250652427c00785610026119c4cb90a70a124a04816412d81c20dc41c4909f07723dd2083c455213a01041ef8fef257e3dd41c4895481eb310405fc16d1fdd01c650e902c8083428c020812b0e060104038816d201501c607a8f74808304ac73b8e790082427481680bf01b604d47ba8131025a402c22a8071060a0e6c265919b06da1554083878a80e33fbc05f818f214e04d48168f75025a402c0c6909b00e2018c07380951cee39e4854814f02de05c461f413580824274095812f81c21cca05fd02d00e2010484e8fef025604d40fc90a5026204bc7ba900b233242a41b7839d044a426c13082f1017e28ca112d09f000609ec03180e7012a061411290a7108e42ac26e822d0e21089684f80e7012a14dc0a7872f21420f648b9414fa15613740a741f980824274038902d025639dc73c89131eea04b48058807146504d60958e7707020a9a05fc58d014f000c854407f9e42196a038d02d1fde03840958041213a1ccc7ba8037212a039c096900b00b642a4449839500fe1b5493880710dd2029c835908d04424af2026c0e7071602a2020c12b01c201041b7838901223dd2020cfef07be0c640958e77008202fc1c0804c817f09ec1ef80e7071627c2026d09b013e0284051904f211a0fb415f88a4808301347ba90951fde07e41ef86e30f1a05440208c690442089483580bf215501367f7822b009e0134835900b2152158c09a83df008609f4145909f0ec60e7c1948443214904d6095813485171b8c4f8427d87be010c17f832704fa1d7a115c12b045509ee1fe83fb2156211c853422b81c248da0fbc3df1285071e3818fee826b038404840f5825a40b2078c3df083a27c2070c1f701e2030c065822b0192207484a80f51eea04d407081c70eb9038607a8f7501c204c2078c22b21460f4c14540e181ea03c47f790a304f6427c1fc822b019603240618f75103a425417980e083f34a140fc42f387a608ac0788fef21460a2e1ec90a107be1dc484e427da45a1a3213dc4670457428c06580c70192429c1fd80f50f3603e47ba8fef212a08ac070c1352146038476181f8845708ac84f80c70192032c851879b1fde0f4c1ec8235861a4282115c0c70192))))) (q (q (q (ReplayFast.packedGroup 6 0x17b401b84cf007a037c15e82b125624f6201ec0a1013a000c49388f71e36243c5cb83b30b02432201bc02500124c4c2b985590d5a24dc48f88a2804b536c486815b13d1003611792a0801300242bb8573073a0e849864009a9b600940278a79006e002404f80a1013a028c06180cf01a2000c25a92370bd204ac78d803d05260044006910321fa3ffc862905b20760fdc0738251012d00f600180a3056e005487e890f124e0ecc47b4009806e009453c800901ee17d435690968013002402788530ae20e740c981b30062221c01b802514f2536c319923717da09342fa803d106e5604981403d8d5a0adc1758015005d00de004802514f2013ca6d803710a6221c0c9857103660e742f885ed01ee1ab476380398e9a005415b802e806f4df4027809f0186033425a9237094a00dc1ce85710bda188c30b86890d5a2b9ca774037a6fa17b425280d1019a028c04f86810d121ab40818472805f2e34118802e8047009c016835a801318cc00483a1073a15bc38b8339009e008c91b80890fe6031c065824d0d021a24ac4920101e611cc297815f0205008e00483a1073a1c5c21b802514f2536c2c893031896186c011402f981a439a011c015171a0adc012800d0b06100c20a87a511d21ad4484929a801310dc0278803094a15c43128617261a460c51f8437005e009c01687db031e221408586890a8a1ab4232887108d214ba000c0090002429a004c00d006e00fa000c0230002428c00490a107b23fbc020800d1eea03ac0b2904f2152000c1fb80e1031e104406f824700e1008e020800d1eea003c1b78023201600e485180eb00fa1b743a08009158e428201bc00f06de00347ba800100124284020839b2146427407591770dba1d0437f400f806e429c007909d001a3dd40208053232a1b648bb90a2806f003c84e800d1eea0004011900b0082119c236814b214a1174221838d1311003e851902d008200347ba90a9072a008c805803901d601f43699245250a000c000830501c21f843fe8187209e429c2088bc3001e0f22006c0010086003485290a300124284011900b008242740238301070a0f5422183250eca1cac85480070925000684f8009214240b4000804b007a1c04603836f006e0384091906b0046402c07e80232016011437c8041021d00f600490a1213e40b4000804b180e0dbc18183ff006e008c80580fd00ce026c02080e123a21c743fe917f0526429c827909b024641ac022803d07761de435f81ab1d4a423201ec0e1013e1dd4004803c8097008c80580fd0012428418183ff008203843b5876f077a46541dd91d10e3a1ff48bf8293214e413c84d809f0eea00f6752923a806f40b484f80092142008c80580411eea00e42688037180d00068168001214500de3b792c3232a1b7405d87e080030f4c011900b01fa0024850909f0606019c04d804101c20f641ea8fef213a3c2c0b2904f02fe00dc07580ed1eea425436b823304724294846906b000206ac361403782fe008c80580fd213e002485080370e02495c91a80b502aa091c26190a7031e1e6c20a90ab049e095484a8233211900de0bf8023201601043f040098012428a007c0d921463dd4075806101c2003c84d81850f5609ec8d580992119003e137858a8013016c84e80090082003c36991771eea00360a2800c801f016c84e8009245a49143468037213d003600781c68013008c0078fef012a012c004800d213a0f9c1ce803c801b0134827800d026a429a004c00d214e429484f80232016013482780ff001e3fbc02080810012427204ac00d007e429a006c00f1fde003405b8023201642940078fef001a0f9c84e8443008e428c1c283d3009a413c07f804111361bf439c83290ac2073c011800f1fde00341f3909d2016013482780ff07a6428c02090a51136011c1c284430dfa1ce4194906b0ac642a2006c05b213a1034011900b009a413c07f90a50082226c37b800d074a12e40aa817f2059016e00780091fdd013600781651fdd010e070846a807f3dd485290a30046402c0208152807b0c1c34e8478806f119c02990a6801f428c0738023201600fc0208095214a00dc84e8385088627c40fb86e3001e1bea01bc095214a428c011900b007e00dc85083d907ee06840264037814e0c1404a90a52146008c805803f008200dc01e90a70a6e0fec026815707a63dd423c8051073a1a7201ec0a7006e0c14070805b0146008c805803f0082310401e83d308f20c2425c8043209d029e04a90a52146039c011900b007e427c1bc83f9009a0f4c1ec90a1060e52e4851909f07f242941bc8041214e14dc2118789080a40b204ad0a30046402c01f80950152427c05386d72139029e1fc80a68153039c011900b007e01041cf8467214e40b402980fd0e0249c437c89f10152044484e83d3087a014447c40a787be0dc40264095a146008c805803f00823dd4646909d014e00f41ec80952141029e85180411eea323484e80e709a200dc23390a1214e3b74371925700a7008c805804100a500261f380a7061a0022053c02325b6038402b83e7060e0d4c0518f0b014e0b5c56681ff10a615ca053c3e70ee1002607083e71e160b2c0048e870bb612642288a4a8013427c02b83e701c23c2c183836f0742125c7ba90a306a603ac26480090db61e3407d80b8812b0c1c020809506de) (ReplayFast.packedGroup 6 0x1a6434f8641059a253c7949589068e150c158405f8d6201844af867b09e620ac165805e80c303844aa80e7001a01844b28071093210ac51b88ef11ba1b12038c00d12ca2554030895d12b224b42d9809100e208ec4ad40e992be0384026895481cf03844aa847d01ce4bac4b240e7801a122c4af807712b90386a6d8965001a257c00a82bd0069034e0038964809b255c27585610ce2013405fc95f001a259405f944912b102fe4af800d12ca1b9c4ab849f12be02fc0698954817f003405f40d392ba034c246895a81a7106c19184ed001a2594373847d0ce2172c316867b09ea2a4c069893d0f061e1ca99892c81a70f841d78f9d0a061f62029c95f001a2594a6d895512b213b46db400d8cb20032025c04b12c2255c2e5930f0bbe014a025c04b12aa4f1c025895512ae172c316896501a64eb49538323052e25644ad84a91209012e33c89571b4e1d9c3f680d30c62012c79b893c81a74ebc4b2404b92ae369c3dd87610096256c0b5915512a1012e322851d0a2a11c40258acd02b9012e3288077100205ac4ad895f001a034c4ac84c70095034e32886b2808b14c4022816a809b2e844b0404592ba1aac32886790c5a19cc2e280450ba21c2c026895300860b3406990b51279034e8b6892c808b25744a885510b8a18b402180450a7e13ac025c05b12ad011610782ab127900364b28045001a2582022c16b12ca00544a9804b12ce174c022404b8c760204025805b12ae0c8c1db8958817f536c4b240bb8b7205aa05cc42d1cb102d62e983830ee64e0a054cd210ae5029e0b585d317290266107832a80ef026431986b500ee151c2fa92ad014e46cc11b869305b6488408f800a814f1ad495685f5015646ca03bc0990c661ad45568541110a17d42f680a300ee30fc11b919081331ad404c8e810bea03e42b9861d0a8e4f045498bec8133067c04c409b8aae15d203ecb5b172a01f45ba4099857a4df41268633070209342b993130c2e187413186330d6a104c79d87af031e07ec3d240978c664e7a04ac8c3043102462d983448113036c06580d10ea502060b580071dc901f612d816a80c3016c4b385c500c217442e9896100fa259431c8f0700d6256203ed37d2892010a030c07d000e2594023895d00c20202023c04712aa12c45034061800e2594348868b0b8a19cc31680610e1e08143ca83af02c254044aa89591076109c2ff84290b6a31d44ad408180b6259a03ec68f0d0a1a2c8b4893d12a2083c428863c80c31a3c342868b09d6255c8b48953127a254410782d306d1013e0b5804f0cf6257c038805b12ce174c03087e712ee25942198e89059621441bd83af1b81013e4af816b00b6259c2e9807d00c21f9c4bb804e80fb0dbc02d8579212e02443d2816b12be01c44b385d300c21f9c4bb89650c621ac456e826309de0b7416f8dc307d20fba038c4fd09e613e44ac895b068a257202dc05b00cf1ab42fa40618f7a07d47a884fd12b101760ed800080b7018402e805b12c9018600a950912c9016ea8989610c76020c32f87e70fe21d6c4a9816b00b609c433c82f5059a4a9428085d103ea257c08983e500bf24f42e4804280bb1ab433c8631037618c417286791e75016e172865110321b2428e80f901bd010e4a9804312a1014e541895f12b21aac96a895506421f8c3ff84830ed2256a026c531011e0edc026804fa7822592026c04d09c6256c298808f0c6a19e4216821d1c3a138400a804f12be220c025863b12c207040be404f89c6256c40c8531011e0d0c13588811c9101364ab825909d6034c4ae404b800e197c3f387cf02d615442e2893d0096170c1078950809705ac0038ee50cbe1f9c49e8673142e138418c83af07b60fac4ab400d802a001c32c8953057a0034989908312be2144a89896712ee1fc43ad80450ba2017c4a882d30fd2439c138870d023500360b581c3001a257c2e2855104a6544c4b3400d8cb2001c15e8ed11da600544a988192a26259c00685d1008b00f44a8400da4ba01742aa8a2d0caa017c2cb8599039a0c14006843703fd010e4ae8ca712b2023c33b87150f62010c0258957008a0132021c043090501364aa8043811e25644ae8677194e1c543f394db0085012e047895912ba19dc65387150fce010ca6d8483194e257404786770e2a1ec48f685030096256c73e8c4312cd012e33d84f31df6059c74440438efa2594021914b0106253a023c5b31259011618e94c9083e24743b48427075e140cab5895a808751e44b2404191e222ca01fc6b10c8e1f2a01ec2d30f8100de2e4820f050e0aa201ac035006e195c43a82ac806f028c00190fd013a3ffc25a910307b2217201ac02506de06bc01a857906ce06dc1498037013e028c00190fd21ea416c688876f232a04a481d40378c6600d42aa8025035e06dc004821b2b1228aa01ac02525ce16ec06781af028615c401292e723f61482012d313007e1f5c01285730ab24c4c0048037006a080201bc03d006e0094a6d890d02b64c4c5c685730c3a188c00486330546010406780d1124e17a42e9820280834c4c2b986230c3a18cc151803f0c2e189415887f529b615cc3118617147e0af201fc009004a15cc2ac931303da228ca6d82b6807b24340ad94db172a00de01285730ab2185c31286230aee0cbc989890d02b60024a6d8b230d5a0f2c49b88a3255a)) (q (ReplayFast.packedGroup 6 0xa340158899288e0af2033d0851cd900b695f872d0115007e147802d0cae007c45e404d8ca22c8c02686ad0216019a037ccf10481013633c804d0226030c00b802905ca000c046903505064c4c0f58228809b013435685ed0bbe043c061884106ed01362db82cb0d5a19e48cf80030056005c31985ed0bbe4acc1db834d1cb215c473686a303b9000e96a804d000612d443b811b022216dc01a82bd094a01bc1db81198232171c480411b8aaa193208cc91711ed044602692d5021f3c6c43b80d3107a000c4b6863b10dd028600180a30142027c465883f21f9013602692d5001200d40ec83ac809b0d0419783d7009a1ab437885f508261d32026c0670cf218cc0269589065e15cc0ff8d74809b15bc01240198cae18cc1b3804d14f21554a3b801901ce00d4411829f054203345a484730de24a6a085c7f5111d041e118837c820718b44f140ff8d5e147c29440fd9096037c90186a681f71aac07cc27f0bce17ba072cdf50d62185485a40e382d6001c98a4093a72a345c6a58d6704b635aa037d0470142432c04f906722120a4c09481010e0248d4072902500de0a845ee911680df027c83381290e0e1b1c380927124da05fc08080a32276027480180a12196030c04980292176094403783c10f5a04f41108fe10426038c0a883b1249d0396149809f20ce04a43809271014644ec04e900301ca44f207bcb23099e0f4207ac0830cbd03ce047871481e319ec90a8a968133172404c40ed89c6141ca5e402389ce201200cc019004503ae33d834a81d3063440a40e78aba24aa070c4f30a4d034e167808e817f194c3ef4091859614aa038c62d0891018621a831080b70b2c21f404d8752514a023c5c5029100f60418976801f05ac01e8b43009a2dfc003804716a6171c007817916c1003e026800f16f6219402d8b792a26014a02dc04d16fe003c0358b7a808f01345bf8007007a05ac0078b7b1686011c05582d516f201ac047836516c1013601e8b4302d6011c0078b7b0dce11f402682cb01562b5c5bc8b6d0b8a5124a0b8b60809f16cc220404d808e003c5bd82cb15ae016c0b58b5316da1e8c2e3800f16f61b9c23e803d168619cc18e9402807b05ac01e8b790b8a1544023800f16f6544c5c094db16fe18e4003897704a602043f381c306321ef43e7804d06e62d4a026c8df00d62d8201ec00f16f6011c43284c9111206dca6d8437006a0b8415e400f801e00f45bf89e10b5a013a01ec5ab13c1003e0078b7f002a003c0268b7f17022cc40b585d3007a2c72007cb31009a536c00786b10c9646c423e83a30d62011c5c0863f02d6174c77a92e1101209c41658ad70f2617bc1b195010731003ea6d86b10af22c1c4f090ff03b6247c007404d808e018444e804d0d5a0b24030404d82d62d4c03086ad008e15e443289e1009a4f0426490fb10821794426800d00e22d0c50f80791fb20ecc0f78b6c80e31ab444482e70af501360b58b5300c22de40268b61098e2db442b804680c32dfc315863b009a023c32f87e700c22d4c0b586730b8e1c52030cb7f0c76197c3f387bd0d5a011c33c80ab059645a405b8b79000a091402fc1c30c0d01361db804782d601345bd8b1d13c229cc10785c91662011c5bc93132a26070c1958b80808f29cc4f0804716fe2cc413a849d0b66013a02dd44916c1013ea6d8b42809b011c5bf86b102d629cc0268b1d041e54040b5855314e617240478b610c5e013c446853e809b05ac5bc804d1639013e0238b7f263219140b586b114e62c740ef820f13c2536c2538b43001a287c2d680791f2d013653989e105122cc2023ca73009e011c0268b7b0c7629cc0b580070aa6197c58e87e70fe2083c3e7875b0b7e17445988015254a0b34a4589e0808f29cc32c804f170201345bd8865002a020c5d7808f00a6011c5bc4053915e01ea027c5c902d5013600a8083009a2de453989e123722cc413a8b1d041605aa026d51324ba29cc32c804d112a01ea026c16b0b92097c5c0404b8b8a05aa023d1b9254501162158734803f0af41b5400d8086016c021804712be00344b2931900962574022894f12ae13ac4a985cb0c5a05ac00f86730aa212b43fb895510ce49ec18f8755076e182449e821712a1011e023804d0086544c4b089650c7601dc4ae895709d60a740b5404d81a6011e02186ad00ee540400f40438086013c070805f008e01844af4047801a25940708955003e00344b28561008e127c026404f8086259c4ab804f00c202fc029896080c301dc00f404f81c2017a021c04f12ae0384021404f80e21d646a4895512be013c030816a80e320644b2805f001a0cdc455895e80bf259403d800d12bd013e03b895f001a25942558047009b1b9c027896080870f4c021895d00ee13dc4af800d097a2592021c3d312aa259c026895f2a1601ea00fc16b00e2259c00f805f008501c60b5805b0087255c2e38042803f536c0b5895d003e257c03880e8803f05ac00f895b29b6120c4aa86b1011e2564653925d0ae225842a685d30122255c18e80e703de24f2073c5c70ce612dc4a840918cf613cc4a8882b0596130449e401f92ba536c4aa86b112b2141c5ac895700c2257c92e86610aee229c478801e80bf1924030895f12b218cc02d896701ce257440c831900be256c28381410f224544a0289610aaa4c4c9e087d10ba2) (q (ReplayFast.packedGroup 6 0x18c16885d50602084203fc03d00de019c2b0807f0116023468d84eb01261f9c4998c5a812746fc4de916b091e1cc4331408d80d601ba045c07f00de00f4033806b1ab501fe01e806f00ce15845ae944b063e0c645dd82c4807b01bc03f8015007a1f9c3f287cf22a2022c00784e3165e10b40b581c900d62cd2045c265002901fe00386390cbe1f948a887e70f9e1734338896d00de003c271806b00fe2c6c590842d036205aa03fc9290a664bfa037c0150106023c03385cd001e2ebc5b5848124e651e2033c007001e173403386630fce1fc43de86670f9e1d6c03784e1011e13ac03f806b01162c5c5ab8e9d042e46fc580800d05f648cc16692a50ba2018a045c01502d6038c40d831907d60ebc6e78af50446174438282f480ff003c2718b2f162605ac10787cd1b9d01be03385cd0e75019e03387e7001e123c0068481237e023c4998b1880cf003c247800d0ac2122c00993af237e173c23e806586ce4c34326406382d6089c0714061975e01845bb867528f211f48964061958211f439d405180ba0b2c21584ff237e01840378e7308ae05ec05b80630ca6421423d808b060a0142031c3b7085601bc22b806109fe0b2c0bd80b700ca515c02e91bf063239cc033802d05760054a378431171a510c3d2808b00a222a4618830f03e2018a037c06f00ba46fc8cc8067076e00b415d801516960bac11890e31f420e5c873406f876e00b417584550596017427f91bf2332019c1db802d0576292c2a5831321b63e841c790e680cf01bc340950080c3019c0b48117237e13fc1db805d005a0b2c215863500c20a04121866b056a1bcc5258015056a086c4f488a300fe194c18d82eb0462439a030c06702d20b2c122811d022e027c0308033048200b4752808d0d62017427f8a4b0c09023685a80eb001501f600d805480cf00b41db805d00ce13fc8df8e730596022c03e80b7113e10c499c9252811713fca83805d0596292a03ec4ff237e10ac22b8e7300ba0b2c1a78051284a227c0ce406789fe541c00a91bf057639cc21584572a5e007419a83050862062c75482f1020e152a031c4dd0bee024a02ec90700b90186962824480bb2eec19e80e5272a2efc02b805d076e019a02ec4971cf62eec5df816300c9015e01680148093211402e8896808b0adc5c688e3147601745ed402d8856011403e802d237e01245df849717760cb402b867b079e002c8c0865723f6551a02bc02d0c6a022c0248bbb0cae10ac45b4049a37e18d42158657008a022c016804900fa015c18d88f105b9015e302860e809313fc02486350cae00b421581b5011650940e84049a37e00b4045865708561874341804900ae231c0318f4908bd015e01691bf08561a0c04588f10436015c7a482a11e52117a02bc02d237e0124022808b00ae00c433d861d0cae16846dc8e732b02116a02bc42b00c2018c02b84950b21018e33d861d0cae032c773821b118e0a8415240618d06187432b842b0536117c02b8f49118d015e33d86790cae26cc350845a809319ec8df802d234a23c4416402da37e022c0228657085618d4024802d0052027436786030c5100b6024802d17760cb4215833f00ae045c03e86570c6a00cc0308f1103720af42c7821a80c301f402286572a8d015e24b92da8093241c016c0490856115c27f82cb005a0114045807d085618d40308245257e015c03186811d4e0d541a74063a02e1a4a030c2cb011618d403092bf13ce018c35b869280c700b40458057008a10ac31a86811d4e02dc1a74061885600b404586570c6a2e5c12e8bbd172e097433d8603018222a48d283ee80a31d0c22b402d8092022c0228657085618d40288611005a3bc4046855e805b0124045807d00590146024842b08ae0124045807d008a0144016c31b0059014632b863506163bc2016c2cb08561a0c16e845f00a200b2024c11d059640f432b842b0c6a01240308063037223f2031c04500923bc403e82bd17d5018602280491de20b2c32b863500c2114c34980631f822faa031c2cb00920114778855b00620212024c2cb005a02cc14d829308561a0c262866f079a11640248063017e00c417e81e102d221b41da812902021c0435d81a90356141491e85dc817f19ec340842b017e03248c6800b12361adc2f940c98cf6195c215847b082e469491f86b70c1902fe1e6821b0cf6195c1498579017e11ec8d2800b05424a5428286b7076a06a4306824b03c502fe33d861d0cae119c8c6800b054247f42d040b3859640f404580450cae10ac22a847727b60c14281841117860d3c05986790cf6143c4d98799047a099c35081950d5102ce4398ef0811b06f4460408b946213fc1658a4b00fb126432b806f0d0246c2037c2cb09fe3a22033c07d17190116146804500ce126424d849717220b2c02a80b303c2016447a40678856068a022c0450c4242d2022c6210596239c16580450dc20f5a022c689051a00ac44c8045051e189431082cb0c6a022c033816d00de03640c7818d19e20a9c05f88b080cf1a24146802b11320114165842b061e019c074816500df069451980c900dd022e344828d00562264165842b01150116147828d05961b840228032811707840b68165061e019a022c689051a00ac44c80452a0e0af2022c28d00561a24022828f0c42195c04583310fd611544ca408b8d12) (ReplayFast.packedGroup 6 0xc5a026c10d007501260248b45005f00bc00a8b4a80932d2c31580c5002a00ec953804900961c3a024cb4b007a29ac0478057169500e65018026805f019c03d4027802a00bc013804c806b165438a402f805e0b2c8d687f8805f18ac013808f007600bc3f34033946a00f42ca402fa5961c540338592804f005401d87e7004e0b94327851d00ee0b2c8d6877e804f1614315835d23ce19b441e85b70e2900962c2879b1b7a461200ed13b2286130c833400b803a002c3588025019a031c0134025805e0074038800b1426019403b8633004a13cc200819716921564024402f80e21ac4a6d800b1426019402c8add004a369433d80b91e4e1442013c5f51efe1d4a012c01d0d6201dc49c401d8016019456e86b11b4a464403888410c963a5c8d88a130946287c00e802511d218cc2aa859d015e0d7a012c63308261524150819b136601ca00ec01d23ea1e84330878080171ac401286170cd2002c15980708017009430b80090d6219a415a82cb00ee51cc0054025aa1602ac2b886b1015205843248e5911f2002423d400b801615542ab86b102c2229c9b0400b8aae13240ff803300aa15da004c4c90c66002401a8025019a036406d81950a4a4ddc0058027005e005411882b703d2000487380390aaa02a422540398f4a2e342bf90e8805f18cc039874d0aaa07aa013c6b10c924bac9068463123e025c4344025806a002403b80250aaa1f44297867b00fd009601a80090992012401385730aae00d416584c9007200541758025010a0adc5e1802e80730b2c2648027006a0024042874d244e246c2f84027806a0b2c00484c90396012401c80270056027443b80b30f661d3400a4039806a01dc00484c9009200e4031852e8073037440984110b7600e2024c6b10c9219a449b891f0562489c48d85ee806b132403b86ad011a022c026852d002a247c0f482e90dde1bc45c680490121002600486ad006a186c8a2852d0af500d600484c900ee009c0268290801301dc00480c3019a033c068852f09ea0dd2004c0351372002415b887500f5002601a89b900f612944448009020a052a01ac087057a01ec44480350012041400a82eb046201d400640878c4a02a430d86b10cd20ad41eb829f174e021a031c67b09ea044c165806281370edc02240898cea30b2043c6b101121442038c6b127c61ac415a920c80cb019c00a864f0d5a247c33480652a262e34000806f80de076c587406f802a27a2032c5490d5a544c49b40599efe17d2022c077009a0054a85887700b2011419a809a808b193c215951300de0164a858b2306da011423b84550f4d0116215952f00ee013415b801500ca193c33c842b0c66544c617806f00b22c8c880849b001a011421891b311721ae406b404581de237402240598856193c33c8633036a34ac02c81d308ad01be215864f0c662e4c02c80ac80cb2a3433c86ad17d20d0c5919121177e10846b8817707e1016602c867928b100ee03286b50106198c23e803b23ce281201dc0b7018201bc0418977017e019403b866308fa021c5bb803b2812032465e818919de1f240388c248193121467f8d4104ae217a01dc08300750306037806500ee020c3318977168a12440cf89ba816f02fc03280830cc611f40608aad0a2e54fc1b380b713ea07f403b8dbb00561dfa060c9f50fb639ca05fc06f01065572037c06500ee020c331847d01ea18ec31b85fb0bfa14742c2953902b2146450184a100261efc2d784910bf20be449d820c80cb196403280c100de019406080bf01ea18ec041866312ee032c6ad848f0191032e041866308fa01940608659003201ea064c9bd19d6249425740c1817e00b4041866308fa03d431d89770182122c064918715e600f46b240c9968a00f455e40c19ab200f457440bf8106198c23e80f50c7625dc32c8cdf078e1d3c1b3918101ce4c0c219837f253603349d4826c80cb02fc007804d0106198c23e80f50c7625dc240848b0f9201942e740bf8106198c007848f237e003205bc1e7153502ce3a381ea815f15e41ab82930dd603c44d986ed0a0a18341e6824b015e0ed40f1923f034e06b409d85dc815f064491f407f8866025a030c90b063e20d202dc05b015e2154059827100b61a5403f86ab16e229c42d285cd1d3a1f1439489df040e2c14104807900c102ce02d869500fe158405b85a5165e29c40e788550166277a05bc0af16e102ce13a907c815f1bbc3558645236219e431892790de2177c1bf909880b7240c2b08b23059646b407d88430d2a0b2c1db8b2300b6133c059405b8ac246b4355864501fa1f5402d80af0b5102ce5af80b316e20ad474a40b380fe0c8404785a50127367c0b5407f96ee01fc5a094db16e9023635680f8811713240df826904fe17ba03fc07f01162d445b7947b2a2601dc5b887a30c76001c223408b9636001c33b8b510b96158404588c50cbe25b43f382850f7a0edc03588e081172d442e587a312da544c6c9407f80fe1ab40038b6f28f6544c5b8863b275e1f9c0b585c512da13849e481f480ff14045a087fb10e22c8c9bf406f86de01ea033c0770099018e36683a680c32104006403d80de46fc03f80150106019c1e9803d00de17341108561001e003459d887910fa0b6491986630fce1fc43de87cf0eb60bec13b827300d62e3ca25831900c2138c593816b1c42)))) (q (q (ReplayFast.packedGroup 6 0xaa020c22100e20104047402589ca0092022c0450076018a022c05900ee011202cc0ab007200bc273802b002e19c402a9349004e10a403b803500c2003a02ac16b0b92171c2e28015007202ac002404180a20052018c00100f50096028802680031ab42fa800100ce01bc046805f0d5a000432891b108fa0094176808f006200bc33a95130b2605ac02c804100a901664f18a7527ca2cca020c675008210a402c85a527a101065968a6f0082277202fc05f011b000414082cb235a03da037c3b70c16017e0029513010200c4017802500d6017c271879d0b4e0022018c6ad000219445f985f51e36042a00dc031003609e445440018532544c3568001192a1ee46d44001aa26020403782b7000101662729414804b0abc03b800502b205ac00985610b0a1f8ca9c8a03005e174404085a5004a016440b8038804b1f8c2f3864f164603fc012408b8836004a044c15f005d01161658044800b00145c3406f800a01ba043c0051af9020e00280a6810300145c6406b800a46ea02fc00516fd0166002859a80a70014517403d800a52fa01dc00510ed00e60028b5a806b001459c402b800a2c92014c005161d009e0028b68804300146a1401d800a30da00bc005172900560028a7a801300144f440078b4a004a002c0050042196403d8035004e001c00482cb0156011451e4009904216dc01e8cfa800f0014010865900f600d4013800700123454029890c801300140108027006a001c32c807b0cfa005401d87e70f2600240318889005e003c240871302820c6492e93d9003d001e21e865900f619f400a803b0fce1e4c003809f0052005c01580a3019a033c25a811905de16dc389800915f251cc01780a1028e007201ac0150cb20014013802100f600d401c40458dc200f201cc03b0fce18ac9398714806b023c01e8bbf01a5009e03b8021800a00840038027163e008429e8b32804f00845c44005800a00e40074005804e0edc0228593004e016400a82e500761f9c9538651004218ac0448035005e1024216813901c2001470e80df06620f5c05888d701aa0ebc2a68a75002a00ec3f387cf00422c7c600816a80b3005401d87e7004218ac564803509d62d52022c045004d014e3fd8d2b268a214a01ec09b00a5008601e8051004100f600a808300761f9c3de805f00420b2c32c803d00e2067c15e821b0e0616c48d38244807b023c041803d00962ebc0418027058100f600a803b0fce1f3c3de8083004205ac07185c50aa202f2019c3af09ae00ba010c033007a020400a808300421f3c3de805902d6206c85983191b060ebc47589d48067022c010c015010602043de85610c56009c27f8021243641740198ac90f521c52019c09d23ce0fcc01e83191036213a010c561002a00cc040859306ba00f4013806b01061ef4043831923b203da002c4ff000a26bc010408790365142019c01500764a9c04085610c562b240198677010e219c14b802f0b0a003a043c5611592009c0358015010602043de8b57262229b418c829b007900ce00a803b254e020458b8561159218ac019829700e900ce2b0803d00662c744338a9081031f9c01d801480b30234315809100d6021c02c8a691656020459a40878c562d7453e8b8f01034ebca2592a7010d016604b808103ae31dc18c8503275a176459080591615020631c8013063e020204bcb1716ae0b4c2d189be812302340488b2b162e2d745a782d3033e00344df848901064d345804091812e18e40488b2d0646020204bcb6b064613b40038108812300540418baf09da14f458c408d8b9a022e00a808314ce29a429e8a7c810f0c6418f829700264c14017408594fa27ac5888b3b024a2e3a03fcf5909863ef203ac585005d001600286a480e700142de4071800a3cda036c00511d90196002916880b700140ba404f800a2c32026c0051049011e00286928087001431440418c5a12fa017cb2f009a011c002802f009a016c5bb8b0513be013c25993c50086004c2d980791636019453882cb1e6e010416e4065807e1c9c4b9404f93be013402d8b7702d6013c538885501322c6a027c16b13be0134a6d805100262d7c047804e805f277c026805b16ee00bc032816a805f2dc40268e950d6200ba032c5a7016901360328b7516ee009c1db809b14060132032cb75002a2c6c5ba80830a7a2cba02cc0830a79015e190801280ab536c009404d94e200f45b7404780162dba01fc1c521e500160028474805f0a4c48f4005800a1a1c29a4013805e240c0098047168e51240174013801e01640098b4d009a016402a808f007e32fc2838b4510fe00bc06286e7198e11f42e291ec807f013402c8b4500aa00fc43f808f168203140258507005e1c5402b406185a6141c33f806d0e7e03b43a5860101760b0a02bc7b1176e5414006405580aa019402689d910fe023c062805700c21d545a68b2927ca2e64547406590ae00ba030c02f018a002ca248a7f01e500fe017803f0099015e017800b05ed01365a3804780ae011c02b863f009a00bc0058249168a05ac2e2812711a10166005802e809b013402bcb4d00ab0194009404d93b200bc594800b168a049c02385a70c7e012633e8ef50ace4b8440581f30f1e161a023c5d302d500be5a58049000e00bc5a2801500761f9c3de87cf01c60b140b586391036013459f8061008e) (q (ReplayFast.packedGroup 5 0x647ae4017a23a130c82f4015812e023403f40138026025c0468fc280273f7403d9122801302742cf8013005100160018035000a00040128015002e4d2402a808f0ce21c543aa8009005500160138035003a4d240008055002e009400a802b05a6007c01c8021000a00b2004c9730011001627c8077000a05cc5cc83ef0eaa0ebc0b587cf11d500860008017005601d441c401f80ea0004012801700ee13b401085030045007601a8027000200f418c934900aa00ac00b802505a6005400e84ed22da002200ec001004a005400b802b05a64d2400e800500ee4974047801e803b00e400e83f3014a00040128015002e00ac16980092916545c925402d89ca01b4047401f82d63c14040400380a2007c0e791bf0006542c15d801f00020c4c175809b20fd00a6832913f098644e200fc01f2a1600c200fd50b0006017400080291c722f142a6801f010100a6483950b0102542c02e80050a9e0004001801f82d600a400a80170056020c01b40199faa130c7ee4003805a002c001811d000600b41a48eea800700b4018802d0856222c5c985d700061a0c03080191c762ea408a841106c201bc06682b8803310ac016888b092e00645c9833d003e3892016c4ff005a12648e7402d805a00bc5dd8319000205ac002806b0ad60264004402fa37e00bc01682bd001a01ac0e7926b013e0022017ce73001e541c0008005005e1734215845f0632547473988ad1b2200cc70e861106324e5400286570076005c01583d7006a01045cc805f0eaa010c3de854d0aca0c6c02680890e4100ce000803d000a17349ca8017007213ac04593250fb21db4281850700660f82017d507005a0052010c025002a005c276805500ea1fdc93d80770042001427d802b02d6014c3bb93f5058e0ebc017402380aa00543688601010e05aa010c0590069007602a80a700c619d427084ff26921fdc3cf80a300020074011816a803b029c27f93490146018c00e8b2d00420b4c05040a78a0200e2050c4e10da217fc05040a389f6018c00080170a0e003a050d16502d501b602f806c805f0534017409f80f23d9a04ecfe30a263d82043c0050aa217149ca86091e2e021a04dc05100d502660128015006a005c3e2875b12e600aa03ac6710cea01d400b40138712004a04bc395002501e603c8012812316cc009408d870e004a03dc38f002501ce243801280e311fc009406f897214ba033c4b9074900be26d802e80c713d4017406189e200ba02fc67b005d006e005801a808b0c54039404185a619c402a84e3008100960158025006a005c02a8671008a4e5441c404186760182012c0410cf60094017405985a6) (ReplayFast.packedGroup 4 0x2cb42b088bf00ae073c843802905c605ac04a9073041e2c4a010c001002e000c599816b13ae004c0488b2d00ae206c3e1877b004e00cc59a93b50041009e0018b2d08fa00960a0802380be00d2010c0031666275c0488b2d00ae1184014881b0f861dec3dd87510aa2190c57e802f0042008c37682cb08fa011c0a08062804300a42fa401f80524f2200ec029123e0082008c031004100160108033028e007421880052366009c2fa4009800227ac3388103011e1c543aa89d717322752002c0210066051c00e9571004e00041f180051c663ca4032400580420074019814700020f8cab88431004e00ac002805b0c4200dc2c44005804200ac0198027002e00740a384312ae20ad400083e3000a0b2ca398439003e018c00481e103ca013a004c0210066051c00e957100ce009c2fa8a330316221400880250011001616580051e5201f410f805b234100de02289b2803b0074019403580c600d200dc0692afa38cc18384ca800b006c002403595260012019c6e7000900c61598004805f192c002402b8c8e0012014c6b10009009e3328004804b05840024023a39a0012005c0050122002c5994021a5da001200fce890009007624f80048033240c002401780160012003c00713410056048856c8027536c00240098012004c00a801700f6))) (q (ReplayFast.packedGroup 3 0x2dac02b809103a900560018013000200745b58057000a002c53e8085002a004403c800c803b000c0098091000a002c00e8011001a01e4010802714de2d940149300804f0084009801d0022003403c800b00ae005453380050042002c009801d0022003403c8057002a009c53b401581220054014c725007d00860018013012200140108b65005204dc165802c8053000c0158b648043000c009800b0122008401482d3163200ae02b8092805318fc00f80210c5a012c46840278c7e007c713800a8043007c31f800b0026024401082d3009100860018b1909ca008a005c0130016005c599400b8006275c005802114d2) (q (ReplayFast.packedGroup 2 0x1c00b80051705002e00b800700022e2431f801f000e00045c4800b1c4e2c7a003c0030ac200040028013012200745b58b8f00ae153c00a80210022003403980250f2e1d9c003856916ba070c00d4025800600040128b6a8043000400e8005171e002c58880210f761cf45f28b268043000c00e80010026) (ReplayFast.packedGroup 1 0x190006001400b89e3000227042e680088003000c00289dd0026003c038808f000227ac00b89e300ae008c0cc85072382022c4ed40058016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35100 : (runProg 6 (evenMask 217) (s35100,get4 s35100 0) p35100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h75 h78 h80 h84 h90 h93 h96 h104 h107 h116 h117 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R Z7020 u116 116),(R u1 Z3 1)⟩,⟨Z983,(R (R (R Z5102 u84 84) u93 93) u96 96),Z983,Z983⟩,⟨(R u7 Z1992 7),Z5508,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z6148,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z166,(R Z4314 u93 93),(R Z7527 u28 28),Z166⟩,⟨(R u120 Z1224 120),(R Z5209 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2254,(R (R Z5613 u96 96) u117 117),Z2254,Z2254⟩,⟨(R u126 Z3195 126),Z6428,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4576 u117 117),(R (R Z7760 u28 28) u104 104),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R (R Z5316 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5725,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3424,(R Z6636 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R Z4832 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,(R (R Z5402 u26 26) u90 90),Z1827,Z1827⟩,⟨Z2623,(R Z5964 u75 75),Z2623,Z2623⟩,⟨Z3672,Z6814,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4022,(R Z7156 u116 116),(R u65 Z25 65)⟩,⟨Z1076,(R Z5127 u84 84),Z1076,Z1076⟩,⟨(R Z2054 u56 56),(R (R Z5528 u93 93) u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2960 121),(R (R Z6216 u75 75) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4374 u93 93),(R Z7591 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1372,(R Z5237 u96 96),Z1372,Z1372⟩,⟨(R u107 Z2275 107),(R Z5642 u96 96),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3246,Z6480,Z3246,Z3246⟩⟩,⟨⟨Z514,Z4702,(R Z7808 u104 104),Z514⟩,⟨Z1726,(R (R (R Z5335 u26 26) u90 90) u93 93),Z1726,Z1726⟩,⟨(R u107 Z2438 107),Z5752,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,(R Z6688 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z4861,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1859,(R Z5424 u93 93),Z1859,Z1859⟩,⟨Z2665,Z6008,Z2665,Z2665⟩,⟨Z3735,(R Z6839 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4176 u84 84) u117 117),(R (R Z7276 u75 75) u116 116),(R u1 Z41 1)⟩,⟨(R Z1126 u118 118),(R Z5152 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2147,(R (R Z5562 u93 93) u117 117),Z2147,Z2147⟩,⟨(R u57 Z3031 57),Z6272,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4432 u96 96),(R Z7643 u28 28),(R u7 Z317 7)⟩,⟨Z1464,Z5260,Z1464,Z1464⟩,⟨Z2308,Z5665,Z2308,Z2308⟩,⟨Z3322,(R Z6546 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z588,Z4772,(R (R Z7848 u104 104) u116 116),Z588⟩,⟨Z1754,(R (R Z5355 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u80 Z2484 80),(R Z5785 u117 117),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3575,(R Z6751 u75 75),Z3575,Z3575⟩⟩,⟨⟨Z859,(R (R (R Z5057 u26 26) u84 84) u90 90),Z859,Z859⟩,⟨Z1898,Z5443,Z1898,Z1898⟩,⟨Z2743,Z6052,Z2743,Z2743⟩,⟨Z3780,Z6859,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4284 u26 26) u90 90),(R Z7375 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5189 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2188,(R Z5588 u96 96),Z2188,Z2188⟩,⟨(R (R Z3094 u28 28) u64 64),Z6374,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z334,Z4492,(R (R Z7736 u28 28) u104 104),Z334⟩,⟨Z1578,Z5290,Z1578,Z1578⟩,⟨Z2348,Z5693,Z2348,Z2348⟩,⟨Z3373,Z6586,Z3373,Z3373⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4794 u26 26) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u107 Z1793 107),(R (R Z5375 u26 26) u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2560,Z5852,Z2560,Z2560⟩,⟨Z3633,(R Z6777 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z942,(R (R (R Z5081 u26 26) u84 84) u90 90),Z942,Z942⟩,⟨Z1945,Z5467,Z1945,Z1945⟩,⟨(R u120 Z2857 120),(R Z6096 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3839,(R Z6879 u116 116),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7066 u116 116),(R u1 Z7 1)⟩,⟨(R Z996 u28 28),(R (R Z5109 u84 84) u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1997 7),(R (R Z5514 u93 93) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2948 57),(R Z6172 u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z188 u84 84),Z4328,(R Z7562 u116 116),(R Z188 u84 84)⟩,⟨(R u57 Z1253 57),(R Z5218 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2258,(R Z5626 u96 96),Z2258,Z2258⟩,⟨(R u126 Z3202 126),Z6440,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4628,(R (R Z7764 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R (R Z5321 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2411,Z5731,Z2411,Z2411⟩,⟨Z3430,(R Z6648 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),Z4839,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,(R (R Z5407 u26 26) u90 90),Z1831,Z1831⟩,⟨Z2637,Z5978,Z2637,Z2637⟩,⟨Z3689,(R Z6819 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4042,(R Z7185 u75 75),(R u65 Z29 65)⟩,⟨Z1082,(R Z5132 u84 84),Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z5534 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),(R (R Z6228 u75 75) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4390 u93 93),(R (R Z7595 u28 28) u116 116),(R Z269 u14 14)⟩,⟨Z1389,(R Z5242 u96 96),Z1389,Z1389⟩,⟨Z2279,(R (R Z5648 u96 96) u117 117),Z2279,Z2279⟩,⟨Z3260,Z6500,Z3260,Z3260⟩⟩,⟨⟨(R Z519 u43 43),(R Z4720 u117 117),(R Z7821 u116 116),(R Z519 u43 43)⟩,⟨Z1738,(R (R (R Z5340 u26 26) u90 90) u96 96),Z1738,Z1738⟩,⟨Z2443,Z5766,Z2443,Z2443⟩,⟨Z3515,Z6708,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z814 1),Z4866,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u116 116),(R Z5429 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2674,Z6016,Z2674,Z2674⟩,⟨Z3753,(R Z6844 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4200 u93 93),(R (R Z7290 u75 75) u116 116),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),(R Z5171 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2162,(R Z5567 u93 93),Z2162,Z2162⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6288 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4450 u96 96),(R Z7676 u116 116),(R u71 Z321 71)⟩,⟨(R Z1472 u30 30),(R Z5264 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2318,Z5670,Z2318,Z2318⟩,⟨Z3327,(R Z6554 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z592,Z4779,Z592,Z592⟩,⟨Z1758,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1758,Z1758⟩,⟨(R u80 Z2499 80),Z5822,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3594,(R Z6757 u75 75),Z3594,Z3594⟩⟩,⟨⟨Z897,(R Z5062 u84 84),Z897,Z897⟩,⟨Z1919,Z5448,Z1919,Z1919⟩,⟨(R u62 Z2781 62),Z6068,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3787,Z6863,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4292 u26 26) u90 90),Z7490,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5195 u26 26) u90 90) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2221 107),(R Z5596 u96 96),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3119 u116 116),(R Z6382 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4506,(R Z7740 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5297,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u62 Z2360 62),Z5700,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,Z6600,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z683 78),(R Z4799 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u107 Z1805 107),(R (R Z5380 u26 26) u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2584,(R Z5859 u117 117),Z2584,Z2584⟩,⟨Z3642,Z6797,Z3642,Z3642⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,(R Z5484 u117 117),Z1968,Z1968⟩,⟨(R Z2877 u117 117),Z6106,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3860,Z6919,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R Z7128 u28 28),(R u1 Z17 1)⟩,⟨Z1044,(R (R Z5114 u84 84) u93 93),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R (R Z5519 u93 93) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),(R Z6188 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z192 u84 84),Z4352,Z7572,(R Z192 u84 84)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5224 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2262,(R Z5631 u96 96),Z2262,Z2262⟩,⟨(R u126 Z3209 126),(R Z6454 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4646,(R Z7780 u116 116),(R Z462 u14 14)⟩,⟨(R u65 Z1701 65),(R (R Z5326 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2427 u43 43),Z5736,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3445,Z6660,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),Z4844,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1835,Z1835⟩,⟨Z2657,Z5988,Z2657,Z2657⟩,⟨Z3707,Z6823,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4130 u84 84),(R (R Z7246 u75 75) u116 116),(R u65 Z33 65)⟩,⟨Z1103,(R Z5138 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R Z5540 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6244,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4404 u93 93),Z7602,(R u78 Z288 78)⟩,⟨(R Z1393 u75 75),Z5248,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2285,Z5655,Z2285,Z2285⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6520,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z555,(R (R Z4755 u84 84) u96 96),(R (R Z7825 u104 104) u116 116),Z555⟩,⟨Z1743,(R (R (R Z5345 u26 26) u90 90) u96 96),Z1743,Z1743⟩,⟨Z2454,Z5773,Z2454,Z2454⟩,⟨Z3524,Z6719,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),(R Z4885 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1874,(R Z5433 u96 96),Z1874,Z1874⟩,⟨Z2681,(R Z6024 u116 116),Z2681,Z2681⟩,⟨Z3759,Z6848,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,Z7323,(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z5177 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,(R Z5572 u93 93),Z2173,Z2173⟩,⟨(R u121 Z3057 121),Z6354,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4466 u96 96),(R (R Z7695 u28 28) u116 116),(R u71 Z326 71)⟩,⟨Z1556,Z5270,Z1556,Z1556⟩,⟨Z2334,Z5682,Z2334,Z2334⟩,⟨Z3341,(R (R Z6562 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z618,(R (R (R Z4785 u26 26) u90 90) u93 93),Z618,Z618⟩,⟨Z1762,(R (R Z5365 u26 26) u90 90),Z1762,Z1762⟩,⟨(R u57 Z2512 57),Z5837,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R (R Z6762 u75 75) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5072 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z5454,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2825,Z6078,Z2825,Z2825⟩,⟨Z3805,(R Z6867 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z155,(R (R (R Z4298 u26 26) u90 90) u117 117),Z7501,Z155⟩,⟨Z1182,(R (R Z5200 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u107 Z2236 107),(R Z5601 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6396 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4528,(R (R Z7749 u28 28) u104 104),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1604 u96 96),Z5305,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u126 Z2380 126),Z5707,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,(R Z6612 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z4816 u93 93),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1819,(R (R Z5392 u26 26) u90 90),Z1819,Z1819⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5871 u117 117),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3649,Z6806,Z3649,Z3649⟩⟩,⟨⟨Z969,(R Z5091 u84 84),Z969,Z969⟩,⟨(R Z1975 u118 118),Z5489,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6118,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,⟨Z3864,(R Z6980 u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3988 u26 26) u90 90),(R Z7136 u28 28),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),(R (R Z5121 u84 84) u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2032,(R Z5524 u93 93),Z2032,Z2032⟩,⟨(R u121 Z2956 121),(R Z6200 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4366,(R Z7586 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1359,(R (R Z5231 u93 93) u117 117),Z1359,Z1359⟩,⟨(R u107 Z2271 107),(R Z5636 u96 96),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3232 u64 64),Z6468,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z479 78),Z4676,(R Z7798 u104 104),(R u78 Z479 78)⟩,⟨Z1712,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1712,Z1712⟩,⟨(R u107 Z2433 107),(R Z5743 u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3489,(R Z6674 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4849,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1844,(R Z5419 u93 93),Z1844,Z1844⟩,⟨(R Z2661 u116 116),Z5998,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3713,(R Z6829 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4144 u84 84),(R (R Z7253 u28 28) u75 75),(R u1 Z37 1)⟩,⟨Z1114,(R Z5143 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z5550 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),(R Z6256 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z296,(R Z4420 u93 93),Z7622,Z296⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5254 u117 117),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2295,(R Z5659 u117 117),Z2295,Z2295⟩,⟨Z3318,(R Z6534 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z584 80),(R Z4762 u84 84),(R (R Z7835 u104 104) u116 116),(R u80 Z584 80)⟩,⟨Z1750,(R (R (R Z5350 u26 26) u90 90) u96 96),Z1750,Z1750⟩,⟨Z2465,Z5778,Z2465,Z2465⟩,⟨Z3545,(R Z6738 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),Z4892,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5438 u96 96),Z1893,Z1893⟩,⟨Z2735,Z6040,Z2735,Z2735⟩,⟨Z3764,Z6855,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4268 u26 26) u90 90),(R Z7353 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2183,(R Z5579 u93 93),Z2183,Z2183⟩,⟨Z3071,(R Z6364 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),Z4474,(R Z7728 u116 116),(R u71 Z330 71)⟩,⟨Z1566,Z5276,Z1566,Z1566⟩,⟨Z2344,Z5687,Z2344,Z2344⟩,⟨Z3355,Z6572,Z3355,Z3355⟩⟩,⟨⟨Z625,(R (R Z4789 u26 26) u90 90),Z625,Z625⟩,⟨(R Z1787 u43 43),(R (R (R Z5369 u26 26) u90 90) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2542 121),Z5842,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,Z6771,Z3618,Z3618⟩⟩,⟨⟨Z921,(R (R (R Z5076 u26 26) u84 84) u90 90),Z921,Z921⟩,⟨Z1928,(R Z5460 u117 117),Z1928,Z1928⟩,⟨(R Z2848 u56 56),Z6086,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3825,(R Z6872 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4309 u26 26) u90 90),Z7515,Z161⟩,⟨Z1203,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1203,Z1203⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z5607 u96 96),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4552,(R (R Z7754 u28 28) u104 104),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5312,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2388 126),Z5712,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,(R Z6622 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z696 78),(R Z4825 u93 93),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1823,(R (R Z5397 u26 26) u90 90),Z1823,Z1823⟩,⟨Z2613,Z5956,Z2613,Z2613⟩,⟨Z3665,Z6810,Z3665,Z3665⟩⟩,⟨⟨Z976,(R Z5097 u84 84),Z976,Z976⟩,⟨(R u7 Z1984 7),(R Z5495 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2936 57),Z6134,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3874,(R Z6995 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R Z7032 u116 116),(R u1 Z4 1)⟩,⟨Z986,(R (R Z5103 u84 84) u93 93),Z986,Z986⟩,⟨(R u7 Z1993 7),(R (R Z5509 u93 93) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),(R Z6152 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z180,(R Z4316 u93 93),(R (R Z7529 u28 28) u116 116),Z180⟩,⟨(R (R Z1229 u84 84) u96 96),Z5211,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2255,(R Z5615 u96 96),Z2255,Z2255⟩,⟨(R u126 Z3198 126),(R Z6432 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4582,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z418 65)⟩,⟨(R u1 Z1672 1),(R (R Z5317 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z5727,Z2401,Z2401⟩,⟨Z3425,Z6638,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4834 u96 96) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,(R (R Z5403 u26 26) u90 90),Z1828,Z1828⟩,⟨Z2632,Z5968,Z2632,Z2632⟩,⟨Z3674,Z6815,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4026,(R (R Z7165 u104 104) u116 116),(R u65 Z26 65)⟩,⟨Z1077,(R Z5128 u84 84),Z1077,Z1077⟩,⟨(R Z2055 u56 56),(R Z5530 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),(R Z6218 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4376 u93 93),(R (R Z7592 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1376,(R Z5239 u96 96),Z1376,Z1376⟩,⟨(R u107 Z2276 107),(R (R Z5643 u96 96) u117 117),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3257,Z6484,Z3257,Z3257⟩⟩,⟨⟨(R Z515 u43 43),Z4704,(R Z7809 u104 104),(R Z515 u43 43)⟩,⟨Z1729,(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),Z1729,Z1729⟩,⟨(R u107 Z2439 107),Z5761,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3505,(R Z6694 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z802 80),Z4862,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5425 u93 93),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2668,(R Z6010 u104 104),Z2668,Z2668⟩,⟨Z3737,(R Z6841 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4182 u84 84),(R (R Z7281 u75 75) u116 116),(R u1 Z42 1)⟩,⟨(R Z1127 u118 118),(R Z5155 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2151,(R Z5564 u93 93),Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R Z6276 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4440 u96 96),(R Z7648 u28 28),(R u71 Z318 71)⟩,⟨(R Z1469 u30 30),Z5261,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,Z5666,Z2310,Z2310⟩,⟨Z3323,(R Z6548 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z589 80),Z4774,(R Z7849 u116 116),(R u80 Z589 80)⟩,⟨Z1755,(R (R Z5356 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u80 Z2487 80),Z5788,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3589,(R Z6752 u75 75),Z3589,Z3589⟩⟩,⟨⟨Z864,(R Z5058 u84 84),Z864,Z864⟩,⟨Z1899,Z5444,Z1899,Z1899⟩,⟨Z2744,Z6056,Z2744,Z2744⟩,⟨Z3782,Z6860,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4286 u26 26) u90 90),(R Z7381 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5192 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2216 107),(R Z5590 u96 96),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6376,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4494,(R Z7737 u28 28),(R u7 Z335 7)⟩,⟨Z1579,Z5292,Z1579,Z1579⟩,⟨(R u62 Z2351 62),(R Z5694 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z6588,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u107 Z1796 107),(R (R Z5376 u26 26) u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2576,Z5855,Z2576,Z2576⟩,⟨Z3635,Z6793,Z3635,Z3635⟩⟩,⟨⟨Z943,(R (R (R Z5082 u26 26) u84 84) u90 90),Z943,Z943⟩,⟨Z1949,Z5468,Z1949,Z1949⟩,⟨(R u120 Z2858 120),Z6098,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3854,(R Z6881 u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R Z7097 u28 28),(R u1 Z11 1)⟩,⟨Z1023,(R (R Z5110 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R (R Z5515 u93 93) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),(R Z6178 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z189,Z4330,(R Z7566 u116 116),Z189⟩,⟨(R u57 Z1254 57),Z5221,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2259,(R Z5627 u96 96),Z2259,Z2259⟩,⟨(R u126 Z3203 126),(R Z6444 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z436 u75 75),Z4630,(R Z7765 u28 28),(R Z436 u75 75)⟩,⟨(R u65 Z1695 65),(R (R Z5322 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2415,Z5732,Z2415,Z2415⟩,⟨Z3437,Z6652,Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4841,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1832,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1832,Z1832⟩,⟨Z2651,Z5980,Z2651,Z2651⟩,⟨Z3690,Z6820,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4046,(R Z7204 u75 75),(R u65 Z30 65)⟩,⟨Z1088,(R Z5133 u84 84),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5535 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6232 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z270,(R Z4392 u93 93),(R Z7596 u28 28),Z270⟩,⟨(R Z1390 u75 75),(R (R Z5243 u96 96) u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2280,(R (R Z5649 u96 96) u117 117),Z2280,Z2280⟩,⟨(R u126 Z3291 126),Z6508,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z546,Z4732,Z7822,Z546⟩,⟨Z1739,(R (R (R Z5341 u26 26) u90 90) u96 96),Z1739,Z1739⟩,⟨(R u107 Z2444 107),Z5767,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3519,(R Z6714 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),Z4867,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5430 u93 93),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2675,Z6018,Z2675,Z2675⟩,⟨Z3754,(R Z6845 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4206,Z7309,(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R Z5172 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R (R Z5568 u93 93) u117 117),Z2164,Z2164⟩,⟨(R u121 Z3048 121),Z6292,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4452 u96 96),(R Z7683 u116 116),(R u71 Z322 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5266,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2320,Z5671,Z2320,Z2320⟩,⟨Z3328,(R Z6556 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z596 u75 75),Z4782,(R Z596 u75 75),(R Z596 u75 75)⟩,⟨Z1759,(R (R Z5361 u26 26) u90 90),Z1759,Z1759⟩,⟨(R Z2501 u104 104),Z5826,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3596,(R Z6758 u75 75),Z3596,Z3596⟩⟩,⟨⟨Z909,(R Z5066 u84 84),Z909,Z909⟩,⟨(R Z1920 u117 117),Z5449,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2789 62),Z6070,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3789,(R Z6864 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4294 u26 26) u90 90),(R Z7491 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5196 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2223 107),(R Z5597 u96 96),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3120,Z6390,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z341 7),Z4510,(R Z7741 u28 28),(R u7 Z341 7)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5299 u117 117),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u62 Z2362 62),Z5701,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,Z6602,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z686 78),(R Z4800 u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u107 Z1808 107),(R (R Z5381 u26 26) u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2585,Z5862,Z2585,Z2585⟩,⟨Z3644,Z6799,Z3644,Z3644⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5486,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u120 Z2913 120),Z6108,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3861,Z6948,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3895,(R (R Z7132 u28 28) u104 104),(R u1 Z18 1)⟩,⟨Z1046,(R (R Z5115 u84 84) u96 96),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R (R Z5520 u93 93) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),(R Z6192 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z194,(R Z4356 u117 117),Z7575,Z194⟩,⟨Z1341,(R Z5227 u93 93),Z1341,Z1341⟩,⟨(R Z2266 u43 43),(R Z5632 u96 96),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6456 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4648,(R Z7785 u116 116),(R u78 Z467 78)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5327 u26 26) u90 90) u93 93) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2428 107),Z5737,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,Z6664,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R Z4845 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1836,Z1836⟩,⟨Z2658,(R Z5990 u28 28),Z2658,Z2658⟩,⟨Z3708,(R Z6824 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4136 u84 84) u93 93),(R (R Z7248 u28 28) u75 75),(R u65 Z34 65)⟩,⟨Z1105,(R Z5140 u84 84),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5543 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6248,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4408 u93 93) u117 117),Z7612,(R u78 Z290 78)⟩,⟨Z1430,Z5251,Z1430,Z1430⟩,⟨Z2287,Z5656,Z2287,Z2287⟩,⟨(R u126 Z3302 126),Z6524,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z561,(R Z4756 u84 84),(R Z7828 u116 116),Z561⟩,⟨Z1744,(R (R (R Z5346 u26 26) u90 90) u96 96),Z1744,Z1744⟩,⟨Z2455,Z5774,Z2455,Z2455⟩,⟨Z3525,Z6722,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z845 65),Z4887,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5435 u96 96),Z1879,Z1879⟩,⟨Z2682,Z6030,Z2682,Z2682⟩,⟨Z3760,Z6850,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4254 u26 26) u90 90),Z7325,(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5178 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,(R (R Z5573 u93 93) u117 117),Z2175,Z2175⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6356,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4469,(R Z7713 u104 104),(R u71 Z327 71)⟩,⟨Z1557,Z5271,Z1557,Z1557⟩,⟨Z2336,(R Z5683 u117 117),Z2336,Z2336⟩,⟨Z3351,(R (R Z6564 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4786 u26 26) u90 90) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1763,(R (R Z5366 u26 26) u90 90),Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z5838,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z6766,Z3614,Z3614⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,Z5456,Z1924,Z1924⟩,⟨Z2836,Z6080,Z2836,Z2836⟩,⟨Z3806,Z6868,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7510 u116 116),Z158⟩,⟨Z1184,(R (R Z5201 u26 26) u90 90),Z1184,Z1184⟩,⟨(R u107 (R Z2237 u75 75) 107),(R Z5602 u96 96),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6400,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4540 u117 117),(R Z7750 u28 28),(R u71 Z363 71)⟩,⟨(R Z1605 u93 93),Z5306,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 Z2382 126),Z5709,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,Z6614,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4819 u93 93),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1820,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1820,Z1820⟩,⟨(R (R Z2608 u116 116) u118 118),Z5930,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3651,Z6807,Z3651,Z3651⟩⟩,⟨⟨Z971,(R Z5092 u84 84),Z971,Z971⟩,⟨(R (R Z1976 u104 104) u118 118),Z5492,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6122,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,⟨Z3866,(R Z6990 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R Z7143 u116 116),(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5122 u84 84) u96 96),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2041,(R Z5525 u93 93),Z2041,Z2041⟩,⟨(R u121 Z2957 121),(R Z6204 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4367,(R Z7588 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),(R Z5234 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2272 107),(R Z5637 u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3233 u64 64),Z6472,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z481,Z4688,(R Z7801 u116 116),Z481⟩,⟨Z1720,(R (R (R Z5332 u26 26) u90 90) u93 93),Z1720,Z1720⟩,⟨(R u107 Z2434 107),Z5746,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3495,(R Z6680 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z791 80),Z4853,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1846,(R Z5420 u93 93),Z1846,Z1846⟩,⟨(R Z2662 u116 116),Z6000,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3715,Z6832,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4148 u84 84),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u1 Z38 1)⟩,⟨Z1116,(R Z5146 u84 84),Z1116,Z1116⟩,⟨(R u121 Z2128 121),(R Z5559 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z6260,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4422 u96 96),(R Z7628 u116 116),(R u7 Z304 7)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5256,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2297,Z5661,Z2297,Z2297⟩,⟨Z3319,(R Z6536 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z585 80),(R Z4763 u84 84),(R Z7838 u116 116),(R u80 Z585 80)⟩,⟨Z1751,(R (R (R Z5351 u26 26) u90 90) u96 96),Z1751,Z1751⟩,⟨(R Z2475 u64 64),Z5781,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3547,Z6741,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),Z4893,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R (R Z5439 u96 96) u117 117),Z1894,Z1894⟩,⟨Z2738,Z6046,Z2738,Z2738⟩,⟨Z3775,Z6856,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4270 u26 26) u90 90),(R (R Z7360 u28 28) u116 116),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z5185 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2185,(R Z5580 u93 93),Z2185,Z2185⟩,⟨Z3079,Z6366,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z331 71),Z4484,(R Z7733 u28 28),(R u71 Z331 71)⟩,⟨Z1568,Z5285,Z1568,Z1568⟩,⟨Z2345,Z5688,Z2345,Z2345⟩,⟨Z3357,Z6576,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4791 u26 26) u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1788,(R (R Z5371 u26 26) u90 90),Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z5846,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,Z6773,Z3619,Z3619⟩⟩,⟨⟨Z926,(R (R (R Z5077 u26 26) u84 84) u90 90),Z926,Z926⟩,⟨Z1929,Z5462,Z1929,Z1929⟩,⟨(R Z2849 u56 56),Z6090,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3830,(R Z6874 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4310 u26 26) u90 90),Z7516,Z162⟩,⟨(R Z1205 u56 56),(R (R Z5206 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z5609 u96 96),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6416,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,Z4560,(R Z7755 u28 28),Z387⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5313 u26 26) u90 90) u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5713 u117 117),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3415,Z6628,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z703 78),(R Z4826 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1824,(R (R Z5398 u26 26) u90 90),Z1824,Z1824⟩,⟨Z2618,Z5958,Z2618,Z2618⟩,⟨Z3666,Z6811,Z3666,Z3666⟩⟩,⟨⟨Z977,(R (R Z5098 u84 84) u117 117),Z977,Z977⟩,⟨(R u7 Z1986 7),Z5498,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),Z6136,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3875,(R (R Z6996 u28 28) u104 104),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R (R Z7043 u28 28) u75 75),(R u1 Z5 1)⟩,⟨Z989,(R (R Z5107 u84 84) u93 93),Z989,Z989⟩,⟨(R u7 Z1995 7),(R (R Z5511 u93 93) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),(R Z6162 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z182,(R Z4318 u96 96),(R Z7530 u28 28),Z182⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨Z2256,(R Z5616 u96 96),Z2256,Z2256⟩,⟨(R u126 Z3199 126),Z6434,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4586,(R (R Z7762 u28 28) u104 104),(R u65 Z421 65)⟩,⟨(R u65 Z1689 65),(R (R Z5319 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2403,(R Z5728 u117 117),Z2403,Z2403⟩,⟨Z3427,Z6644,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R Z4837 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1829,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1829,Z1829⟩,⟨Z2634,Z5974,Z2634,Z2634⟩,⟨Z3675,(R Z6816 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4030,(R Z7168 u116 116),(R u65 Z27 65)⟩,⟨Z1079,(R Z5130 u84 84),Z1079,Z1079⟩,⟨(R Z2056 u56 56),(R Z5531 u93 93),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2962 121),(R Z6224 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,(R Z4380 u93 93),(R Z7593 u28 28),Z247⟩,⟨Z1378,(R Z5240 u96 96),Z1378,Z1378⟩,⟨(R u107 Z2277 107),(R Z5645 u96 96),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3258,(R Z6488 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R Z517 u43 43),Z4708,(R (R Z7810 u104 104) u116 116),(R Z517 u43 43)⟩,⟨Z1734,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1734,Z1734⟩,⟨(R u107 Z2440 107),Z5762,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3509,Z6700,Z3509,Z3509⟩⟩,⟨⟨(R (R u80 Z809 80) u96 96),Z4863,(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨(R Z1866 u104 104),(R Z5426 u93 93),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2669,(R Z6012 u104 104),Z2669,Z2669⟩,⟨Z3739,(R Z6842 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4184 u84 84),(R (R (R Z7285 u75 75) u104 104) u116 116),(R u1 Z43 1)⟩,⟨(R Z1128 u118 118),(R Z5156 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2157,(R Z5565 u93 93),Z2157,Z2157⟩,⟨(R u121 Z3045 121),Z6280,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4444 u96 96),(R (R Z7650 u28 28) u116 116),(R u71 Z319 71)⟩,⟨(R Z1470 u30 30),Z5262,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2313,Z5667,Z2313,Z2313⟩,⟨Z3324,(R (R Z6550 u28 28) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u80 Z590 80),Z4777,(R Z7851 u116 116),(R u80 Z590 80)⟩,⟨Z1756,(R (R Z5357 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u80 Z2490 80),Z5818,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3591,(R (R Z6754 u28 28) u75 75),Z3591,Z3591⟩⟩,⟨⟨Z877,(R (R Z5060 u84 84) u96 96),Z877,Z877⟩,⟨Z1902,Z5446,Z1902,Z1902⟩,⟨(R u62 Z2777 62),(R Z6062 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3783,(R Z6861 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4288 u26 26) u90 90),(R (R Z7390 u104 104) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5193 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2217 107),(R Z5591 u96 96),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3116,Z6378,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z337 7),Z4496,(R Z7738 u28 28),(R u7 Z337 7)⟩,⟨Z1597,(R Z5294 u117 117),Z1597,Z1597⟩,⟨(R u62 Z2354 62),Z5696,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,Z6592,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z4797 u26 26) u90 90),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1797,(R (R Z5377 u26 26) u90 90),Z1797,Z1797⟩,⟨Z2581,Z5856,Z2581,Z2581⟩,⟨Z3637,Z6795,Z3637,Z3637⟩⟩,⟨⟨Z958,(R (R (R Z5083 u26 26) u84 84) u90 90),Z958,Z958⟩,⟨Z1950,Z5471,Z1950,Z1950⟩,⟨(R u120 Z2859 120),(R Z6102 u75 75),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3858,(R Z6883 u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R Z7116 u116 116),(R u1 Z15 1)⟩,⟨Z1030,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1030,Z1030⟩,⟨(R u71 Z2018 71),(R (R Z5516 u93 93) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2950 121),(R Z6180 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4340,(R Z7568 u28 28),(R Z190 u84 84)⟩,⟨(R u121 Z1276 121),(R (R Z5222 u93 93) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,(R (R Z5628 u96 96) u117 117),Z2260,Z2260⟩,⟨(R u126 Z3205 126),Z6448,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,Z4632,(R (R Z7766 u28 28) u116 116),Z440⟩,⟨(R u65 Z1698 65),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2423 u43 43),Z5733,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,(R Z6656 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4842,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1833,(R (R Z5410 u26 26) u90 90),Z1833,Z1833⟩,⟨Z2652,Z5982,Z2652,Z2652⟩,⟨Z3691,Z6821,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u84 84),(R (R Z7217 u28 28) u75 75),(R u65 Z31 65)⟩,⟨(R Z1098 u30 30),(R Z5136 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2115 121),(R Z5537 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6238,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4396 u93 93),Z7598,(R Z271 u14 14)⟩,⟨(R Z1391 u75 75),(R Z5246 u96 96),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2282,(R Z5652 u96 96),Z2282,Z2282⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6512,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z548,(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z7823 u104 104),Z548⟩,⟨Z1740,(R (R (R Z5342 u26 26) u90 90) u96 96),Z1740,Z1740⟩,⟨(R u107 Z2446 107),Z5769,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3521,Z6715,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R Z4879 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5431 u96 96),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2676,Z6020,Z2676,Z2676⟩,⟨Z3756,(R (R Z6846 u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4212,Z7320,(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R Z5173 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,(R Z5570 u93 93),Z2166,Z2166⟩,⟨(R u121 Z3055 121),Z6350,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4462 u96 96),(R Z7688 u28 28),(R u71 Z324 71)⟩,⟨Z1553,Z5267,Z1553,Z1553⟩,⟨Z2323,Z5680,Z2323,Z2323⟩,⟨Z3333,(R Z6558 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z599,Z4783,Z599,Z599⟩,⟨Z1760,(R (R Z5362 u26 26) u90 90),Z1760,Z1760⟩,⟨Z2507,Z5831,Z2507,Z2507⟩,⟨Z3608,(R (R Z6759 u75 75) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5068 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z5452,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2790 62),Z6074,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,Z6865,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4295 u26 26) u90 90),(R Z7499 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5197 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2226 107),(R Z5598 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3121 u116 116),Z6392,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4516,(R Z7742 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1602 u93 93) u96 96),Z5302,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u62 Z2365 62),(R Z5703 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,Z6604,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4812,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1814,(R (R Z5390 u26 26) u90 90),Z1814,Z1814⟩,⟨Z2586,(R Z5864 u117 117),Z2586,Z2586⟩,⟨Z3645,(R Z6804 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5088 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5487,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6114,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,⟨Z3862,(R Z6957 u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3978 u84 84),(R Z7133 u28 28),(R u65 Z19 65)⟩,⟨Z1047,(R (R Z5119 u84 84) u96 96),Z1047,Z1047⟩,⟨(R u71 Z2023 71),(R Z5521 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),(R (R Z6194 u28 28) u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R Z7578 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1352,(R Z5228 u93 93),Z1352,Z1352⟩,⟨(R u107 Z2269 107),(R Z5633 u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3211,Z6460,Z3211,Z3211⟩⟩,⟨⟨Z470,Z4652,(R (R Z7789 u104 104) u116 116),Z470⟩,⟨(R u65 Z1704 65),(R (R (R Z5328 u26 26) u90 90) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2430,(R Z5739 u117 117),Z2430,Z2430⟩,⟨Z3447,(R Z6668 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z751 71),Z4847,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1837,(R (R Z5417 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2659,(R Z5992 u28 28),Z2659,Z2659⟩,⟨Z3710,Z6826,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4138 u84 84) u96 96),(R (R Z7251 u28 28) u75 75),Z35⟩,⟨Z1108,(R Z5141 u84 84),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5544 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6252,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4416 u93 93),(R Z7613 u104 104),(R u78 Z291 78)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5252,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2288,Z5657,Z2288,Z2288⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6526 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4758 u84 84),(R Z7830 u116 116),(R (R Z572 u16 16) u28 28)⟩,⟨Z1746,(R (R (R Z5347 u26 26) u90 90) u96 96),Z1746,Z1746⟩,⟨Z2456,(R Z5775 u117 117),Z2456,Z2456⟩,⟨Z3528,Z6724,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),Z4888,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5436 u96 96),Z1885,Z1885⟩,⟨Z2686,(R Z6034 u75 75),Z2686,Z2686⟩,⟨Z3762,(R Z6851 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4264 u26 26) u90 90) u96 96),Z7326,(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R Z5181 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z5576 u93 93),Z2177,Z2177⟩,⟨(R u121 Z3059 121),Z6360,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4471,(R Z7716 u116 116),(R u71 Z328 71)⟩,⟨Z1560,(R Z5273 u117 117),Z1560,Z1560⟩,⟨Z2339,Z5685,Z2339,Z2339⟩,⟨Z3352,(R Z6566 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4787 u26 26) u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1764,(R (R Z5367 u26 26) u90 90),Z1764,Z1764⟩,⟨(R u121 Z2535 121),(R Z5839 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z6767,Z3615,Z3615⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,Z5457,Z1925,Z1925⟩,⟨Z2837,(R Z6082 u104 104),Z2837,Z2837⟩,⟨Z3823,(R Z6869 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4306 u26 26) u90 90),(R Z7512 u28 28),Z159⟩,⟨Z1193,(R (R Z5202 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u107 (R Z2238 u75 75) 107),(R (R Z5604 u96 96) u117 117),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6404,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4546,(R (R Z7752 u28 28) u116 116),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5308 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5710,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3390,Z6616,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4820 u93 93),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1821,(R (R Z5395 u26 26) u90 90),Z1821,Z1821⟩,⟨(R Z2611 u118 118),Z5942,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3656,(R Z6808 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z973,(R Z5094 u84 84),Z973,Z973⟩,⟨Z1977,Z5493,Z1977,Z1977⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6124,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,⟨Z3868,(R Z6992 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,Z7145,(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5123 u84 84) u96 96) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2052,(R Z5526 u93 93),Z2052,Z2052⟩,⟨(R u121 Z2958 121),(R Z6208 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4370 u93 93) u96 96),(R Z7589 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5235 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2273 107),(R Z5638 u96 96),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3234 u64 64),(R Z6476 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z484 78),Z4692,(R Z7803 u104 104),(R u78 Z484 78)⟩,⟨Z1723,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1723,Z1723⟩,⟨Z2435,(R Z5748 u117 117),Z2435,Z2435⟩,⟨Z3498,(R (R Z6682 u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4854,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1848,(R Z5421 u93 93),Z1848,Z1848⟩,⟨(R Z2663 u116 116),Z6002,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3729,Z6836,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4168 u84 84),(R Z7262 u75 75),(R u1 Z39 1)⟩,⟨(R Z1124 u118 118),(R Z5150 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2136,(R Z5560 u93 93),Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z6264,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4424 u96 96),(R Z7632 u116 116),(R u7 Z306 7)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5257,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2299,Z5662,Z2299,Z2299⟩,⟨Z3320,(R Z6538 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z586,(R (R Z4768 u26 26) u90 90),(R (R Z7844 u104 104) u116 116),Z586⟩,⟨Z1752,(R (R Z5352 u26 26) u90 90),Z1752,Z1752⟩,⟨(R (R Z2477 u16 16) u64 64),Z5782,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3572,(R Z6743 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),Z4897,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z5441 u96 96),Z1895,Z1895⟩,⟨Z2740,Z6048,Z2740,Z2740⟩,⟨Z3776,Z6857,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4272 u26 26) u90 90),Z7367,(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R Z5186 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2186,(R (R Z5583 u93 93) u117 117),Z2186,Z2186⟩,⟨(R Z3092 u64 64),Z6368,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4486,(R Z7734 u28 28),(R u71 Z332 71)⟩,⟨Z1569,Z5287,Z1569,Z1569⟩,⟨Z2346,Z5691,Z2346,Z2346⟩,⟨Z3359,Z6580,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4792 u26 26) u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1790 u43 43),(R (R Z5372 u26 26) u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2548 121),(R Z5848 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z6774 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z938,(R (R (R Z5078 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨Z1931,Z5463,Z1931,Z1931⟩,⟨(R Z2850 u56 56),Z6092,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3833,(R Z6875 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4311 u26 26) u90 90),(R Z7520 u116 116),Z163⟩,⟨(R Z1207 u56 56),(R (R Z5207 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2242,(R Z5610 u96 96),Z2242,Z2242⟩,⟨(R u62 Z3191 62),Z6420,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4562,(R (R Z7757 u28 28) u116 116),(R u1 Z389 1)⟩,⟨Z1659,(R (R (R Z5314 u26 26) u90 90) u96 96),Z1659,Z1659⟩,⟨(R u126 Z2391 126),Z5715,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3420,Z6632,Z3420,Z3420⟩⟩,⟨⟨Z705,(R Z4828 u96 96),Z705,Z705⟩,⟨Z1825,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1825,Z1825⟩,⟨Z2619,Z5960,Z2619,Z2619⟩,⟨Z3668,Z6812,Z3668,Z3668⟩⟩,⟨⟨Z980,(R Z5100 u84 84),Z980,Z980⟩,⟨(R u7 Z1987 7),Z5502,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z6142,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3876,(R Z6997 u28 28),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R (R Z7051 u75 75) u116 116),(R u1 Z6 1)⟩,⟨(R Z992 u28 28),(R (R Z5108 u84 84) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1996 7),(R (R Z5513 u93 93) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z6164 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z185,Z4322,(R Z7544 u116 116),Z185⟩,⟨(R u57 Z1248 57),Z5216,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2257,(R Z5625 u96 96),Z2257,Z2257⟩,⟨(R u126 Z3200 126),Z6436,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4624,(R Z7763 u28 28),(R u65 Z422 65)⟩,⟨(R u65 Z1692 65),(R (R Z5320 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2404,Z5730,Z2404,Z2404⟩,⟨Z3428,(R Z6646 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),Z4838,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1830,(R (R Z5406 u26 26) u90 90),Z1830,Z1830⟩,⟨Z2635,Z5976,Z2635,Z2635⟩,⟨Z3677,Z6817,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4034 u117 117),(R Z7179 u75 75),(R u65 Z28 65)⟩,⟨Z1080,(R Z5131 u84 84),Z1080,Z1080⟩,⟨Z2083,(R Z5532 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R (R Z6226 u75 75) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4384 u93 93),(R Z7594 u28 28),(R Z268 u14 14)⟩,⟨(R Z1388 u75 75),(R Z5241 u96 96),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2278 107),(R Z5646 u96 96),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3259,Z6492,Z3259,Z3259⟩⟩,⟨⟨(R Z518 u43 43),(R Z4716 u117 117),(R Z7815 u116 116),(R Z518 u43 43)⟩,⟨Z1735,(R (R (R Z5339 u26 26) u90 90) u93 93),Z1735,Z1735⟩,⟨Z2441,Z5763,Z2441,Z2441⟩,⟨Z3510,(R Z6704 u116 116),Z3510,Z3510⟩⟩,⟨⟨Z811,(R Z4864 u117 117),Z811,Z811⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5427 u93 93) u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2670,Z6014,Z2670,Z2670⟩,⟨Z3752,(R (R Z6843 u28 28) u104 104),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4188 u84 84),(R (R Z7288 u75 75) u116 116),(R u1 Z44 1)⟩,⟨Z1129,(R Z5167 u84 84),Z1129,Z1129⟩,⟨Z2159,(R Z5566 u93 93),Z2159,Z2159⟩,⟨(R u121 Z3046 121),Z6284,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4448 u96 96),(R Z7671 u116 116),(R u71 Z320 71)⟩,⟨(R Z1471 u30 30),Z5263,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2316,(R Z5668 u117 117),Z2316,Z2316⟩,⟨Z3326,(R (R Z6552 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z591 80),Z4778,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1757,(R (R Z5358 u26 26) u90 90),Z1757,Z1757⟩,⟨(R u80 Z2493 80),Z5821,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3593,(R Z6755 u75 75),Z3593,Z3593⟩⟩,⟨⟨Z887,(R Z5061 u84 84),Z887,Z887⟩,⟨Z1908,Z5447,Z1908,Z1908⟩,⟨(R u62 Z2780 62),Z6066,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3784,Z6862,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4290 u26 26) u90 90),(R Z7393 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2220 107),(R Z5592 u96 96),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3118 u116 116),Z6380,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4498 u117 117),(R (R Z7739 u28 28) u116 116),(R u7 Z338 7)⟩,⟨Z1598,Z5296,Z1598,Z1598⟩,⟨(R u62 Z2356 62),(R Z5698 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3378,(R Z6596 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R (R Z4798 u26 26) u90 90),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u107 Z1799 107),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2582,(R Z5858 u117 117),Z2582,Z2582⟩,⟨Z3641,(R Z6796 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z961,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z961,Z961⟩,⟨Z1957,Z5472,Z1957,Z1957⟩,⟨(R u120 Z2860 120),(R Z6104 u75 75),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3859,(R (R Z6915 u75 75) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R Z7126 u116 116),(R u1 Z16 1)⟩,⟨Z1032,(R (R Z5113 u84 84) u93 93),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),(R Z6184 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z191 u84 84),Z4350,Z7569,(R Z191 u84 84)⟩,⟨(R u121 Z1277 121),(R Z5223 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,(R Z5630 u96 96),Z2261,Z2261⟩,⟨(R u126 Z3206 126),Z6452,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4644,(R (R Z7768 u28 28) u116 116),(R (R Z461 u14 14) u26 26)⟩,⟨(R u65 Z1700 65),(R (R Z5325 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2425,(R Z5734 u117 117),Z2425,Z2425⟩,⟨Z3443,Z6658,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4843,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1834,(R (R Z5411 u26 26) u90 90),Z1834,Z1834⟩,⟨Z2655,Z5984,Z2655,Z2655⟩,⟨Z3696,Z6822,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z7236 u75 75) u116 116),(R u65 Z32 65)⟩,⟨(R Z1102 u30 30),(R Z5137 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),(R (R Z5538 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6240,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4400 u93 93),Z7599,(R u78 Z287 78)⟩,⟨(R Z1392 u75 75),Z5247,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2283,Z5653,Z2283,Z2283⟩,⟨(R u126 Z3293 126),(R Z6516 u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z550,(R (R Z4754 u84 84) u93 93),(R Z7824 u104 104),Z550⟩,⟨Z1741,(R (R (R Z5344 u26 26) u90 90) u96 96),Z1741,Z1741⟩,⟨Z2451,Z5772,Z2451,Z2451⟩,⟨Z3522,Z6718,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z840 65),Z4884,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5432 u96 96),Z1871,Z1871⟩,⟨Z2680,(R Z6022 u116 116),Z2680,Z2680⟩,⟨Z3757,(R Z6847 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4240 u117 117),(R Z7322 u28 28),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),(R Z5176 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z5571 u93 93),Z2171,Z2171⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6352,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4464 u96 96),(R Z7693 u28 28),(R u71 Z325 71)⟩,⟨Z1554,Z5269,Z1554,Z1554⟩,⟨Z2332,Z5681,Z2332,Z2332⟩,⟨Z3337,(R Z6560 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z615,(R (R Z4784 u26 26) u90 90),Z615,Z615⟩,⟨Z1761,(R (R Z5363 u26 26) u90 90),Z1761,Z1761⟩,⟨(R u57 Z2509 57),(R Z5834 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z6761 u75 75),Z3610,Z3610⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5071 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z5453,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2792 62),Z6076,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3803,Z6866,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4296 u26 26) u90 90),Z7500,Z141⟩,⟨(R u71 Z1175 71),(R (R Z5198 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2232 107),(R Z5600 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3124,(R Z6394 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z361 71),Z4524,(R (R Z7743 u28 28) u104 104),(R u71 Z361 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5303 u117 117),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u126 Z2377 126),(R Z5704 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z6610 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z4813 u93 93) u96 96),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1818,(R (R Z5391 u26 26) u90 90),Z1818,Z1818⟩,⟨Z2596,Z5868,Z2596,Z2596⟩,⟨Z3647,Z6805,Z3647,Z3647⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5089 u84 84) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5488,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6116,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3863,(R Z6961 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3986 u26 26) u90 90),(R (R Z7135 u28 28) u116 116),(R u65 Z20 65)⟩,⟨Z1049,(R (R Z5120 u84 84) u96 96),Z1049,Z1049⟩,⟨(R Z2024 u104 104),(R Z5522 u93 93),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2955 121),(R (R Z6196 u28 28) u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,Z7585,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,(R Z5230 u93 93),Z1358,Z1358⟩,⟨(R u107 Z2270 107),(R (R Z5634 u96 96) u117 117),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3231,Z6464,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z473 78),(R Z4660 u117 117),(R Z7792 u116 116),(R u78 Z473 78)⟩,⟨Z1706,(R (R (R Z5329 u26 26) u90 90) u93 93),Z1706,Z1706⟩,⟨(R u107 Z2432 107),Z5741,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3449,Z6672,Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4848,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1838,(R (R Z5418 u93 93) u96 96),Z1838,Z1838⟩,⟨(R Z2660 u116 116),Z5996,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3712,(R Z6827 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4142 u84 84),(R (R (R Z7252 u28 28) u75 75) u104 104),(R u1 Z36 1)⟩,⟨Z1113,(R Z5142 u84 84),Z1113,Z1113⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5549 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3018,(R Z6254 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z293 78),(R Z4418 u93 93),(R Z7616 u116 116),(R u78 Z293 78)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5253,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2294,Z5658,Z2294,Z2294⟩,⟨Z3317,Z6532,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z583 80),(R Z4761 u84 84),(R Z7832 u116 116),(R u80 Z583 80)⟩,⟨Z1749,(R (R (R (R Z5348 u26 26) u90 90) u96 96) u117 117),Z1749,Z1749⟩,⟨Z2459,Z5777,Z2459,Z2459⟩,⟨Z3534,(R Z6729 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),Z4889,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z5437 u96 96),Z1888,Z1888⟩,⟨Z2723,(R Z6036 u75 75),Z2723,Z2723⟩,⟨Z3763,Z6853,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4266 u26 26) u90 90),Z7329,(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5182 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,(R (R Z5577 u93 93) u117 117),Z2180,Z2180⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6362 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4472,(R Z7721 u116 116),(R u71 Z329 71)⟩,⟨Z1564,Z5275,Z1564,Z1564⟩,⟨Z2342,Z5686,Z2342,Z2342⟩,⟨Z3353,(R Z6568 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4788 u26 26) u90 90),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1765,(R (R Z5368 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z5841,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z6770,Z3616,Z3616⟩⟩,⟨⟨Z917,(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),Z917,Z917⟩,⟨Z1927,Z5459,Z1927,Z1927⟩,⟨Z2839,(R Z6084 u104 104),Z2839,Z2839⟩,⟨Z3824,Z6871,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4308 u26 26) u90 90),Z7513,Z160⟩,⟨Z1196,(R (R Z5203 u26 26) u90 90),Z1196,Z1196⟩,⟨(R u107 (R Z2239 u75 75) 107),(R Z5606 u96 96),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4548,(R Z7753 u28 28),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5309 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),Z5711,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,Z6620,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4822 u93 93) u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1822,(R (R Z5396 u26 26) u90 90),Z1822,Z1822⟩,⟨(R (R Z2612 u116 116) u118 118),Z5954,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3663,Z6809,Z3663,Z3663⟩⟩,⟨⟨Z974,(R Z5095 u84 84),Z974,Z974⟩,⟨(R u7 Z1981 7),Z5494,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),(R Z6130 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3873,(R Z6993 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4010,(R Z7153 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5126 u84 84) u96 96),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),(R Z5527 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2959 121),(R Z6212 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4372 u93 93) u96 96),(R Z7590 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1369,(R Z5236 u96 96),Z1369,Z1369⟩,⟨(R u107 Z2274 107),(R (R Z5639 u96 96) u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3235 u64 64),Z6478,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4696 u117 117),(R Z7806 u116 116),(R Z490 u90 90)⟩,⟨Z1724,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1724,Z1724⟩,⟨Z2437,(R Z5749 u117 117),Z2437,Z2437⟩,⟨Z3501,(R (R Z6684 u104 104) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4857,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1853,(R Z5423 u93 93),Z1853,Z1853⟩,⟨(R Z2664 u116 116),Z6004,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3733,(R Z6837 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4172 u84 84),(R (R Z7273 u75 75) u104 104),(R u1 Z40 1)⟩,⟨(R Z1125 u118 118),(R Z5151 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2141,(R Z5561 u93 93),Z2141,Z2141⟩,⟨(R u57 Z3029 57),Z6268,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4428 u96 96),(R Z7641 u116 116),(R u7 Z314 7)⟩,⟨Z1461,Z5258,Z1461,Z1461⟩,⟨Z2304,Z5664,Z2304,Z2304⟩,⟨Z3321,(R Z6542 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z587,(R Z4771 u96 96),(R (R Z7846 u104 104) u116 116),Z587⟩,⟨Z1753,(R (R Z5353 u26 26) u90 90),Z1753,Z1753⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5784 u117 117),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3574,(R Z6746 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),(R Z4900 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5442 u96 96),Z1897,Z1897⟩,⟨Z2741,Z6050,Z2741,Z2741⟩,⟨Z3778,(R Z6858 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4274 u26 26) u90 90),(R Z7372 u104 104),Z88⟩,⟨(R u71 Z1161 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2187,(R Z5586 u93 93),Z2187,Z2187⟩,⟨(R (R Z3093 u28 28) u64 64),Z6370,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4488,(R Z7735 u28 28),(R u71 Z333 71)⟩,⟨Z1571,(R Z5288 u117 117),Z1571,Z1571⟩,⟨Z2347,Z5692,Z2347,Z2347⟩,⟨Z3372,(R Z6584 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4793 u26 26) u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1791 u43 43),(R (R Z5374 u26 26) u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2556 u117 117),(R Z5849 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3632,Z6776,Z3632,Z3632⟩⟩,⟨⟨Z940,(R (R (R Z5080 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨Z1937,Z5466,Z1937,Z1937⟩,⟨(R u120 Z2856 120),(R Z6094 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3835,(R (R Z6876 u104 104) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4312 u26 26) u90 90),(R Z7522 u28 28),Z164⟩,⟨(R u120 Z1212 120),(R Z5208 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2253,(R Z5611 u96 96),Z2253,Z2253⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6424,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4564,(R (R Z7759 u28 28) u104 104),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),(R (R Z5315 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5716,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3422,(R Z6634 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R Z4831 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1826,(R (R Z5401 u26 26) u90 90),Z1826,Z1826⟩,⟨Z2620,(R Z5962 u75 75),Z2620,Z2620⟩,⟨Z3670,(R Z6813 u104 104),Z3670,Z3670⟩⟩,⟨⟨Z982,(R Z5101 u84 84),Z982,Z982⟩,⟨(R u7 Z1990 7),(R Z5505 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z6144,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3877,(R (R Z6999 u28 28) u116 116),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35100 ok35100)
