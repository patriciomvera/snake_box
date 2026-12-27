import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s31537 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9329000488) (lf 90117) (lf 90117)) (node (lf 162730942472230) (lf 1035937872303685672) (lf 162730942472230) (lf 162730942472230)) (node (lf 1062970472097464516) (lf 8412724220483030745172) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 679987) (lf 6272640659568023879692) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 13691347020) (lf 614411) (lf 614411)) (node (lf 35737416572945) (lf 8486421102795223040044) (lf 35737416572945) (lf 35737416572945)) (node (lf 14967054547) (lf 1130485979237498892) (lf 14967054547) (lf 14967054547)) (node (lf 3219847) (lf 10066984982) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 1026920777309929496) (lf 12013707411) (lf 12013707411)) (node (lf 4094124077) (lf 126456051843126) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 138000118366250) (lf 6241755165) (lf 6241755165)) (node (lf 3359031) (lf 1507408) (lf 3359031) (lf 3359031))) (node (node (lf 14832345237) (lf 8043645193033766928412) (lf 14832345237) (lf 14832345237)) (node (lf 125908377247941) (lf 12885770304) (lf 125908377247941) (lf 125908377247941)) (node (lf 135255434215590) (lf 7969624018563054534664) (lf 135255434215590) (lf 135255434215590)) (lf 3359083))) (node (node (node (lf 1138823) (lf 11543863340) (lf 1138823) (lf 1138823)) (node (lf 33538393350187) (lf 1008926169741606952) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449862223) (lf 8855473103149164445786) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7453277316283856453644) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 123154631311456) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080969475564880016) (lf 1026915280154820652) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48933972287513) (lf 1130500273425743892) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260685) (lf 7453340374375221149722) (lf 3260685) (lf 3260685))) (node (node (lf 14295408787) (lf 1026937269984591896) (lf 14295408787) (lf 14295408787)) (node (lf 105565935550638) (lf 13422362682) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321423) (lf 11812167728) (lf 15101321423) (lf 15101321423)) (node (lf 3522881) (lf 118753162035270) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 8412634117704157593628) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 954873079279550536) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 91268592222216) (lf 7315742765) (lf 7315742765)) (lf 3473779))) (node (node (node (lf 9463472261) (lf 125353654517818) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 7527091331768779194412) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 131956697071716) (lf 1728595) (lf 1728595)) (node (lf 140754200477912) (lf 7010438369321756573716) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1302673) (lf 868363) (lf 1302673) (lf 1302673)) (node (lf 65425170161703) (lf 12214288438) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930377) (lf 1130525562327777302) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293463) (lf 11140726822) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 774704900767809564) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248559289) (lf 15435874362) (lf 17248559289) (lf 17248559289)) (node (lf 6913040483) (lf 1130525565012131902) (lf 6913040483) (lf 6913040483)) (lf 3490125)) (node (node (lf 1335331) (lf 126454307012636) (lf 1335331) (lf 1335331)) (node (lf 14497161352) (lf 9150666034429723279432) (lf 14497161352) (lf 14497161352)) (node (lf 61030076833871) (lf 882780298453483528) (lf 61030076833871) (lf 61030076833871)) (lf 3506557))) (node (node (node (lf 1237127) (lf 1026930675532202056) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 8265006130714777223212) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 1130485978969063432) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 909808493958610964) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 3892641816) (lf 5435957261) (lf 5435957261)) (node (lf 12953526455) (lf 112162400469046) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 1130534358689366042) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 104465416306736) (lf 3424553) (lf 3424553))) (node (node (lf 981871590655615114) (lf 774704904928591900) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042054213) (lf 918839884214009920) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789637) (lf 1130534361910591562) (lf 15369789637) (lf 15369789637)) (lf 3277151)) (node (node (lf 1876101) (lf 105557411708968) (lf 1876101) (lf 1876101)) (node (lf 981896882577490058) (lf 1008918473831350348) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1657386792662171696) (lf 5682263784414951669772) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 85771235426332)))) (node (node (node (node (lf 286727) (lf 94567328596012) (lf 286727) (lf 286727)) (node (lf 1400875) (lf 954875276826345512) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1026937270387376212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 91268860657676) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 116557561544788) (lf 1663115) (lf 1663115)) (node (lf 91882494649641645491191824) (lf 112161729380396) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16577667223) (lf 1130500272888872972) (lf 16577667223) (lf 16577667223)) (node (lf 3449251) (lf 6494019610548032061466) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 475160) (lf 12013756563) (lf 12013756563)) (node (lf 4094009373) (lf 900825483422728250) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 16845717546) (lf 14832853149) (lf 14832853149)) (node (lf 3391803) (lf 107764890763326) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 8855301932278463594524) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 7822338331533634011208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076801099) (lf 7969660047360073564168) (lf 61030076801099) (lf 61030076801099)) (lf 3506539))) (node (node (node (lf 1204363) (lf 954863185889493046) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 1080987063388209192) (lf 59926403964941) (lf 59926403964941)) (node (lf 130856783569098) (lf 131956025983066) (lf 130856783569098) (lf 130856783569098)) (node (lf 16712130791) (lf 12349177868) (lf 16712130791) (lf 16712130791))) (node (node (lf 139275) (lf 125353654567012) (lf 139275) (lf 139275)) (node (lf 1499315) (lf 1035922479409578028) (lf 1499315) (lf 1499315)) (node (lf 66526963769369) (lf 1130514567077117972) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 10335420442) (lf 3211535) (lf 3211535))) (node (node (lf 14295408773) (lf 14630469656) (lf 14295408773) (lf 14295408773)) (node (lf 105015575691422) (lf 1008922871206674490) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843297) (lf 138001461477438) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 999910174259544138) (lf 3162439) (lf 3162439))) (node (node (lf 12953313437) (lf 8265096193911231774748) (lf 12953313437) (lf 12953313437)) (node (lf 44535120453641) (lf 9150566955237920948296) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693645) (lf 828759097586614280) (lf 7315693645) (lf 7315693645)) (lf 3424633))) (node (node (node (lf 10000375941) (lf 1105978) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 9150404810258172526636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1745107) (lf 136354877866086) (lf 1745107) (lf 1745107)) (node (lf 2056315) (lf 7969741118750436147220) (lf 2056315) (lf 2056315))) (node (node (lf 1433739) (lf 16644104312) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 7822320307239519846454) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 765696606900404250) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244315) (lf 7010555475006696325162) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 900805692213231644) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 16643981370) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 138001863278660) (lf 15504023779) (lf 15504023779)) (lf 3375445)) (node (node (lf 1400995) (lf 819749693805658152) (lf 1400995) (lf 1400995)) (node (lf 58829979623499) (lf 8412670172889455689804) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058031) (lf 909801896486158344) (lf 132507192058031) (lf 132507192058031)) (lf 1105931))) (node (node (node (lf 22541666230281) (lf 13422878792) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452199) (lf 8855301941074556616748) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400518164) (lf 1130500272620437512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941725) (lf 828747003898052630) (lf 1941725) (lf 1941725))) (node (node (lf 9731940489) (lf 131948911853592) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 8855392018564662329398) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 1130507971215212582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 11811815472) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 819740897981153308) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 116561118134336) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365639) (lf 1007696) (lf 61029808365639) (lf 61029808365639)) (lf 3440993)) (node (node (lf 56628540153895) (lf 475176) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 8855464088253328293964) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753663541484) (lf 81373255860236) (lf 140753663541484) (lf 140753663541484)) (lf 1026906486276390940)))) (node (node (node (node (lf 548883) (lf 900814492534374444) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1117004865827602472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 126458065109076) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 7231889365801174908940) (lf 2056371) (lf 2056371))) (node (node (lf 81000833945388945089052676) (lf 1008926172627337306) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 8855392013067104190508) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254427451542) (lf 1130514566540247052) (lf 135254427451542) (lf 135254427451542)) (node (lf 3383707) (lf 765696604417376282) (lf 3383707) (lf 3383707))) (node (node (lf 46730922074131) (lf 918844280247222296) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576148527) (lf 1080969471201902650) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 855780694478536752) (lf 14832804045) (lf 14832804045)) (node (lf 3277119) (lf 107757508804676) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 7822320292945868685340) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 8486421118188385828936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133265261609034) (lf 7969669054559328321544) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375473))) (node (node (node (lf 1597587) (lf 100064887128118) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292748) (lf 15301640232) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843418185) (lf 126458870415456) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 9395814412) (lf 16577781943) (lf 16577781943))) (node (node (lf 647179) (lf 126453166194790) (lf 647179) (lf 647179)) (node (lf 12282388627) (lf 11543593004) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 1130494776001740822) (lf 14564368585) (lf 14564368585)) (node (lf 3326223) (lf 93469628776486) (lf 3326223) (lf 3326223))) (node (node (lf 10256524826167014998022) (lf 125351439925272) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028284) (lf 1080983764853276730) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401323098192) (lf 138003206307928) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293511) (lf 130856380121176) (lf 3293511) (lf 3293511))) (node (node (lf 15100780689) (lf 8412697168098940895260) (lf 15100780689) (lf 15100780689)) (node (lf 48933166948361) (lf 1026930673317609544) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177933) (lf 855785093397463048) (lf 16175177933) (lf 16175177933)) (lf 3539321))) (node (node (node (lf 13221666949) (lf 900825487919087680) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 1035922479140782124) (lf 4228259887) (lf 4228259887)) (node (lf 1794259) (lf 137999045009434) (lf 1794259) (lf 1794259)) (node (lf 2056411) (lf 7010528441314304147476) (lf 2056411) (lf 2056411))) (node (node (lf 1695879) (lf 864776894657298456) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 8855337975369133785142) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 1130507970409906202) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391773) (lf 12349423658) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 10469310492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 8486403099391829803072) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 138002265882694) (lf 15504007331) (lf 15504007331)) (lf 3490133)) (node (node (lf 12013854883) (lf 1026915279751708712) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 9150539935839179931724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436039342) (lf 9127378952) (lf 131957436039342) (lf 131957436039342)) (lf 100059182202891))) (node (node (node (lf 79791760605864921497911300) (lf 981896878281670732) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 7822320301741961707564) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 137997836664840) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249018049) (lf 7453250300183650320406) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456905) (lf 918828887084204056) (lf 11879456905) (lf 11879456905)) (node (lf 34638576115739) (lf 119858981978166) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869909) (lf 137999850012710) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 104465953243198) (lf 3391789) (lf 3391789))) (node (node (lf 10478164998020038606860) (lf 100066027552796) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907840311491) (lf 8486511185782886891584) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 16846274670) (lf 61029808136231) (lf 61029808136231)) (lf 3375461)) (node (node (lf 88859811120685952352403462) (lf 1008911876090232872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344237589254090412032012) (lf 126457528238156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753663541424) (lf 6125012663782550487052) (lf 140753663541424) (lf 140753663541424)) (lf 10469212171)))) (node (node (node (node (lf 1138821) (lf 1080958476085461003) (lf 1138821) (lf 1138821)) (node (lf 95669055742090) (lf 1026937269984591912) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989323) (lf 136353669906516) (lf 6375989323) (lf 6375989323)) (node (lf 1126035161941164210) (lf 7969759128750899150860) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112710479093893) (lf 14630469639) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 1008900881645305900) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 1130485979774369812) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 828759098794573850) (lf 3293449) (lf 3293449))) (node (node (lf 83418980732527781374738436) (lf 1117002666804314136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732412989545260630046) (lf 954873077803057210) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 1130514568956166192) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 13153992772) (lf 3408193) (lf 3408193))) (node (node (lf 1564831) (lf 109961632350236) (lf 1564831) (lf 1564831)) (node (lf 12027736542807803314182) (lf 112163608428616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941613) (lf 7453178234893030866952) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 12214255627) (lf 1409359877) (lf 1409359877)) (node (lf 11879686315) (lf 16107044904) (lf 11879686315) (lf 11879686315)) (node (lf 101553310987325458780586000) (lf 136354475212896) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161204) (lf 118756651761676) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 647215) (lf 131948912394251) (lf 647215) (lf 647215)) (node (lf 12349489300) (lf 864791188308705334) (lf 12349489300) (lf 12349489300)) (node (lf 16711885001) (lf 1130507970141470742) (lf 16711885001) (lf 16711885001)) (node (lf 3162391) (lf 104464745218086) (lf 3162391) (lf 3162391))) (node (node (lf 12282224791) (lf 131948912394264) (lf 12282224791) (lf 12282224791)) (node (lf 141300197744825) (lf 125351439925306) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305049) (lf 1130511271360757822) (lf 15101305049) (lf 15101305049)) (lf 3244363)) (node (node (lf 123155906789520) (lf 1008892085552283676) (lf 123155906789520) (lf 123155906789520)) (node (lf 14497161412) (lf 9150620998433449492552) (lf 14497161412) (lf 14497161412)) (node (lf 15906480301) (lf 7231979435594699227144) (lf 15906480301) (lf 15906480301)) (lf 3391869))) (node (node (node (lf 188423) (lf 918844284475113544) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 11543199788) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 138002266234954) (lf 14698569875) (lf 14698569875)) (node (lf 892989) (lf 104463537258516) (lf 892989) (lf 892989))) (node (node (lf 7600842271574581133446) (lf 1008892084880637976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 137999044706330) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227943) (lf 972878686393663536) (lf 3227943) (lf 3227943))) (node (node (lf 120407194837147) (lf 7379472334386467536924) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 109964048269376) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382426180) (lf 2056262) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391835)) (node (node (lf 1876131) (lf 954863182198259752) (lf 1876131) (lf 1876131)) (node (lf 981897982156300482) (lf 981896876067078220) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856946257) (lf 9127460872) (lf 62129856946257) (lf 62129856946257)) (lf 116557561364504))) (node (node (node (lf 1138699) (lf 112157300195339) (lf 1138699) (lf 1138699)) (node (lf 35737416622121) (lf 109962706092076) (lf 35737416622121) (lf 35737416622121)) (node (lf 990910679573217428) (lf 1130525561388253192) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1157561459784024256) (lf 8191210135125922136086) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1812111379) (lf 1080958476085461016) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 9150593966940080570422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321741) (lf 1130500274902138922) (lf 6510321741) (lf 6510321741)) (node (lf 3211569) (lf 13154844740) (lf 3211569) (lf 3211569))) (node (node (lf 14832345243) (lf 85769020981276) (lf 14832345243) (lf 14832345243)) (node (lf 112713432342661) (lf 8855464081656258527296) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726941351) (lf 7231754255613330292744) (lf 135805726941351) (lf 135805726941351)) (lf 3506533)) (node (node (lf 1035923583015338118) (lf 12885426216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 136353133035596) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 7231817308207136849932) (lf 974931) (lf 974931)) (lf 105562444922920))))) (node (node (node (node (node (lf 155653) (lf 131950724382760) (lf 155653) (lf 155653)) (node (lf 162730472685576) (lf 1080973869248479272) (lf 162730472685576) (lf 162730472685576)) (node (lf 990904631520952460) (lf 8486511196778003169364) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111830139851395718072385586) (lf 7231871351402665394188) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155211) (lf 981901276328181844) (lf 1155211) (lf 1155211)) (node (lf 62126769446953) (lf 918828889097732140) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564352151) (lf 1130488178260787212) (lf 14564352151) (lf 14564352151)) (node (lf 3252619) (lf 118757322850326) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 12214255640) (lf 14161191059) (lf 14161191059)) (node (lf 4094124061) (lf 12214681654) (lf 4094124061) (lf 4094124061)) (node (lf 15101305051) (lf 1130514568553513002) (lf 15101305051) (lf 15101305051)) (node (lf 3408183) (lf 14497022040) (lf 3408183) (lf 3408183))) (node (node (lf 14832345229) (lf 8265006121918684200988) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289221) (lf 9150666030031676768320) (lf 117111747289221) (lf 117111747289221)) (node (lf 135255904018598) (lf 76974940848136) (lf 135255904018598) (lf 135255904018598)) (lf 3391851))) (node (node (node (lf 1204359) (lf 100064886734902) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 119853881704488) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 126458467762266) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 792710505600253964) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 1080987064931844192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564863632) (lf 8855464070661142249516) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426865689) (lf 138001058529300) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 8191210137324945391642) (lf 3293453) (lf 3293453))) (node (node (lf 10537312389) (lf 1035944469373550616) (lf 10537312389) (lf 10537312389)) (node (lf 105565935550622) (lf 981896874993221690) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321375) (lf 16845766704) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 655430) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 918820093004709916) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 9150539933640156676168) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584194661) (lf 6494019600652427411464) (lf 7584194661) (lf 7584194661)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 9329000506) (lf 10000343173) (lf 10000343173)) (node (lf 11879686285) (lf 8412535047308448284716) (lf 11879686285) (lf 11879686285)) (node (lf 6107603027) (lf 136354743648356) (lf 6107603027) (lf 6107603027)) (node (lf 140754200477880) (lf 6272586620770541846548) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1433745) (lf 1138794) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 7379562420672666271798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554312) (lf 16845553686) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3490073) (lf 118758396592166) (lf 3490073) (lf 3490073))) (node (node (lf 48929945329673) (lf 819740897712603164) (lf 48929945329673) (lf 48929945329673)) (node (lf 17248559281) (lf 131948912394298) (lf 17248559281) (lf 17248559281)) (node (lf 7181475939) (lf 16845881406) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 2886000675) (lf 10469851164) (lf 2886000675) (lf 2886000675)) (node (lf 118760746287240) (lf 131954818023496) (lf 118760746287240) (lf 118760746287240)) (node (lf 13503521126143666798638) (lf 882780299124572168) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3539325))) (node (node (node (lf 1368199) (lf 1035937874786959432) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 8412580083304722071596) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 1130488177992351752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056413) (lf 9932767252) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 109955994943512) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 8265096208204882935862) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 1130496976098770982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457321) (lf 7969876242132420296752) (lf 3457321) (lf 3457321))) (node (node (lf 981870491076804746) (lf 8855211860285916020764) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042086981) (lf 9150503900445091135552) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 138003205521488) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 125355869618308) (lf 119852807700520) (lf 125355869618308) (lf 125355869618308)) (node (lf 981897982089117834) (lf 123158993305676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792527724592) (lf 7231790286609372577804) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 819740903416971292)))) (node (node (node (node (lf 155659) (lf 864785690750451719) (lf 155659) (lf 155659)) (node (lf 58827026571307) (lf 1008918473160097832) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062970472097415308) (lf 9150611997831264501844) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023603) (lf 6494019602851450667020) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 14228185172) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491159056) (lf 8265096202707324796972) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135254830153938) (lf 138001058463756) (lf 135254830153938) (lf 135254830153938)) (node (lf 3482023) (lf 828755800259641370) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 918839882200645656) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1026926274868150330) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130534359763107882) (lf 15101305045) (lf 15101305045)) (node (lf 3473723) (lf 12751257662) (lf 3473723) (lf 3473723))) (node (node (lf 4228112411) (lf 9150449837458353291292) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 8043699260418551283784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076801067) (lf 81372987424776) (lf 61030076801067) (lf 61030076801067)) (lf 3285391))) (node (node (node (lf 1335435) (lf 981884783653765174) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 1117015860944044072) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412361) (lf 136354072559706) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040055) (lf 7453340366678639755276) (lf 2040055) (lf 2040055))) (node (node (lf 253969) (lf 1080989264223535204) (lf 253969) (lf 253969)) (node (lf 1466531) (lf 8855473077860397006892) (lf 1466531) (lf 1466531)) (node (lf 66526426767385) (lf 137998642053140) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 118757591285786) (lf 3244303) (lf 3244303))) (node (node (lf 954848892909928580) (lf 1026943867054456856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 116555346772026) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 16845832262) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211591) (lf 118760812511306) (lf 3211591) (lf 3211591))) (node (node (lf 15100797085) (lf 954848890023739420) (lf 15100797085) (lf 15100797085)) (node (lf 48933166964745) (lf 119860189937736) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 792708305905909768) (lf 7315693613) (lf 7315693613)) (lf 3449251))) (node (node (node (lf 1155205) (lf 475147) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 16107044970) (lf 14698586323) (lf 14698586323)) (node (lf 1007723) (lf 91269397528596) (lf 1007723) (lf 1007723))) (node (node (lf 1695883) (lf 16643981323) (lf 1695883) (lf 1695883)) (node (lf 101717107957911) (lf 8043681236124437119030) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905947) (lf 1130496975293464602) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 96768432144426) (lf 3277083) (lf 3277083))) (node (node (lf 50029725442067) (lf 918820090991149084) (lf 50029725442067) (lf 50029725442067)) (node (lf 6644342851) (lf 7527172407557188288576) (lf 6644342851) (lf 6644342851)) (node (lf 15369789635) (lf 1130522266879852612) (lf 15369789635) (lf 15369789635)) (lf 3391829)) (node (node (lf 1466531) (lf 94561892663336) (lf 1466531) (lf 1466531)) (node (lf 58829979607107) (lf 8486457149184428113996) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235982) (lf 74772159971336) (lf 131957436235982) (lf 131957436235982)) (lf 85771235328024))) (node (node (node (lf 40134926082057) (lf 13422362635) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226795) (lf 9150449846254446313516) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 138001058430984) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754267504860) (lf 7010456384819777716246) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1187981) (lf 327704) (lf 1187981) (lf 1187981)) (node (lf 34638710399019) (lf 9150539923744552026166) (lf 34638710399019) (lf 34638710399019)) (node (lf 9224371956382669815962) (lf 1130511269750145062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260715) (lf 118759067680816) (lf 3260715) (lf 3260715))) (node (node (lf 33537051025421) (lf 7527091322972686172188) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111478853827) (lf 8265123235300205346880) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808365607) (lf 2056272) (lf 61029808365607) (lf 61029808365607)) (lf 3473761)) (node (node (lf 88858040197222780681601030) (lf 918839882200645672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 9150611993433217990732) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153054011731837104) (lf 5682272791614206427148) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 85771235967004)))) (node (node (node (node (lf 548899) (lf 900814488306286603) (lf 548899) (lf 548899)) (node (lf 90068884532267570048622602) (lf 13690830888) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 1080980466318524500) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 765688907164893196) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 119856096428122) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 9150539918246993887276) (lf 132504104607917) (lf 132504104607917)) (node (lf 135254830153878) (lf 137998105182220) (lf 135254830153878) (lf 135254830153878)) (node (lf 3178761) (lf 7969759136447480545306) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 1008916274136809496) (lf 46731190542357) (lf 46731190542357)) (node (lf 96111964126363120197550110) (lf 1116998268757737530) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832803997) (lf 1130507971886301232) (lf 14832803997) (lf 14832803997)) (node (lf 3309887) (lf 972885277557702724) (lf 3309887) (lf 3309887))) (node (node (lf 6375858207) (lf 8043681221830785957916) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167501956) (lf 918844282260521032) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288176133265261412394) (lf 82472499068936) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408241))) (node (node (node (lf 1597603) (lf 1080963973643681803) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 15435874344) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192781) (lf 1080987063388291168) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023607) (lf 909804095912099852) (lf 2023607) (lf 2023607))) (node (node (lf 253959) (lf 1080990363735162982) (lf 253959) (lf 253959)) (node (lf 1515699) (lf 9150666019036560490540) (lf 1515699) (lf 1515699)) (node (lf 16711885013) (lf 1130496975025029142) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 96768163708966) (lf 3195157) (lf 3195157))) (node (node (lf 10256632912558071889926) (lf 1080989262411497496) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 175926223011888) (lf 14630469690) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101321437) (lf 138003608961118) (lf 15101321437) (lf 15101321437)) (lf 3342663)) (node (node (lf 15101075613) (lf 981870487788011548) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852041) (lf 8855464086054305038408) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177901) (lf 101164197134344) (lf 16175177901) (lf 16175177901)) (lf 3187075))) (node (node (node (lf 1613957) (lf 12885426187) (lf 1613957) (lf 1613957)) (node (lf 7449485359) (lf 94565114003500) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 138000118751274) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 96766955749396) (lf 1007725) (lf 1007725))) (node (node (lf 1433759) (lf 918820090991050776) (lf 1433759) (lf 1433759)) (node (lf 135802102669463) (lf 9150485880549023481910) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961242) (lf 1130511268944838682) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440925) (lf 7453340383171314171946) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 6715389547731715719196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 900825485704495168) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 16844980294) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539285)) (node (node (lf 15235080355) (lf 1116987273641295912) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 116561923440716) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317645164718) (lf 909801896888844296) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 100064886702104))) (node (node (node (lf 79174032212100) (lf 1008918476045942860) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040583343) (lf 8412616112101741101100) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 1130514566271811592) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248952545) (lf 96767089967126) (lf 17248952545) (lf 17248952545))) (node (node (lf 1450129) (lf 954857684640038936) (lf 1450129) (lf 1450129)) (node (lf 34638576050203) (lf 8412724203990356328502) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 1130525563401519142) (lf 6241869901) (lf 6241869901)) (node (lf 3457325) (lf 104465953325118) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998020038557708) (lf 864776894657544220) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 125908377182403) (lf 8855446067257749012544) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 5682227753418909384712) (lf 65427854647335) (lf 65427854647335)) (lf 3391845)) (node (node (lf 127005875298467) (lf 1026926274868150312) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947084) (lf 1080976068272013388) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753663525040) (lf 6272586616372495335436) (lf 140753663525040) (lf 140753663525040)) (lf 10470121500)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 94569476931722) (lf 1080980466318344232) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 123159932829786) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 93467883945996) (lf 991349) (lf 991349))) (node (node (lf 112711552835717) (lf 14630838362) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080969475564880044) (lf 8855446056262632734764) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769429) (lf 1130488178797658132) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 909828290133966874) (lf 3178765) (lf 3178765))) (node (node (lf 10182981046451145187332) (lf 13422362648) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 106115691372719) (lf 981894675969933370) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 138000521101360) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440961) (lf 118760409858116) (lf 3440961) (lf 3440961))) (node (node (lf 1826975) (lf 7822338307344378200092) (lf 1826975) (lf 1826975)) (node (lf 12027736546106405347334) (lf 8043735289215570313288) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7584194667) (lf 84671522357256) (lf 7584194667) (lf 7584194667)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 12214951990) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 16643981352) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 126459138850916) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1693419988264583256) (lf 8781623033578455236620) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81605370723245044590002182) (lf 131950724382826) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 1035927976698921014) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 137998776188950) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211543) (lf 7969876236634862157862) (lf 3211543) (lf 3211543))) (node (node (lf 819742003734659206) (lf 868376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575601) (lf 15301640250) (lf 12953575601) (lf 12953575601)) (node (lf 17248821465) (lf 138001460543550) (lf 17248821465) (lf 17248821465)) (lf 3391821)) (node (node (lf 123158188507292) (lf 123155772080156) (lf 123158188507292) (lf 123158188507292)) (node (lf 118760746287240) (lf 126457259802696) (lf 118760746287240) (lf 118760746287240)) (node (lf 1957999) (lf 855758700689211400) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 319495) (lf 954873077803057163) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 7379562415175108132908) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 138003608412254) (lf 1744981) (lf 1744981)) (node (lf 761917) (lf 7453367392674450538516) (lf 761917) (lf 761917))) (node (node (lf 1187857) (lf 1116978477548142616) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 8412634131997808754742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 1130522264061280282) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260711) (lf 12349472816) (lf 3260711) (lf 3260711))) (node (node (lf 120407060603027) (lf 7527046286976412385308) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 8265060184905422045248) (lf 1613893) (lf 1613893)) (node (lf 1603345246266892386) (lf 138004682096710) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3490139)) (node (node (lf 1417349) (lf 1008906378532012072) (lf 1417349) (lf 1417349)) (node (lf 8043708269824413548682) (lf 119860458373196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856946225) (lf 118756383326216) (lf 62129856946225) (lf 62129856946225)) (lf 123154631229464))) (node (node (node (lf 106507) (lf 112159515033676) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 7822338316140471222316) (lf 35737416605737) (lf 35737416605737)) (node (lf 972894631594852500) (lf 16845438984) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162371) (lf 7969876227838769135638) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 1116987273641295896) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550600218) (lf 123157516910646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 138001058709546) (lf 6510321693) (lf 6510321693)) (node (lf 3244337) (lf 12348686406) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 1116978477548388380) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 125357211287616) (lf 125908377215173) (lf 125908377215173)) (node (lf 135255904018658) (lf 630578719320277000) (lf 135255904018658) (lf 135255904018658)) (lf 3539301)) (node (node (lf 1035927981061849222) (lf 918844280247222312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 8265123246295321624660) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007715) (lf 693631313126834188) (lf 1007715) (lf 1007715)) (lf 119856096297000))))) (node (node (node (node (node (lf 286725) (lf 1105960) (lf 286725) (lf 286725)) (node (lf 1333091880732508168) (lf 1117002666804314152) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1062962225558880396) (lf 123159530176596) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 7453232280287582666764) (lf 2056439) (lf 2056439))) (node (node (lf 1269899) (lf 1008922874092453972) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 8855355984270085161004) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577716441) (lf 1130494775330652172) (lf 16577716441) (lf 16577716441)) (node (lf 3318163) (lf 6272640667264605274138) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 116553870163992) (lf 10403111059) (lf 10403111059)) (node (lf 4362575917) (lf 131953610063926) (lf 4362575917) (lf 4362575917)) (node (lf 14832853205) (lf 138000118448170) (lf 14832853205) (lf 14832853205)) (node (lf 3522871) (lf 14899675230) (lf 3522871) (lf 3522871))) (node (node (lf 990878240020267148) (lf 8412580074508629049372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311429) (lf 131954281152576) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 6493920521460625080328) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3441003))) (node (node (node (lf 1335431) (lf 918834384642424843) (lf 1335431) (lf 1335431)) (node (lf 59926672416811) (lf 14630469672) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 1080983764853407834) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 96766418878476) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980976582794) (lf 15033491552) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 9150611975841031946284) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 1130507970007253012) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 7453367395972985421850) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670533) (lf 116555346771992) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935485086) (lf 1035940071326974010) (lf 105565935485086) (lf 105565935485086)) (node (lf 14967070879) (lf 1071953476190060592) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 14496235590) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 112160655638556) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 116561655005256) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194637) (lf 7010528434717234380808) (lf 7584194637) (lf 7584194637)) (lf 3375481))) (node (node (node (lf 1122437) (lf 131948912001035) (lf 1122437) (lf 1122437)) (node (lf 15906250925) (lf 819749697295401004) (lf 15906250925) (lf 15906250925)) (node (lf 5704933443) (lf 1080990361923174502) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410315055288) (lf 7453178241490100633620) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1695889) (lf 16107044871) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 8265006136212335362102) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 1130534358420930582) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 130853024677926) (lf 3522841) (lf 3522841))) (node (node (lf 1261056275853262868) (lf 85765799608348) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1153027620231119024) (lf 868410) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181492323) (lf 1130534361105285182) (lf 7181492323) (lf 7181492323)) (lf 3244369)) (node (node (lf 6644097059) (lf 131951865233436) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 13503521126143398363182) (lf 7969876220142187741192) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3383707))) (node (node (node (lf 1122313) (lf 1080973871060746312) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 8486367059599694495788) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 1130494775062216712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105581) (lf 118757188632596) (lf 2105581) (lf 2105581))) (node (node (lf 5435957257) (lf 119852807553048) (lf 5435957257) (lf 5435957257)) (node (lf 136902151184567) (lf 8412670160794827784246) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 1130500274633703462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522857) (lf 11811733552) (lf 3522857) (lf 3522857))) (node (node (lf 981871590588432522) (lf 9150359765465805717532) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 112163071557696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129757741859012) (lf 138003608223824) (lf 129757741859012) (lf 129757741859012)) (lf 3375457)) (node (node (lf 1368103) (lf 131948912001064) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 8486529206778466173004) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 7453151215494289850380) (lf 132507192107185) (lf 132507192107185)) (lf 918820095219302428)))) (node (node (node (node (lf 286731) (lf 864785690750451723) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 1026932871938015272) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 125358553464916) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 828755799320117260) (lf 2056419) (lf 2056419))) (node (node (lf 42334217805837) (lf 14227767307) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 8412670155297269645356) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060287918230) (lf 1130507969470382092) (lf 122060287918230) (lf 122060287918230)) (node (lf 3514795) (lf 7010528444612839030810) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 1080969471201902616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 1035933474257109050) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 138001058758704) (lf 15101305037) (lf 15101305037)) (node (lf 3506491) (lf 12751339582) (lf 3506491) (lf 3506491))) (node (node (lf 6375596059) (lf 105563585773596) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 8265060189303468556360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 6493929528659879837704) (lf 61030076604459) (lf 61030076604459)) (lf 3309935))) (node (node (node (lf 1597579) (lf 1008906381418037302) (lf 1597579) (lf 1597579)) (node (lf 11068316686594672508940) (lf 15033172008) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62127843434569) (lf 125359358771296) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130743) (lf 7453367388276404027404) (lf 16712130743) (lf 16712130743))) (node (node (lf 253963) (lf 15301640203) (lf 253963) (lf 253963)) (node (lf 1466515) (lf 126455380754476) (lf 1466515) (lf 1466515)) (node (lf 103972048137830297449857048) (lf 1130534358286712852) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260687) (lf 7010528451209908797478) (lf 3260687) (lf 3260687))) (node (node (lf 30238650343447) (lf 1035951066443415576) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356260913) (lf 1080980466318344250) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457348696) (lf 138002266783818) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227975) (lf 14496235600) (lf 3227975) (lf 3227975))) (node (node (lf 15101075615) (lf 116558702215196) (lf 15101075615) (lf 15101075615)) (node (lf 48933703852101) (lf 9150593976835685220424) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315497005) (lf 792708306576998408) (lf 7315497005) (lf 7315497005)) (lf 3473785))) (node (node (node (lf 13221601413) (lf 1138746) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 864785690750566444) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 16643981418) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 6494019607249497178132) (lf 1007707) (lf 1007707))) (node (node (lf 1302663) (lf 16644137080) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 8265042165009354391606) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1130500273828397082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 909828291207708714) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 981870486713860124) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 7822320312737077985344) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1130525565414785092) (lf 15369789603) (lf 15369789603)) (lf 3424597)) (node (node (lf 1859747) (lf 864785690750451752) (lf 1859747) (lf 1859747)) (node (lf 99739700883462732043010058) (lf 954875278302806092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235950) (lf 972852292208869384) (lf 131957436235950) (lf 131957436235950)) (lf 2684551179))) (node (node (node (lf 79790579942186610048679940) (lf 13422911560) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 105564659515436) (lf 16040452267) (lf 16040452267)) (node (lf 121510330785989) (lf 1130507969201946632) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018097) (lf 8191048005539336503318) (lf 17249018097) (lf 17249018097))) (node (node (lf 11879456909) (lf 864785690750451736) (lf 11879456909) (lf 11879456909)) (node (lf 34638710399003) (lf 116560447045686) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810525) (lf 137999849930790) (lf 1810525) (lf 1810525)) (node (lf 3309867) (lf 122057602613296) (lf 3309867) (lf 3309867))) (node (node (lf 51129237069837) (lf 8264961085922410414108) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907571876035) (lf 119859653066816) (lf 125907571876035) (lf 125907571876035)) (node (lf 65428391780423) (lf 138004682096720) (lf 65428391780423) (lf 65428391780423)) (lf 3490145)) (node (node (lf 88859811084653856798556166) (lf 954868679756480552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 125358016593996) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124990128) (lf 7231799293808627335180) (lf 132507124990128) (lf 132507124990128)) (lf 1080949681804935196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879282806915083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 981901273039798312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 14227947604) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7453250294686092181516) (lf 1859763) (lf 1859763))) (node (node (lf 112710479126669) (lf 1080983766665396314) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 116559775957036) (lf 132503030833297) (lf 132503030833297)) (node (lf 135254830104726) (lf 1130525561656688652) (lf 135254830104726) (lf 135254830104726)) (node (lf 3211529) (lf 8191120065332397817882) (lf 3211529) (lf 3211529))) (node (node (lf 46730922074117) (lf 109958276907032) (lf 46730922074117) (lf 46730922074117)) (node (lf 11732417495893935505438) (lf 12885426234) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832738461) (lf 1130511270421233712) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 13153910852) (lf 3350935) (lf 3350935))) (node (node (lf 1302683) (lf 8265042150715703230492) (lf 1302683) (lf 1302683)) (node (lf 12027628456416746422278) (lf 8855355999663247949896) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288167125515646877738) (lf 6272586614173472079880) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 1080963975456096310) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 868392) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192777) (lf 15033253984) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 7969903243938975268876) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 15436144742) (lf 385055) (lf 385055)) (node (lf 1466517) (lf 131952938975276) (lf 1466517) (lf 1466517)) (node (lf 15101272265) (lf 1130500273559961622) (lf 15101272265) (lf 15101272265)) (node (lf 3227925) (lf 972878685722574886) (lf 3227925) (lf 3227925))) (node (node (lf 10256632915856606773254) (lf 15301640216) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 1080987063388209210) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321433) (lf 2056376) (lf 15101321433) (lf 15101321433)) (lf 3490121)) (node (node (lf 15101075601) (lf 119857237147676) (lf 15101075601) (lf 15101075601)) (node (lf 12101460473106039078920) (lf 9150611991234194735176) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906676941) (lf 972878683709308936) (lf 15906676941) (lf 15906676941)) (lf 3219847))) (node (node (node (lf 1105927) (lf 12886040640) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 1080958476085575724) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 138001460928574) (lf 1728659) (lf 1728659)) (node (lf 1007677) (lf 972878684514615316) (lf 1007677) (lf 1007677))) (node (node (lf 1695903) (lf 954848888546885656) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357895706) (lf 137999044624410) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490077) (lf 111062083518506) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897410068490) (lf 774704901707366428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 8855337980866691924032) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 138003205521478) (lf 1876069) (lf 1876069)) (lf 3342681)) (node (node (lf 1417379) (lf 11543085096) (lf 1417379) (lf 1417379)) (node (lf 120410416455883) (lf 8265123241897275113548) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 111059801817096) (lf 131407076245678) (lf 131407076245678)) (lf 105557411430411))) (node (node (node (lf 900799099506311300) (lf 1026932874555457612) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 900814490588217388) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 137997836746760) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248952513) (lf 972878684648833046) (lf 17248952513) (lf 17248952513))) (node (node (lf 1204243) (lf 1008900880973791256) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 8486511180285328752694) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 11141079078) (lf 6241869853) (lf 6241869853)) (node (lf 3522861) (lf 972881985465417790) (lf 3522861) (lf 3522861))) (node (node (lf 10537361557) (lf 900805692213379100) (lf 10537361557) (lf 10537361557)) (node (lf 117111747322053) (lf 123158187999296) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 6272523563778688778248) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424613)) (node (node (lf 127005875364007) (lf 1080969471201902632) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939107644646129676) (lf 13691076684) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007735) (lf 6493947545257412608012) (lf 1007735) (lf 1007735)) (lf 100064886702120)))) (node (node (node (node (lf 1335429) (lf 11543085063) (lf 1335429) (lf 1335429)) (node (lf 95668988559498) (lf 1117009263874179112) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 125358956118106) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 7231916387398939181068) (lf 958565) (lf 958565))) (node (node (lf 112711552966797) (lf 14630469643) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080961229026328720) (lf 9150593961442522431532) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332377) (lf 1130494775867523092) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 972878684917268506) (lf 3195149) (lf 3195149))) (node (node (lf 10537312403) (lf 981896874993221656) (lf 10537312403) (lf 10537312403)) (node (lf 106115691372703) (lf 1008916274136809530) (lf 106115691372703) (lf 106115691372703)) (node (lf 1576312102422429726) (lf 972874284790382640) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3473729) (lf 111056043720774) (lf 3473729) (lf 3473729))) (node (node (lf 10671579287) (lf 8043699236229295472668) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 8265096218100487585864) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742821) (lf 747672309632122888) (lf 7315742821) (lf 7315742821)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 112159514787898) (lf 1409392645) (lf 1409392645)) (node (lf 11611234445) (lf 819749694074175532) (lf 11611234445) (lf 11611234445)) (node (lf 101553901350691461298487312) (lf 1080989262411546724) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 206716307144792) (lf 5682272796012252938260) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1187979) (lf 136348770959466) (lf 1187979) (lf 1187979)) (node (lf 34638307680295) (lf 100062672142390) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 1130514567211335702) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227927) (lf 11140644902) (lf 3227927) (lf 3227927))) (node (node (lf 13745439023113) (lf 16107044888) (lf 13745439023113) (lf 13745439023113)) (node (lf 17248559295) (lf 126450951569466) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564942040) (lf 1130514569895690302) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3440973)) (node (node (lf 123158188507280) (lf 125354795368476) (lf 123158188507280) (lf 123158188507280)) (node (lf 13490487432) (lf 1117002666804592712) (lf 13490487432) (lf 13490487432)) (node (lf 62129856929895) (lf 7969849198544423469064) (lf 62129856929895) (lf 62129856929895)) (lf 3441021))) (node (node (node (lf 581639) (lf 954873081494143048) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 7822284272944942678060) (lf 7449468967) (lf 7449468967)) (node (lf 51132995625029) (lf 1130480481410842632) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020074998952721350716) (lf 882786896194338836) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1140957193) (lf 10469212184) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 8486421108292781178934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 1130525562596212762) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 855780691592855600) (lf 3309863) (lf 3309863))) (node (node (lf 711654513434574986) (lf 8264916049926136627228) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 46734412161093) (lf 8412634137495366893632) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603345245797105732) (lf 138002265931850) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3162463)) (node (node (lf 1876141) (lf 1026920777309929512) (lf 1876141) (lf 1876141)) (node (lf 927853687049044106) (lf 8412724216084984234060) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856716849) (lf 122054918258696) (lf 62129856716849) (lf 62129856716849)) (lf 9329000472))) (node (node (node (lf 221195) (lf 1117004867103031372) (lf 221195) (lf 221195)) (node (lf 62125695672361) (lf 8265060173910305767468) (lf 62125695672361) (lf 62125695672361)) (node (lf 990909030104334484) (lf 1130534357481406472) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3187075) (lf 10066903062) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 11543085080) (lf 10134659219) (lf 10134659219)) (node (lf 94905178115550791936065562) (lf 1026920777712959542) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820749) (lf 1130507971483648042) (lf 6241820749) (lf 6241820749)) (node (lf 3309873) (lf 1507398) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230797) (lf 10469457948) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853765) (lf 1035933474525855808) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846502) (lf 7453115184498247565320) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359079)) (node (node (lf 1035927981531652230) (lf 954873077803057192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871693) (lf 8412697198885266473044) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007699) (lf 7453178237092054122508) (lf 1007699) (lf 1007699)) (lf 126450682626059))))) (node (node (node (node (node (lf 548869) (lf 327691) (lf 548869) (lf 548869)) (node (lf 162730942472200) (lf 13422362664) (lf 162730942472200) (lf 162730942472200)) (node (lf 1062970472097464460) (lf 8486529211176512684116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023651) (lf 7969741114352389636108) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 116555346771979) (lf 1400971) (lf 1400971)) (node (lf 91882494582086001678942224) (lf 9150503889449974857772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14967054487) (lf 1130496974353940492) (lf 14967054487) (lf 14967054487)) (node (lf 3350935) (lf 828753601236353050) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 123151745237016) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 136351656640566) (lf 4362575901) (lf 4362575901)) (node (lf 14832853197) (lf 1130525563669954602) (lf 14832853197) (lf 14832853197)) (node (lf 3359035) (lf 15973417070) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 864776897476165660) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 136352327729216) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084331) (lf 7010429355525432049672) (lf 61030211084331) (lf 61030211084331)) (lf 3457387))) (node (node (node (lf 1597575) (lf 918834388870463542) (lf 1597575) (lf 1597575)) (node (lf 33538124898317) (lf 1035951066443415592) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040845519) (lf 14630600794) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 909828289194442764) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980775231620) (lf 15033171979) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 125355869110316) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 137998641971220) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 7969903251635556663322) (lf 3162383) (lf 3162383))) (node (node (lf 14295474325) (lf 14227767320) (lf 14295474325) (lf 14295474325)) (node (lf 864796144030826654) (lf 13690830906) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 1130534360165761072) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195205) (lf 14898937926) (lf 3195205) (lf 3195205))) (node (node (lf 14966841503) (lf 8043735265026314502172) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 8412697192288196706376) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584194605) (lf 93467615510536) (lf 7584194605) (lf 7584194605)) (lf 3408249))) (node (node (node (lf 13221568645) (lf 136348770959418) (lf 13221568645) (lf 13221568645)) (node (lf 15906218125) (lf 8855256905078282829868) (lf 15906218125) (lf 15906218125)) (node (lf 5704933395) (lf 15435907174) (lf 5704933395) (lf 5704933395)) (node (lf 136905708208312) (lf 6272640663966070390804) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1302667) (lf 16107044875) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 105565330604086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52233044189211) (lf 1130494776270176282) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195163) (lf 828759099868315690) (lf 3195163) (lf 3195163))) (node (node (lf 1261056275853246472) (lf 864776894657396764) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1597507) (lf 16107044922) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 138001863196740) (lf 7181459491) (lf 7181459491)) (lf 3342673)) (node (node (lf 1368227) (lf 136349911810076) (lf 1368227) (lf 1368227)) (node (lf 50032947060803) (lf 8265096220299510841420) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192058063) (lf 107761266884616) (lf 132507192058063) (lf 132507192058063)) (lf 9059893259))) (node (node (node (lf 22541666164741) (lf 1117002668079775816) (lf 22541666164741) (lf 22541666164741)) (node (lf 16040468655) (lf 864785693569187884) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726246480931749908) (lf 1130496974085505032) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105565) (lf 6272586621870053474326) (lf 2105565) (lf 2105565))) (node (node (lf 5436219409) (lf 7113867288) (lf 5436219409) (lf 5436219409)) (node (lf 16711688377) (lf 8486457137089800208438) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 138001058676774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162411) (lf 972874282441506864) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 8855392024062220468288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 958544) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 30239724216359) (lf 136347495383080) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 1026932872340865100) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 666609716033650700) (lf 141303419363505) (lf 141303419363505)) (lf 981870490002604060)))) (node (node (node (node (lf 286739) (lf 864785695783780396) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 1080976068271767592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 8855473099850629562452) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 7010528436916257636364) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 14228217940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607919) (lf 954857686116761644) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568621060246) (lf 137998105100300) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3547567) (lf 7231889373497756303386) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 12885426200) (lf 1220629) (lf 1220629)) (node (lf 35738356244511) (lf 105560230330426) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101304989) (lf 855780694075883568) (lf 15101304989) (lf 15101304989)) (node (lf 3522875) (lf 118760007204926) (lf 3522875) (lf 3522875))) (node (node (lf 4228112407) (lf 7527172387765978988572) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 8412634141893413404744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830516477995) (lf 675614715594063880) (lf 58830516477995) (lf 58830516477995)) (lf 3342703))) (node (node (node (lf 1335443) (lf 1026920779927552054) (lf 1335443) (lf 1335443)) (node (lf 11068532865974057410602) (lf 1080989262411497512) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 53331750395977) (lf 9150621011627589025888) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023655) (lf 972854491232124940) (lf 2023655) (lf 2023655))) (node (node (lf 385035) (lf 15301959780) (lf 385035) (lf 385035)) (node (lf 12282388643) (lf 1080958476085968940) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 1130488178931875862) (lf 15101272277) (lf 15101272277)) (node (lf 3293455) (lf 7453250308979743342630) (lf 3293455) (lf 3293455))) (node (node (lf 84022336846697872777953286) (lf 15033171992) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441187619047702576) (lf 14227767354) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 16845832272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260743) (lf 14898937936) (lf 3260743) (lf 3260743))) (node (node (lf 12953297041) (lf 8265123215508996046876) (lf 12953297041) (lf 12953297041)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177957) (lf 96766150443016) (lf 16175177957) (lf 16175177957)) (lf 3506553))) (node (node (node (lf 1220741) (lf 900825483422728203) (lf 1220741) (lf 1220741)) (node (lf 3288719399) (lf 1026915279751823404) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 136355548954736) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 828755799856988180) (lf 1007675) (lf 1007675))) (node (node (lf 1433735) (lf 774704900767711256) (lf 1433735) (lf 1433735)) (node (lf 105015777091735) (lf 8412616117599299239990) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 138001058578458) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 972878685991010346) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 1008892084880736284) (lf 50031738740763) (lf 50031738740763)) (node (lf 5570617411) (lf 8265042170506912530496) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 1130534361507938372) (lf 15504007363) (lf 15504007363)) (lf 3473749)) (node (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 8855392030659290234956) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317645164718) (lf 999873890375745544) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 94560952975371))) (node (node (node (lf 79791760533807327459983364) (lf 954875280517398604) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226791) (lf 7527172396562072010796) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 1130511267736879112) (lf 121510599237829) (lf 121510599237829)) (node (lf 17249018081) (lf 91269531746326) (lf 17249018081) (lf 17249018081))) (node (node (lf 1187977) (lf 900814488306286616) (lf 1187977) (lf 1187977)) (node (lf 33539064422427) (lf 8412697182392592056374) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321755) (lf 1130514568285077542) (lf 6510321755) (lf 6510321755)) (node (lf 3326251) (lf 130853695766576) (lf 3326251) (lf 3326251))) (node (node (lf 10478164998020038606868) (lf 8412535038512355262492) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111747289283) (lf 8412724209487914467392) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780391) (lf 1130534363252768862) (lf 65428391780391) (lf 65428391780391)) (lf 3514795)) (node (node (lf 88859811120685952419553286) (lf 981890277923356712) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947140) (lf 1035940071595622476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153054011731837104) (lf 7453160222693544607756) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1116978478823964700)))) (node (node (node (node (lf 1106053) (lf 94565113888779) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 1008922871206674472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 131955623329876) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 765688907835981836) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 1117012563684425818) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 119858310889516) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 1130534357749841932) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 93468823470106) (lf 3227913) (lf 3227913))) (node (node (lf 10182728842672787832836) (lf 1080973869248479256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11732417495893667069982) (lf 918844280247222330) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8265136760400524181660) (lf 138000521019440) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375425) (lf 972885277557784644) (lf 3375425) (lf 3375425))) (node (node (lf 1302679) (lf 9150485866255372320796) (lf 1302679) (lf 1302679)) (node (lf 98531217785703672605851654) (lf 9150503904843137646664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176132714901618730) (lf 693629114103578632) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3457393))) (node (node (node (lf 872488965) (lf 12214919222) (lf 872488965) (lf 872488965)) (node (lf 11068532865974057410572) (lf 1117024657037197352) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 101553901350691461298487368) (lf 131956428636256) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1693419988264583256) (lf 8781559983183671934988) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 647199) (lf 15435874315) (lf 647199) (lf 647199)) (node (lf 1515669) (lf 136350985551916) (lf 1515669) (lf 1515669)) (node (lf 16711950553) (lf 138001058545686) (lf 16711950553) (lf 16711950553)) (node (lf 3326229) (lf 12349390886) (lf 3326229) (lf 3326229))) (node (node (lf 12282159251) (lf 15435874328) (lf 12282159251) (lf 12282159251)) (node (lf 12953575609) (lf 15033172026) (lf 12953575609) (lf 12953575609)) (node (lf 17248821471) (lf 138004682702958) (lf 17248821471) (lf 17248821471)) (lf 3195211)) (node (node (lf 105563720745104) (lf 8412724189696705167388) (lf 105563720745104) (lf 105563720745104)) (node (lf 119310502109321) (lf 125357748158536) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 12349145096) (lf 15906676909) (lf 15906676909)) (lf 3375485))) (node (node (node (lf 73735) (lf 918844280247222283) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1116987273641410604) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 16845283398) (lf 14698569923) (lf 14698569923)) (node (lf 893021) (lf 7969849205141493235732) (lf 893021) (lf 893021))) (node (node (lf 1695919) (lf 981870486713761816) (lf 1695919) (lf 1695919)) (node (lf 135801968320663) (lf 7822338321638029361206) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584816600607743361050) (lf 1130514567479771162) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162407) (lf 118758665027626) (lf 3162407) (lf 3162407))) (node (node (lf 87421711769747) (lf 7084324429206577840156) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 9150485886046581620800) (lf 14161633475) (lf 14161633475)) (node (lf 59930162520133) (lf 138003608223814) (lf 59930162520133) (lf 59930162520133)) (lf 3359067)) (node (node (lf 15369347235) (lf 918834384642424872) (lf 15369347235) (lf 15369347235)) (node (lf 120410282221763) (lf 8412697194487219961932) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 972852292208951304) (lf 1974385) (lf 1974385)) (lf 112159514787864))) (node (node (node (lf 900799099506311300) (lf 1035940073810214988) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941189365801) (lf 8855337969871575646252) (lf 26941189365801) (lf 26941189365801)) (node (lf 990910679573217476) (lf 1130522262853320712) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17248821441) (lf 12349259798) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675923) (lf 1026915279751708696) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665770) (lf 8855446061760190873654) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321749) (lf 1130534359494672422) (lf 6510321749) (lf 6510321749)) (node (lf 3178801) (lf 12752191550) (lf 3178801) (lf 3178801))) (node (node (lf 10537361549) (lf 1026906483658801180) (lf 10537361549) (lf 10537361549)) (node (lf 125907840344261) (lf 1026926275271098432) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 6493884492663606050824) (lf 131407143526567) (lf 131407143526567)) (lf 3457381)) (node (node (lf 819750800901554310) (lf 1116998268757737512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 131955086458956) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 828747003226963980) (lf 974947) (lf 974947)) (lf 3892641803)))) (node (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 14227767336) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1035947768177016922) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 792710504929165324) (lf 958549) (lf 958549))) (node (node (lf 6346382602072256233604) (lf 14630871130) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8855301943827497320592) (lf 123156845821996) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865737) (lf 1130496974890811412) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 12349292570) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670547) (lf 13690830872) (lf 117108525670547) (lf 117108525670547)) (node (lf 864796144030826654) (lf 1035937872303685690) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321435) (lf 1130525564072607792) (lf 15101321435) (lf 15101321435)) (node (lf 3506497) (lf 999910174259494982) (lf 3506497) (lf 3506497))) (node (node (lf 12819095707) (lf 8265060165114212745244) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 8412670170690432434248) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 7969741112153366380552) (lf 7315742797) (lf 7315742797)) (lf 3424627))) (node (node (node (lf 4630683653) (lf 119856096297018) (lf 4630683653) (lf 4630683653)) (node (lf 15906218155) (lf 7084369473998944649260) (lf 15906218155) (lf 15906218155)) (node (lf 101553901350691461298454544) (lf 15301689444) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303956054201) (lf 6272568606372032331796) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187975) (lf 1106026) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 1116992771199549494) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 137998776270870) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277079) (lf 972868784883367974) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346069) (lf 16643981336) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526449) (lf 1080990361923141690) (lf 12953526449) (lf 12953526449)) (node (lf 1859683) (lf 138001460625470) (lf 1859683) (lf 1859683)) (lf 3457357)) (node (node (lf 123158188490896) (lf 1035913683316555804) (lf 123158188490896) (lf 123158188490896)) (node (lf 118760746287240) (lf 13422641224) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856929871) (lf 104462731952136) (lf 62129856929871) (lf 62129856929871)) (lf 3473789))) (node (node (node (lf 1122439) (lf 1026930672914726923) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 8043645201829859950636) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 1130484879457419272) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105595) (lf 9932685332) (lf 2105595) (lf 2105595))) (node (node (lf 3288473613) (lf 94560953106456) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 9150503894947532996662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 16845586458) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408169) (lf 7969849220534656024624) (lf 3408169) (lf 3408169))) (node (node (lf 8043492070650799079562) (lf 8412490002516081475612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 8486421113790339317824) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603345246266892356) (lf 1130525565817438282) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3211615)) (node (node (lf 15369347205) (lf 12214255656) (lf 15369347205) (lf 15369347205)) (node (lf 981897982156300426) (lf 8486511192379956658252) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1657386792662171728) (lf 130851011411976) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1105944))) (node (node (node (lf 352267) (lf 13690830859) (lf 352267) (lf 352267)) (node (lf 62126769446957) (lf 8412634126500250615852) (lf 62126769446957) (lf 62126769446957)) (node (lf 990910679573102740) (lf 1130484879725854732) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3195139) (lf 972859988790345750) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 918834384642424856) (lf 10403094675) (lf 10403094675)) (node (lf 4362575931) (lf 125356540198966) (lf 4362575931) (lf 4362575931)) (node (lf 6241820701) (lf 1130511270018580522) (lf 6241820701) (lf 6241820701)) (node (lf 3326257) (lf 13557497930) (lf 3326257) (lf 3326257))) (node (node (lf 10537312397) (lf 7379562406379015110684) (lf 10537312397) (lf 10537312397)) (node (lf 125907571875973) (lf 126456722931776) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857387704486) (lf 630578719991365640) (lf 130857387704486) (lf 130857387704486)) (lf 3457383)) (node (node (lf 26940786663433) (lf 1026930672914726952) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 119860995244116) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7969687071156861091852) (lf 811091) (lf 811091)) (lf 126453166161960))))))
set_option maxRecDepth 524288 in
private def p31537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184430281991fc60b74194507b99de41e62b88d50a0ef1ed434e4fed9fda0a1a83ac2bb1fe541ce663857119a941c60738cf09e9b180c32e8f4d0f3541be2ad90038c06400c3b8506d8096027a81ad0350db141ae6778c7320aa038c7c85069809a028a833c06100ea4196331804100860612831c41b083e354281dc7330d0f02ec34386b08d0b1b5c36e867d0d0a1a4c398903aa0c31a0c610c6ab01752cfe81b82530ca240e46658d011a0a319c20f85dd18422cfc0a7905f81761a9c355867d0d061a4c396903ba07601c282ec7a30e59416e02d805d19d9416603f82530ca2416420a85dd188a308459f820d050e1bdc33e86a70dae02ec82a814f198d41666788d5320aa107c36e86850e620e6a82bcffb1a6541560e181eca0a73f3c1359051805e0872816c26b04393fc620f8d16991702147f84289851240847fe902d191633ea826c6bd025d343607a80fb200e332a645cd0d11ce0a248169021209a322a827c06d000604ba37ec6fd0175410e821841518e94136111904b8cc2197c2f78d2f0bba2ad2686d02d1a1941260218072a05b09bc03182cd1fb50a261378063038e40b40cc8288a04b409405d50478f461af2822c06300e5410635e90358f461aaa812c6ad1f0604ba144c26f01d6012c041902500c6239c192832901b20cac16a902b206a087c81c90411a1a094c206806300e632dc02c904501c602ec353867d0dee0a242ee8d2ea08b0164206904384a640dc63a80bb0bba1bf635782890d0a1bf2820ccb70312333a81fd03d19ba0644657503d83120634660503b800e0e5a81cc07d00fe332a81bc0e701c631d281ac6111fd20ae2819cccb031232ca7f4c08302fe3fa2818c7b30d7140be03680bb1fd73fac349502d859a07da814c78b0d95409e10689e8a04b073c10e501b866a0b34190500585760cac1424d37849e016c05d8fef0d560cac34183210db20aec0f548e7833240a415d902511ce090c693902718fa038c02b823d1a16093480d9005064a06dc137817f19ee32b40ff8ff300721b5c33e869300da34dc09e82cf198940ae0bb900ca05340141905027a04a012c02f901b00e50a161428f8f03d540964739023a01e4086330901f84924076043826b2031406e4738661017a03040618325052203ac12490198392087280bc7b30e514056208805d031a404e05d86ab0d061cb41ca50118f6a1aa2807c19904ca0cec19248e791ce34da806c651201702140b0500981820a62803c19f1f9d3fe607e813a9fcb04bc03686b90f661a4a473cfe3019e239a7f1cff905c2325e0cc832491cf3fe41668cf7059e33147f18ffd1a16030c1328d270446325c15b804b195a01cc63e813d03fe238410688e69fc706648038d3705c23f9419489d501863f8a803c199064a275406180cf1fc709bc1328cf71fc6349a802c3371a6d400e3e2879a9ffb021c7fe4f7981123de23c1c7bb0f054006167813a9fff1b7405d86850d5d3fc63288ff09ffb09ac10c4ffb859e3fe619b83209fef006c01781e29feb02147f840b3816a02cc7f9c1c303d53fc608281649fdf0a147f6c0bb0dee3fae3d986a69fd3012404f4fe7883a356a7f2c0cd019e0ca27f1c1ff18fa01140394fe181823f7e06183289fbb018c1378fdb838e07da7ecc2e30c853f5e031826f1fab071c0fc47978bc21a2e34587969fa3198c3078fd09fa703bc0394fd186f611da7e7c651064702140b243218646034c1904fcd84e6175406a83248e0b0dd428884768d1f1a3c38241d3896619120e8c1d103a6186231dc4650ea218ec346c68d0f5d3f2e27d852c8e2f1c5c1984fc9812a102a7e3c14d02dd3ea67d487069f8b0aa415c4fc38c5a0b8c3224fc18c5a19c417286449f7f19b43204fbd9ef600d2348c6910e2d3eee1418aa29f7311242598fb49f6f11242898fb5824e11e27d9c7c50e011a26344871a9f63141c335479f8f3e180a7d7c6d30e9b1eac3a647578eae1f14367410982121862361c68d0d853eb602781e29f571f143ab4fa98f8a1e927d3c0f305313e9614b828f01b13e8e01780310aa53e863068f4e9f3f19743de86890eea156a7cec269042d3e6e25e866f0c813e663d487ab0ed13e5e2b2866908ed3e5600d803107153e4e02f80f100e53e461438f8f8dae1ecc37b4f8d818203142934f8b818a3e2606a81b89f0f0e9c6e84f8580be03bc03a4f838f161afa7c0c0cb01a200d27bfc61d0abe3df632e87750f561ef27bdc1cb039a18627bcc42307c53dde0778197036d3dd621380d89ee714342034f718c0e184c2474f6f81de065c0dc4f6d81de3dae02f80729ed303bc02f83b700e91d763d9875c9ecf03f409541bf8a1a102a0ddc1bf018206ea7b2c5b90cd53d8e02f80f100ed3d863948f5f8f661d0a249c4930c1212327aecc73099a31e27adc19b036e06e433b85330cd53d6622984551ea93d5e32e832f0f721eec38c4f5583c2076401a4f538c4a12a431d4f518c1e3d3e28a866a89a3134432e87571e9b1f143db4f4b8c9a167c1e485929e93186c31c855b1e8f1e9c3b9c7bb0ee53d16117865d0de61e643df4f438c1e3d062dc8f3f8a1a19aa79ec6170c1206740cf82da9e77193427983c909ad3ce630d86250c753cde183830914d1258e4c4830512c53cd6226844f00690bde32782a7061a0bfc17b4f3383d2080231bc61b0c6d) (ReplayFast.packedGroup 6 0x43b667c90eb810e4062874c2670ba9439e8738ce0a1b7072486d50e785e6342a11dc08304760862872c2670bd1438e3598116a1c333e41798d12a1bf021c85850dd81da0a6286dc0872191436602b80dd21b1328e09e8ca2a1b3023c03786970d3d435e07d812ea1ab0bcc10750cf81e6433a7edc0631fb5434e0cf90d184ca0c92867c1951f9e008c0178c8b010a1844302900f05be098c0fc80d90e960a82866c07f041d432e10086e30f591d2e2e3865f0cc217a2370c3050d1309ec19941618d0e322c0428a350e021944308860d0cc22d140ca81611f9e40ac0ba802f00360ae466182e3170224ec62682ff00d62efc3448ab103c609ec19987190f761d2c2b2861b0ca2309c1ad837b182a110c27884a308c51a265a282ff0c221814330902305be0794858824904ea080419986890dc14326130821c8e131eec38446eb8f161baa863c05f00863f4a860c7470d4b1c5435246a38dda1d8c3514c9b81da090c14c46878d0e430464d506d810603b4121906ca18b403c6664687999e1a1c861cc63217f01147b64687a17e1c0451a8687127532be3d4871a8d0f015c0878663027a01ac0348143195e336c167819705a23344663825b03fe333407981bd036e14d40c28cdd19b2020c121804b0326104c15182990146175c13083e5087640e43438746a17f043c6618700a163073c134821c9987184417082b898ff098c0fb48bf8c721c5e32e87a70f761ee2371c7990dc51c0658190bf0e2e22fc85690b10cc21c0464d8c8b032a3f3c8158c99005e31fc15f8ca3193a0cfc0fb82691942430c64f47018e2e230c45f90ad216219443808c8b032a3f3c8158161005e006c0d780731276330c19f8c6b027a32da661ccc30cc204f415f8c5d18d231940fb826918ce430e124822315611c0685f86630c1e1c0460a90c308f11c0638b8b45215a42c485f8ccf12760cfc6668c51054e22fc51a86630226270c1738185036631340258c350c4a3d4c84787a518c61f140ff813d0e020b1a861c93b217e28d4331860f08fa12c45df806b00a63db46314feb81763fac03750bf8ca2430404290bea1830adc667504981820334824463b8c36110c25184f10c751a3634687509fb7098c7ed50bd9f3214b2859c3350641412e308904aa0a7414c67247598f761d6238bd0bd1702230c859893b21820cdc85c8ca50e2e04f40228c6ca183430419b8cd0a183194485fc0ff02ea058a859c611216634a285ec32b0642350a38bc13d1eda31b2383c7070f8a1c5a3d4c7ab0f5142ee35780baa17333446458cb8996f32dc85bcc8b199d42d63dd874aa1670ae48038ccea15b0cac8568b44968717745a150b1a15a2c3a857c335199d42b6581830d17011a4619786910e0d429e04290a6a157072410d50a9833e0ca2853c21b043200bc0698fcea14b06548154c8b833a322a850c0850ca24282851c0850ca200dc01c8c8d194a428607f817b02c5427e0758fe88d671acc3da8694a097401c15c50019996163466b4187a002239c0c38275209540060c3827504e6427c4ea8ce703fe40046354f5d9eba318a84fc27303320ca416a82750c0a183c84ec4950cbe19842138ffaa12709341278ce29a6f109c2934d0d80b2341c68681910269061e13a81871a6e414a843c1a3059e0ca2803c0ff200d4006022805f0cbe198403980c51ff717cc2e84f9180c2068c8004187830e34de1398fe28d0317342ea85d7081a1bf233ec273049e016c0e18d37081a17542e885670bae3e4482a41878d02061c33e805f1ff63f3c819c01b1fa53fee0c38f6d20ca0cdc07781b68cfb2ac434080ad0156239c7fe8ffb1fc6032406b90872066319c0ff867ca10f163484381ff13a9421e0c3865118c231cc0c483e318c600c47e7468184ea1a02808c0bb20221ba2813c1c31a6e409c51a4681a0a61a044734683810e09ac10c821d043e070469b4681a10e06647f18337018606dc3408415083e354a340c33706420aec7f1826b01ae032402d82530ca21a041f190370062401c81c80bb0d561a0c36c909303fe319c638909b838615c40f8509380b63fcc0f785711a011a0619b832105763f8c135805b04a61a046398d0301c607fc03f80bb206b40d47f950838f461b62340c33706420aec7f1826b03323fec12980810d0240ac81b909303fe318463180fb0df11a06040805b04a6425405d86a90d561a0434186e90d7a1b6484d8cb31a1a420c0ba9098a137020402d825303863fcc2c681ff0422088c62e50999966327c6339097827a04ba84ac0e301be3172849d03900b602ec35586830db23fcc6598d0d2106340a843c05f03320cdc07781b700e6419400d8fce8d2f1e8c34b507f80b607fc83f50539ff60a24829907111ce198432f86511962421c0c38189198e3f8c0428fcf2056035c1358031204232142f78cf119c60f8c11185dd19de1634557505380f201f403f8cc719c6067c8295087851232c484388e7211a094c19b832105761be2848c58d19dd423e0748072a11b105467846f980b21be2843c0f501f6421a845c0e7017542263e28706a10f401c663508581aa0ca2841c08120661be605d86ab0d061af409a467d9ffa067c7e780ff193e40340b3805b04a60cdc8158321190e0aec01e808f0d361a7433e86810dae1be40f782870b7a2ac2840c0431f0941fe01c806ca0fb)) (q (ReplayFast.packedGroup 6 0x34b419a8d18804319447f38021011210941ef83e31aae0f941a383511a9a00ec1d28d6500fa015c07284110426092c133827104e6347c6798d4103fe062c34b4213882203942e885d50bae159c21d8f6122cd00867f38d5f0992133c62d802100fa015c3248d6501ca103c10980d70496099c138827304da347c6798d411a0e07fc0e1818b1ffe02ec2b386a90d56172c3da87a30bae1ba436c8fed042a3fcc11282210b1e441a109cfe71aca03948908057042617442eb90eb1a0e459405a818b207a35041948325201e0aec16a832b1a3e33cc7c7c1ff05163e3c7f951658baa159c7f38d5f22ea35048b28d5722ab103c02b834d22a945d62ea8567081e039403e805704ae02ec35486ab0f6a1e8c36386e90e5a448c6ab916780ae45561d4839684273f9c6af8d65019603146ab91551a824064683821322ce40f28b9cff30dae1a14894c7b30ace1bdc89485cc8427448419283a91fce357c1a6840f01ca008403e805722ca0e5c2b385cd0bae084c1268d1f22d70cd46994213881e02ec35386a90f661ed43a186e9042545966af840f01ca01f402b872d0f461aac05d824d201e347a8aacfe71aae0ea41a680c50196103c072802100fa015c0c590191a0e095c05d86a70d521aac3d987b50f461d0c374872d072e159c2e685d7042710ec1f283c907ce0fa41098d4d192a41a610f90689a2b015c20e90611a2943fe07180dd1911345602b872d0db20e5c1d28ceb1a2a070c0ff81ec9fcf3f9c139824b01ae0324266865121fe34ec69e8d3f22830f8c1a39156a1ff3f9c13882670496035c06484c7099613340c6802100fa015c32890ff22820f7c1f183e5068e0d448aa85670b96175c8b18cf11a36354c6a481ff01c6107401d83a50d2f1a5c05d5163831a01f402b80e50826455c05d8d470d4e0ebc3d9915f8e8610ea8aac18d00fa45546788d1b1aa635240ff80e3083a456e1d2905ea2ab063403e805701ca104c8ab8ced1a2e070c0ff8ffea283015c3248c591aba346467780e50826070c0ff80bb1ffe1a9c35486ab0ace1ecc3da87a30b961bdc37486d90bae0a1c10a81eb0b4208842a29106a1ff3f9c13680cf22a93f9e89086630ca2197c33090ff0ba23f9c04483df22820f8a88dc3a51a913f9e87f85d11fce133469e900f223543fe7f384cd084a457c87f4fe7a242198c328865f0cc23f9c044842507be0f8c2e89141804e0d448ba80d89fcf456c12b916b099a0634010807d00ae45046ae80fb01ca104c05d86a90d561ed43d186c70dd21cb40a891731aba104c06580d1018a35441d48fe722ca083a8adc4cd0ca2456c8b18089084a009c1f1516b80c2008489086630ca2197c330916304ae45ac044842507be0f8c06c85d106a245d68b0840aa2d713340c6807d00ae3574072841301761aac3d1872d22d645ce2ea85671aa245c6209916f80ae45b61d4839aa2d701f42668d5d01ca063402b841301761aac3d1872d0d521ed437486c700c2032c0628d5107523f9c107916502a245a600883949fcf015c0e0801303860e5c7f38ceea2cb059c3318661043e459404f80a5009a10028b2c6630cc2101c648808d164d458e266915b22ba45568aa8d00a2b743ac68140218042456c13991651a81456e8b28d411fc634ca894c5d70515405601380d88043008403e86512252022421283e3068e456c12582731a7e405469d515b8cc244a40448651084a0f7c33183e306a2102c0139162a25300842668d3d04e63f8c6964021899a1944179915b004a008401380cf01a208748945167a10e34ca8b2c2f322a2341a8b1d1210cbe174406c916181da17ca8afcd3d04e6421c696515b85e6456c8a88d00a2bb021c136821d0066194421283e2a2b70bcc8aa515984da34128aac4cd2242198c328866122a6022421283df07c600cc1a38351081645548ab8d0504da08728abc07d202b03941d49014a2ab092c12880d9043a03b467c51539a064546043826d20311a5e355869700e1453e86f8d04a29b10546a9514ba03633ea8a4c651228f0bcc59951458d6202ea8a1c2f32249450666084cd197944fe2078d6ca27b43bc67e82591a8944ee15d8318a27311cc261513787ca0f7a89ac13d02610c4e0fe829905760cac189513382c244c68008ce0a25f16341e850ef84ae43ba896c2bb03ed44ae20f84111ad944a61f18d02a24f406c69951258b1a2d12891c25705e6004400981550796085282fc05720bd4486302860f032e066c24a504d8f46413288fc27d04fe27e288ed0631ab6105c6b0511b8cbe19842f951198d4e02ea88bd0f104a233f288ad0391996070c7ff5113875210fa888d11104ba097c674511199ee096c6a2510fa032342a886d0db1a09442e3288d03099a308a827c571209d44262b88cf0a20f0b0415e8f4c9fff3ffc0f651058baa18343028580a207049c23e479d8f761e74301510183860bcc10f820ea1ff146487d50d78ca2435c1868b32a1fb19445b650fb8c0a183c24a46fb8d2e1bea87cc30d121143de2b385d4a1eb436c68550f399363332878c257049a344a850c037007232148508c9ca1df097c685504f874a0e5a7f3c56703f13f9602b8fe70ec61b740f5800f000a3f927f3c0570d321b04827442188423f9a86bc65115e142a613290a8a08f03ec0c4807f05e60afc0a890d7208e1b22376c7630dd9) (ReplayFast.packedGroup 6 0xdc883808f078e052c00a422580420c5c2c78d15044a03947f38d3e844b0c5c01082250b1e34542e282590842063403e805701761a9c35586af0f661e8c3b187430e5a1e3417a82891a2634ec69f84cb8bba131c2e142f58042108403e818d062e08942c78d150b8a096402b80bb0d561e8c39686a70f661d0c17a85d9168a2714263c08900ae19441d4916f0b7a315217ac07d031a096426384cb05ea0bbc2b485d99a7e15b680d8d2e8ad3271402b80bb0d4e1ecc3a186ab0f461cb404486510752456c2b685690bb2315621d83e5072a0d1c1f045d98c0a192432f85bd0bb22efc7a6861b0c3e31546268c15203612fc322515b80ae413e05d86ab0f461cb48b74d15831a01f41798d1513d201a44844d1584ae108402b80bb0d561ab43d1878b0e5a1c4468a915b062a458c32f86610bde413c68d5163968a108402b865f0cc217bc5a385bd0bba45b468b515b8842095c02b80bb0d5a1e2c388865f0cc2349c2f78315209f2d1c14189e89a2b108402b80bb0d5a1e2c388831905763f6a629c0c50541163e18b82250042163c6298d1501c6039469f82651a3534560108225062e163c62985c50112194406b83e306a20d1c1258421031a01f402b80bb0d561e8c396904f04ca456c68a857122f1413e01085c500ae34ec674904f1a71314e044865101ae0f8c1a8834707be0f9412586050c1a1614210818d00fa015c1798c53017603946a98d6d202b44245a04c53849618143068585031a1ab43c5871118a60c645a08b450b7a458c4f481e919e1314e356878b0e221814306858518a633da2c7c58f202a450607180e51a7e403c68d5015862e00842c785c504b210840c6807d00ae02ec35587a30db245048ad9015084201f40c685c504b2015c05d86ab0f461cb48bd857122e145ee6749179a0a6339a8adcd3b19da409c68b51418042108403e818d062e163c2e2825900ae02ec35587a30db245048ad51778ae2403c674514180fa063412c8057017645048ab51759a760c948b2c3351a55456e80a8d52a28345044e25157a24234366748d0d0649450635587a30e5a15c48b7510f85760ca280ac2592242015c6788d3f038615c419482bb03e127168078d3a8b1f008430282250c1a161418b818d00fa0bcc12b90151682163c07289c48b1f2d14302860d0b0a2d042de8b470cbe19842f7842100ae02ec35386ad0f661e2c3a1871106320c5419586511092022489086630cc2163c1ef83e301b241861a880ed0815163e302860d0b0a2d0421080c50b1e15c48308cf08b1f163c6765061968a16f489083a9087e14a40de5015a02a03946b6501599ee095c302860d0b0a108402b80bb0d5a1e2c3888c529a8b40541f14c5396820c642c7c1e913d10c5e01083170b1e437c7f38cfc8b1f008418b85c5044a0224210818d00fa19442c78c5301ae092c135826107c634ec6748d1306a215c407181ff22b634e2629c58f18a60892686c33519cd314e0449018938b33c42b88d528b8b239c6a2458f862e0084210818d00fa015c6858ce319fa09742c7869720c217122c7c0211a16338c12e8d01044a022432880d707c60d1c2c745c58d7a448419482bb1a1a32cc8438cfa862f08940448651062e035c12583e3068e271486f85c4938b08940448651062e035c1f180330496314c130821b138a038c0728d1a938b00843028651044a18342c2808907c60d441ef8421031a01f402b80bb0d4e1ecc3498d4f0cc6197c330840b0bde02744e2814d168a2d042de8b469a9f015c67b8d5b1a4e353c0ff803b074a01c2629c2250112194418b80d707c60d1c12585c59a02163e8ab8d04862f089401086970b8a437c68090df21de022426584cd0ca2341418b80c522810c5e86f8d05084201f40c6805721de02ec356878b0e22342c32f8661062e1e842f7858f19f11e8686f90ef062a0cac32f86610bd20a8218bd0df1a0a0ea4210807d031a015c87780bb0d5a1e2c38886ab0f461cb435387b30e86342c62986490cbe1984178916f0ace15a42b686030f421e643c383170bde33e42ee8c4b0876167c2ca431780c6022432881fd03f20aec019831707c20cac1f282a10bae10ea34bc0e301ba03946828d1b0476324a2e2c021044a02242e290190d2d441e01b8092938b27144e185bd13811a5e010842100fa0634185911100ae02ec35587a30e5a3404671857122de34122e2c089221d071605d86af0ec61e3435587a30db23ffc0f785c5038a0b042ed8f4c8b170cfc69642258042133426384cb0842063403e8d5d01ca08942c58d030d2e34f4137826519de3464813c1ff204d1a5e2668d5d1ac2197c33082f3220e098c34b5107899a3584179860d0c0a16146a6d07b1681162e210807d031a35740728057049602ec35787630f1a03246b08c590c92197c330826b2162098469e8cef0bde34642ee81ff0b862d1c2e28fed05e20bb42b7856b0b423d32112c4cd1aba03940108d61098e132c210818d00fa448402b822521d6340c12c80bb0d521aac35687b50f461e2c37486d90e22162c0318d4d1a7a3f9e80782889a9b35746b0865f0cc20bcc42680d901e61a5e2f78d190b1f17745a3458b84b24484677858b1a7a0ca419282bb0425162e67781c304b231640c6807d0c920bcc1078215062a0c642d083050b16441a112c0210851084e02b8ff303fe))) (q (q (ReplayFast.packedGroup 6 0x1e8206dc22101ca354c010822101ba0394649808301c6346c19682f301b6448403286510c1a181418b8527099e0bb41128d6d0b0a0f7c67883fb0a6a15c46a583bb163d133e031826301b10c5e0108423062d08961768d5d1ada1634112432d992608ec68243178442039406e80e3004233ac6ae8d1b192608ec8a18d04844b1834302831719e1088601091210ca20cb412b82f3044a108c29384cf18b208842b48d530dcf197c33084151a2a356a110c0890ca2008421183e306a2351c62b834707be0f9403e864919da316c1768d171aa607fc0e1803b00ae0ebc03886930d2a1ecc3da86d70dce1c9c0f68215041e0d941b385450b4208842788f9e98b3133c3288021224208942118527065a197c330841f082235b462c82710ad23fea62cc0890ca2108c1f18351068e00c401382ed18b1352e1d583a51a95316612b807d2242015c6788d1b1a92070c0ff803b074a01c434987b30cf61b5c00a8ff301f60aec09d8cbe899f19440109121044a108c293852901120f8c1a8834707be0f941968257031601f402b80bb0d4e1aac3d987a30e861cb42678d471aa60ebc21c4569811219441f18351004e0f7c330826301b203b40df44cf80ae1e8488d8394844b08942678d51044a133c2b44225844a35622c7c0570ace3ffc0ff8d22838b062c03e81c4869f109c6ad4225865a095c03e818b00ae02ec35587a30e5a1aa43da82f3004214643248225228631642c3834f0729161e1d48d5c869f1ba4363807d0022004c1a78151042a083c27a83090b0e1342112c0210cbe19841128d4f0b1e35842138d1584e23fea2c7c32d04ae01f40c5805701761aac3d1872d0d521ed437486c722463454138858f0729353e112832d05e6353c6778d1903fe27a26a7c32d04ae01f40c5805701761aac3d1872d0d521ed437486c70042448432891230f4233ac2938395075614d46b14225865a095c03e818b00ae02ec35387b30e8600848908651044a098c68a8d61084e174429385d71aba14a48894d15865a095c03e818b00ae02ec35587a30e5a1aa43da86e90d8e008489187a11a290896010860d0c0a353c6b084270449353e196825700fa062c02b80bb0d561e8c39686a90f6a1ba4363802122461e8468a82671ad9345602b8ceb073a159c2ea8d6c99d7109c6b647a180ae3152196c18b004201f419687a1138a45748958c5ba29a356a4e2cd01082234123d0c651084602241f18351068e009c019830b00ae1e84858915d043a444413080bb0d4e1aac3d987a30d261cb46a78c5b138a33b262dc057072a0e741d2857119d51e8632891210846149c294808907c60d441a383df07ca340467f8c5b074a1ca43d9874308723412196c32d20c60cb412f818b00fa015c05d86ab0f461cb43d090df1a06340464ac34d21be316e02b8d0518ab0ea41ca47a1865a162486d87a1031601f4676825f00ae02ec87580cf138b021c35587a30db21a9c3d986f704be448402b8d1703fe271410f821b005e07040f582bb057e04ec65d49c584be0a1c2ee8d528f43097c03e818b00ae02ec35587a30db21cb434b8cef20f634640ff81ed00260e7234bc07d00ae02ec35587a30e5a0d3434b8395075233c234bc34d00ae02ec35587a30e5a15c41ce45db81e603622c4c25f00fa062c02b80bb0d561e8c3968d0319c634042b891551a090cb6010832d1ac244fc685808721620c2c888818b00fa015c05d86ab0f461cb46ad834d0b12163e1d48d6c8b13015c1ca432d865a15ae86f8d08865b0c54264856b065915be15f8fe48ad7133c6a88569881e354a267c41708223572264c25104b63392196c315084e062c03e805701761aac3d1872d0db20cb468083c704da43da1e3c05719da340468b808704da08740ff81c103d90cb6213805722a60d341ce83950ace0ea48ac85d4862b109c176c60d0c0a089613385810ba9071607d814b857e1be2010c021044a052c6ab832d099207146a082ed20ae40f2176cd6f062a096420f807d00ae070c1768571078e3ffa0e2c4c900fa062c17981c4899303946b241c59ade071468f8d650843197c33085dd0bde2d1a0e2c1c51ade355c20f825900ae02ec35587a30e5a108403186ad0f161c441318d650992459c2b3913b03f9132613180890ca20d1c1f180c50f4110866b78d57083e015c679857107350cb601082251ade052c6ab841f011201f468390b119e609742b88421203a35040c5832c8843089468380e30d2e098468f432d811242c467981c51aae0cb482f83c783fe347a0e2c1c51aad0cb60448261203107161d48d64829700841128d6f1abe052c07180dd1a3e32548078d410476071218bc58505e315c459e423b84c208ea0a5c021044a35bc6af814b1a824074683858d05e20c56679912705110bc611282ed1a3e07fc51a42eda24209948b58324829700841128d6f0296437c0e2d1431a0d052e01082251ade106c03e818b00ae097c05d86a90f6a1ba4679814b1a0e163417981c30429052e1128cf3004235bc20d807d0316015c12f80bb0d5a1e2c38884c9099e316c324814b1a3e07fc18b85db038a0c6418a8b4505820af419685891e9907162ed807d0316097c17882ed038a15bc2b58f4c862f021c12f8fed05eb087c855414b810e1aa43da867f0d4e1ecc34d822500fa015c130823b0432087464a821f0382) (ReplayFast.packedGroup 6 0x54c03e8057084e108c88880bb0d561e8c396800719da1e84677400780fa062c02b80bb0d521ed439b86e90d4e1ecc34d842301ae032c010858907520d3c6a88b3f079e0f342c6800718b1162603e818b00ae02ec35487b50e6e1ba43638427084600842c48d51167e1ccc1e6458980fa062c02b80bb0d561e8c39686a90f6a1b1c010858905e635368b481548b1343d486d85889a93104c6ab4d4780d624a2352c05701761a9c3d9869300e200147ff415382a61a9469d4d43a25e0f3467e83e904763232352c1530d49345619f81b68d4b00843288b3305e61a9262ccd0104760864647821f01252cfe12d80c5019601f41f283e707d2351c647823b009a340488080a28e67062c03e91230d4b436c680415380421944306860502a60bb42c286a519d208842e246a582a60bb488883a9082201f402b818b01761aac3d1872d08530e541cd8347069a343483d8d6082a7054c6a144218b0a08862b88c2282a7104403e805703160884888842901761aac3d1872d0d521ed436386a70f661d0c0c580c501960ea4208802100fa448402b8651072a0d1c00883e102a60f940b384390a5206e2110c4250316035c06583a9082201f402b82210176095c12d915319c60d3411d8219072a321410f873307d21a94883422180ae1aa435587b50f461b1c396839501b7062c010807d00220d340aa82f322a5008606d9141044200846a942218042088406d842118b234541448b3e9a2b403c59f4c59a242197c33082710ba234ec19291650be5108601080db0842171459f900f0cbe19842f78ced1a2e07fc2ee8a38967f008406d8d3a8dff02ec2c3d0410261108606d822105da008469d83178cbe198412ec2731ff5008611080db04ba008418b8399051234fa1ecc00707290e6632f86611a290c5e010825d0442036c03e80570732171420f831704a61cb43d186ab0176053c302860d0b0a40521ccc02104ba19441108c59167e105c1cc83a50b0e02241f183511a910e66110825d0042036c1ec8c592242015c2e885d50bae159c69f8cf11a36108419281ff07320cac37f4c5999e2093c68d4b3f80420974890822101b6015c69f8273064a17442ea832b0bae159c2108cf11a360e740ff86ff8e660a2c38a86fe88430d1c1a68d0d1ab90f661398d3e80430974328802122420884293852901b601f402b841107520f6486f86970b8a0a2467e8d1304b2177421f87470e2a1ac405d814f08411a5e1388c5887b30ea4208825d0ca2008489082210a4e14a406d807d00ae2c7c2e282530d2e053c05d8b3f07b11a5e302860d0b0a1a5a58fc3a90822015c62c824b04e609b467e8ce91a26070c0ff85d9072a0d1c1a68d0d1a79176639487310f661d8c3a186dd087e07b42eb85670b95097606d825d163e1762696c2d506512c7e12e91210ca2008411085270ad2036c58f80db00ae088401086512242149c294825d04c60ea462c85c5082201f41a683950e521cb43d987a30e861aac21c83e9079234b405d814f108634be07984ce9a5b437c12c8c87118603b42674c59882217442ea85d70ace316212ec0db04ba403c69f4317883e015c18b8347069a343483d8587073534363288c5b81120f8a18bc41f00ae44241ce425d81b6088417685c522ee015c11080210ca24484293852901b60bb42e283a9062e0f6420f86050c1a161403e825d168131661cd8f61087d0f6620f86510d4e1aac3d987a30e861cb421c839507360f941a383d920f50c5e1d480db04420bb42e2841f0ca2008489085270a5201f402b834d072a1ca439687b30f461d0c355843907922d1412ec14f0176092c12e91568443036c010865f0cc2109c2e282211a76354c18b8d170bde0a242ee8ced03fe28e218bd12101ae036c8ba822181b6008421385c50c1a18141108d3f062e346c1448cf10b0a15c4519c1ff14650c5e89080d701b6088469f8325066a34ba110c0db0042109c2e284230cbe198411083170bde31641448d3d1a2616342ee8c4a98b30084213865f0cc20c5c2f780db0b8a088412c83a90846103403e814900ae1834302858518ae163459f80bb029e2d1262bc0571a3233bc83d81ff20b12cfe35587a30e5a1e861d480570e4d0c5e06d802108460c5c3d08d3d203634b23d0c7a101b6008421385c5224a08823d0c0210846036c3d08b1fa01e34f23d0c40d00fa036c01084270b8a088412c8057029e02ec35587a30e5a0ea4393c34d07290c5e06d80210442108c06b9121062e1c9c69e8325066a34b2393c021084e1814306858501b6171406b91210b1a2cf42b88d0c862f036c01084270b8a088412c8423081a035c03e912100ae053c05d86ab0f461cb436c9157038615c48aa81f1221e34f2110c021084e036c110831721be0a2467e43178042109c32f8661044217bc1d480db0b8a108c20680d70196052430686050b0a089410c821f062e053c34bcb410ae21084672431784a601f402b86971a3233bc0ff85dd1fd9094e129825d19c9089602b806519f2338c0ff8571167d088606d822121be452c67e422181b6008421385c50846183430285850442353411283170476403c67e42258cc6198404583e9080e2c9a110c0db081a035c03e9121029a08941108317047633f4192833519f50c5e86d8c86844b008421190db1a05088601b834d07d2024434f87a30e5a)) (q (ReplayFast.packedGroup 6 0x1f402b80cb01ae109c2108ced1a76096c0ff80bb0d4e1aac3d987a30dee1b6411285670b9a175c7f6828b043e435c10c82bb1fe63402112cced00ae41541e34153800e345a06dc0070042194430686050cbe198406d85ef02a60a24473858503d608846724153800e197c33080db0bde008411290df0f42054c0c581eb0b89054e06d822521be44f401080070cbe19842f787a102a60ea403e80570ca202ec35386a90f661ed43a1873704a6171467e85dd0b12225421d91371a79094e06d822521be44f403e805701761aa43da86e90d8e1a9c3d986930042001c32f86610bde1e841d4825305e62cc2129c65107a10896003865f0cc2036c2f78153004201f402b9111041202ec0c585c503d6344a104c6ab0f461cb41e741eb8bba094a06dc153000e197c330825d000e054c1cc91210ca2036c0c584210a4e14a458f40db8752001c03e805701b643c405d86a70d521aac3d987b50f461a4c36386e90e5a07ac10482f319d207fc1ec80708413001c32f86610be62cc20f5c07d00ae001c87880bb0d561e8c39686a90f6a1b1c104802121c2353206dc007044a036c264824f19d1036e1128153075201f402b80bb03d6457413690f701b507ae03e805701761aac3d186d90d521ed436386a70f661bdc349802119c633f40ff86a500e2159c00180050b9605540f585d7061a0a2a112c0071a2633e48ae826d18b1054e00380210ca2197c330815321be089414485ef0f420e6c0c584210b8a33f421185dd1a7a1634612439b8042001c0a990df044a0a2432f86610bde1e8489e83a900fa015c32880bb0d4e1aa43d987b50d261b1c374872716620bcc1cd85c49663008403e80570ca205545988003001e01c413e820e8f4319448708b328e4f197c33085ef0ca233e41e8cd0b07371774614422582a6035c8908427044a1084696903c844b109c0a980d722421814307822506520b5424a4225884a035c003807d00ae197c330822521e21e82112c42502a6437c06b800700fa015c32f866119fa33e412887a082a70ea400380210292194430686050cbe19840a985ef0b0a08940c5818d0b8a094c2ee8ce51a3e32542b88423183e163462b42538ca230a2112c00702a6094c06b807d2242015c05d82250d561e8c36c839b0652239c15d909b22f10e6e0a9822507520824003825300420e6c1e8914919d10f4603e805701761aa43da86c70d4e1ecc3498021029207fc35280710ae2000c2e290e702a90e6e8a48d1284a7444412988e6844b001c06b80cb02920ea40a990190c0a18342c2865f0cc217bc1128d0a82a7035c1d480072242015c2138153016a06342108cf31a3e0c9419481ff06560aec10991731a0d084e06b80cb043a08640e0821f0509054e0038c8f0412054c849825519c9054e647912101ae054c19482bb064a0cac21283a9000e01f402b80bb0d561e8c39686d90e4e0e6c1098cee873701f402b80bb0d561e8c39686a90f6a1cdc010834d22aa0f442b38681041a0e6a393c0570e4e3462647c0d72242054c192832b01960ea4003807d2032323a64ac0d721d9323e02b8cf919c6093c0ff80bb0d4a44a4353456985e6278a0a9c0d701960ea42b4901902a53166003807d00ae197c33084c90f4302ec06d85670be617322b4c425018a035c06583a9000e01f402b90f101761a9c06d87b30ace1d0c2e685d7087608ec1f28ce91a7a344c1f483e703fe3fb464690691a71054e06280d7000e01f402b8cf919fa338c12881ff01761a9435385670f66173434986f70bae01c414380370072087c6438fe9193d001e890800702a615b46a9856d081a105c20e86511aca35742b485268adb10343288411081e352429385691aa1054e0a980070ada1e8259fc4271ac91e860a98d3f004219448a38153229e001a39cc4b517551a5e1d4912100ae194429385290d2d1c461f4887082a7001c131815300c60084890865101e6227c06c4153a01e054a2c4c34d225d0e6e3288b328627062c69d415382a634ec00390df02a60084328858882a7054c003802100fa015c1d483130316062421085c51972108c69e834d1a861ce43d1872d07350c4e00390df02a644f4010807d00ae02ec3d086a90f6a1cdc1898d410b8a108c69e834d1a850c4e00390df02a644f403e805701761ab43c587110d561e8c39686a90f6a1ba436387a1018a098c0318021167e0bcc0aa8011001e459c1078567043e0c4a59fd0df1a0e108c35587a30e5a437c64a8d0287370e6c69447a180fa015c05d86ad0f161d84010851c8737098c03182d103fa159c1cd47339a7616268a38d008843062c0c68d4082a7054c00390df19f634a411dc0212291054e062800704c6018c19f82a10b8e3f5206dc6ab0f461cb435487b50d8e45548b380db1a79001e80780071a7e001c010865116660bcc88640078476001c67481530042162417685c51a761944306860508411626010807d084e108c69d85c51a7a15c41a691551a861cac3da8736800f001c11dc40d082210541768d5a800f054c00382ed222208ea21cc08704c2036211dc65122420bb403e818b00ae02ec35587a30e5a0f3c35487b50e6e1ba436386a70f661d0c293852919da356c0e28cbb090e35541d9843907ca08ec6a8842981120f7a11dc02100fa1ccc1f4912f191e08ec68043cf80ae0ea421440078316) (q (ReplayFast.packedGroup 6 0x33bc65e87111951271602b8cc5195a1c4467b4895881a035c065805700ca0c4c6718cb301020afc05d904121311cce0038cd4879f035c06880cb0296001c0b091210ca20f3c6458165005e03fc10e90ef04a607e42b3873308461c9c3d0c3a901ca103406b80cb00ae036c1898cbd195201fc01c813d1fd51cce0a5867d079d094e06b80cb0ca244840b2802f043a03fc07a8c8b000e0584308860505be19f421182530e4f063c6628cbd0daf16346594253a1de0394206800702c2015c36b85db00fe02ec35587a30d7a094c02b8571198a32b4388c2bf212d1b5e302860d0b0a039420680db19de105620a8cbc8cfb322c87d45db9a1615c467144c799c632cc20ac2bf16010f3e072840d000e058402b8ce104be0f3c86f90392002108c0aa80bb0d4e1aac3d987a30e861cb426343cf800e33840b090db2002108c0f5c00719c2331c2b886050c1a161412f80e5081a015c0aa88b7209d052e00391210ca2099c1e5814b19a234fc04281650046176c00390b919a21944042912102ca03fc652813d2146015c20684251a7a34ec1a684148297099c00391210ca2052c33e814b03d6001c36b83cf05d91b5e33186510cc2021404180891906101c3888cd6879f4484697414b800e18143078427079e052c2b4c39b19b10f3e003842702aa103406880cb0796099c89080570ca20f1c66a807f04ae322c0b280bb197603d407f86ab194e1e8c09e86bd025e0f3c15f8cec8297001c21384250c0a183c0a58cd70737322c24a414b8296437c003842702aa103406880cb0796099c89080570ca20e6c6458165005e03d407f81f90ace455406d872f04ae1e2c6598c9f0d7e44d21cdc14b21be001c2138155081a031406583cb04ce09d4665825702a6036c1f283e707d2159c6698c830b9a0134051829321e5052e003842702aa109420680cb0796099c8908651073633bc1898cd704b601fc0a5439b800e109c0aa840d0196099c890865107360594017821d0ad2095c34bc25b19c515a61a6808107520f2c02b90128737001c66f41eb8796099c00391210ca207ac6688d3f010a059401185db000e42e46688651010a44840b280ff194a04f4851816100ae10342128d3d0ad234ea0f5c3cb04ce001c8908651073607ac33eccd9065b02140b280230bb507ae1e5839b000e44840f5832d19aa0214697432d87960e6c17641eb84ce0f2c1cd85d10bae17542b3832d04ae01fc00380570ca210441d482ed0d2e055405d81eb0d4e1aac3d987a30e861cb48b8843b19ba357c1f2808507bd0f2e003912101ba0394649902b19b10e6e003842702aa109420680d101960cb412b807f04ce448402b865101761aac3d186bd07360f3c1e58cd91916059465f80f501fe15b689a8caa879f001c89080570ca233546458165197600bc07a80ff194e04f409782bb18fd0f2e003912100ae19440f58cd71916059465e80f501fe44d4654439b865a01fc12b8007084e0554206805701761aa43da867f084a032c13383cb07360f3c6ae43cb80fe001c0b0912100ae194466a8ced1aa205940e183cb01ea03fc00a8039194d0e6e003842702aa109420680cb224219440f58cd719de052e6458165197a03d40a5432d84ce001c890832d0736437c6828ccb0ada02146978589800e332c6458cb30ca20214890816501fe327c09e803902c2015c2128313078e15a61e58415875201bc1ecc39507a3405c3494225800e44843288cd119fa0214112439b85da0cb4133800701961094213839b078e0c4c0aa825b079d0cb606e80e506590f3e206826703d635aa1e3c0072242194466a82251a010e6e00391210ca2331c1128ce28627001c890865119ae340c112d05102c907ae00381610792054a0aac18f032633046458cdc82a702041d4805701b602ec2b386a70b9a1ecc2eb915e81b7015c040903b22a9008667485c50ca2183430285851a7615c460f40078042001c328892900d22892003c021000e054c11280db11ce0a240aa81eb21190a1602b8f8e81b7001c06d8153044a0a1420680b7004201f43288d1b073233c40ff867d13c6083451142858476346a12ed0d721f905567f88d2682a7001c0108155044a097414481530ca22892109c05703fe084a11dcd0504d608ea12ec22502aa036c8908273065209741268285057601f467882d5197e03ec0c486f8850b055412e824d22420894139832905760c9419580db00fa015c0ff8ff30dba1b5c3b187b30d5e1bdc05d828b031a175c59f85d084bb0894139815501b608ee890832905760c9419580571a0a021c8588ffd043a33c410f81c103fe093c142422581b634fc11d80db229e0892129d09119ed089606d8cf102aa00840f5c65103fe28920aac0db000e346a06dc00701b6103420884151ab61b9c18b8d17082a10442078d5b004219446768d3b1aa207fc8ae85691389054e0ff917881b70554003865f0cc2054c2f780db004207ac6ad4155800e036c68b415381b644840a98273065205541668d2a82ab001c68b8317224209cc19482bb00fa015c2138ced1aae07fc127818d0d0602ec81a8d0082a7036c010865102a6437c399415381b60c4c06d8d3b000e197c33085f300fa015c06d815304a202ec35487b50d8e089400380210b96094c1798155001e163c676425381b6054c11285d104da3422112c0070042) (ReplayFast.packedGroup 6 0x4cc0a587331916184430282df04a607bc143c41b227d07be853821f01021944042912102ca03fc07a900d02ce0d3c645805701761a9c35587b30f461a6c35e89c5057a07bc850808f047a32120f7c08100ae02ec35587a30db21a9c3d986f70d36087c003816103fe0a1c7f785bd21ae3ffc0f783c9000a0afc049823d19010af602b8cb519421c446724253857a35c20a5c0db0266001c0b0814b21be15a4645834f0e4e43bc2b48651010a44840b280ff01ea322c88e800702c2015c129808101761aac3d186bd05820d961b2858d226a32b21b2c057226a327a160c6d71989094e02b8d03197a32a403f813d0dfd082668c8cf90b1a349a0a5c0db0266001c0a58c8b041205541cd8253098d082609980db2222052c32880852242059407f80f5005e1814645834f0c1e08241b280db026619f40a5420981ae08744f1414b8c0a18342c2800719c2331c2b880071466333206dc13301b60e640a580db0e66322c1cd813301b6052c3998085191644841a7865102ca03fc2ec826d01ea132402b82c119c632c464e8cef00fe04f409886b90d7e1ecc3c586930d5a082405d42c181b604cc32f8661058217cc2e542c181b61944890813302961ccc0428c8b069e059407f85d904da03d426480570ace19240ff82c120aa01fc0e186dd0b1e1d8c34c86c1041232f415f8134841304cc20782088c9304cc69143cf99760f3c65345d98cbe19847fd42c1993e0f3c659414b81b604cc1cc80db0296322c1cd8133069e1944042912102ca03fc264910504da0b0468c844799de32f465481ff079f0afc09e8fe48737001c89086510c0a183c0aa8365878e149a1a7d121205643fa160c34d082e02042648651010a44840b280ff01ea322c02b80bb0d4e1aa435587b30f6a1e8c349867f0d7a1b640a982c1196244d464e42c18ca20214890816501fe03d464580570386005401c8ca1193207fc15f8ff282a71944042912102ca03fc6458cf9193e32cc0a98ce28297036c099800719ae0e641a684170266001c666825101c644843288cc703fe44141368ccb0386052c29382c10a6a336a160c6512242149c294800700ae0eac1ca85d919b1052e0038cc703fe44141368ccb0386105c040825101c6058402b865102aa02ec7ff86a70ace1ecc2e586f70e86175c1438cd9041a0ea421d83c91665036e09980072242015c32880cb01a2035c20684270796055406d8c8b02ca00bc07a80ff043a0cb40a58d171aa232ec6538081027a02ec35386ab0f661e8c34986bd20fe04bc8968cec829704cc06b80cb0ca2448406d8165005e087419680ff1916001c213815501a2052c0fc856705810cb6878911719f10b063d08d6a8297035c0658651224204cc06d8165005e087407f80f51916001c21381550796103402b84c9112a01fc05d86a70f661a4c104814b1a3233bc65e8153195108261e58cf1197e32ac68d8153827a41fa0a5c34d081a04cc2648007084e05541e5805701ae032c328912101b60594017821d191603d407f889500fe02ec35587a30e5a315206dc007084e05541e5840d018a035c065912100ae333466b8cd919aa0944040815301b60ea405d83e507ce0fa42b386a719a6320c2e687b3009a028c2eb8743043e10fc3408529065606f2099c00702c2448402b8651029604cc66890b90b8a02140b290a3006203fc652813d041201fc12c858d1a7a0f8c69d840d08460f2c69f8d41075206447f54209826608941308cfc8267052c89086630ca219841a7813321be098c196856901120f7c1f19061099d04ce1a7800722421944104813301120f8c66a803102c904ce0a59111069e001c0b0912100ae19441cd80851916059419680f501fe09846b882c10b1a33bc65e8ca903860afc09e81330d7e1e2c36d907903e10b066458d031966063c15ec651010a44840b280ff01ea322c003816100ae020420d858d19c6327c659813d057e04bc35f878b0d5a02ec06e902b190d08260a59111069e001c89080570ca2082404483df07c60f940198031068e0d447e78cd319c2331c839803b074a107c1ce87290e561cc43d987b50ec61c9433f86dd06ce0d94864800702c216742a18c5100ae192481c8ccb0386426c00a82c1057a111c8374209869e194489082090a4e052c302860f0736322c1e3c53509210e6e86d8568841318140a5860d0b0a44441a780072242015c3288155041202241f18031068e0d447e78cd319c241cc1d2841f072e22dc39687a30d560f2c05d42098c0a183c104839b079d08260a5911d000e0554888834f2242015c308860501ca288c645832d05be09841e3807f041202ea511c0e5223a001c6708cc719ae15c406d432d8ca20cb22b4c00722650f3e0038cd8869f0d3c1e784c781ae032c003816122421944675842319b235740b2858d005e087468243cf8c0a0d3c003860f0ad10f1e302860d0b0a176c263434f881a0344065814b000e448402b865101ca0f3c1a78155078e437c87787331916059401780f501fe340465d8ca700fe04f405d8c7f0d560aec82643c7800e0f3c1a7815502964444511434f81ae032c0038161069e108c1e3858d1aa1288e072840d01ae032c89080570ca21ccc6458165005e03d407f821d1a0233b465d8ca700fe0afc09e902493c71034003816100ae225403f80bb0d561e8c35e89c50b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc01d8d3f1a760d341e683e901563232057c4cd000e19448a38c6c807713348a4400d80c2003481c800718ce340c671805b0076342c20d80af1a06342c20d8ce300b61aac3d1872d016502be05d80af1a0902d630686051a0216142ed910a816734041a685db073900ee03082ed1a0634142078ce300b6001c633800d2072109c01d80bb015f038464380ab8082423a01dcd031a020d346658d07099a103c0038c6720721aa43da8737079a0f9c1f48cff190e011c847400d801a095c12a8ce8801b1a5c67e4007801a403c055800700760032055c00d000e44841378329059a412c0068007224209bc19482d521be02bc81f8569201e094a003c00d224219440598089000e322c0b2803107c6035c83e40078166022406d80af015602d40068007224219446638ccd016e332c13583250652087419582bb0066084c1f140b781b6001c6668cc703fe02cc66a80af016e02ac05a800d00ae02e4473907320aa1a141d48cd8817302bc05580b5001a44841398425064a0ca42e8832b0576175c14240b3801a448432880b3010a0594017902d0166448406d800d000e058405c88e7041240ac810818701ea16341118c9081eb1944042912102ca03d48068167001a401c64580db015e02ac64f8153196600e409e90e281730034645827320f902ce06d80af015602d400680072242015c6638ccd03fe02cc0438ffd04d6087410f83250652070480240b383fe001c66b80af015602d400691210ad2332c139832506520cac15d82850166175c36e85cd0ec6159c3988cd922aa3352057c00d015e0f2c05c8225007700ec14440b9815e022489086510172059401883e301ae07aa05cc0af01b6003400380570c1a18146638cd5199a07fc127814b11ce161420f8571222a1ff434140af87960034099912104de0ca416a832521be018c328812f017207bc042900d200e059c1128289205606bc81080d9050e02bc1268187193e08ec2c48277027a2392057c0af000e05846508cf91912345c68d8039027a082c1d490d8850f32d41268cb283df00340038ccb049a4312097c00d02664484137832500c6015c32881ef010a40340b2900701ea06bc06c840d025e02ec03f8081062504be006912104de0ca416682bb00ae1aac3d186bd050e328c0974287801a44841378329059a001c65b4225a01e00320f7c00d026644841378329059a001c6674133801a1844302813303de322c1a790d321520cd416e41ef81c6003400390c482670034099824b03de322c83e41ef801a44841258325000e331c12790af199904ce00691210ca204cc0428165005e40b40f780db001a001c0b0805700ca08944738209083e106c84685c10b7e34040ff89e9041a41aa112c1ef081a003406d831683df04cc00681eb04d607bc03f80811a0507be003816101b6003409981eb04d609cc10488e700ae02ec35387b30d26054c2c6902719dd07ae645907d001904ce06d8007199a335c6638133081e3362099c1ff000e335c040800d2242015c05d86830d5615a466587a304e61b6483a832881b7003400391210c221814132832506520cd485b82dc801b001c89080570ca204cc0068cd11a2642e40428c8b02ca0d3c017803101ea03fc06d8d3d07c60f8469d80d7081a109421183e5044a087489e85c51a8201fc0c883650175036e003800d2172334432880852242059407f8ca5027a03d4011802f02660d3c0b0808101b633a486f8cfd065a16342e2827103de07ac0c88d4104a7109c1cc41eb80ae07ac05d41ef882e34ea0f5c0570d561e8c35e912d025d036e0408007001a42e46688651010a44840b280ff194a04f4806816702660d3c8518d1320fe1a543da869d1a7e40ac64683e901210036099800700ae194406d8089001a437c196803b03d602ac05b8155084634341ef839b068e0d441f28c8b090e333466a8ce11a960e5466c87291ebe0af20f5c6510112001c89086050c1e07ac0f78cd483d7194404491210c0a183c14381eb04a50d9602b86a70d561ecc3d187430d7a0af42b68cbe857b0ea42ee843a84a7001c02b8252850f001c02b8c8b04a7333481c8ce101c6107c05d86a70d561abc3d987a30ec61d0c396878d000e338420f8ccd01c6132c66c403b884a0e62006c0db0266001c02b800d015602dc0aa84231a1a0e6c1a383511916121c6698ccd19aa331c6a5803b03fe0f64038400d8266132432880db0112001c890800d1a2e335467680e3191605940ff80ff079d003609980db0ca2022489086050c1e00340f7cc8b03d7059401883e308461252006c4c90296001c02b8ce1199a331c839841f01c607fc0f58d0d06a2334c1d286a50d0a00340f641eb800e108c0f58cd88297001c8908057084a4574686803106a23f3c6698ccd19aa331c81c803b074a038c0ff80710d261ecc35380bb0822336206dc00702c2036c0f790df0ad2322c39380db03de437c2b48651010a44840b280ff01ea04cc1a78c8b21de052c02b8253197a32a4681813d00fe0a1c05d840d0dce3572143c0570b0d094e06d81ef21be15a432880852242059407f80f502660d3c64590ef00ae020412982870175094e003816121be0b0402b86ab0f461af41b241ef82961ccc64581ef031e32ea0f7c13301b6052c88887330ca20214890816501fe0d3c64581ef088e345a0f7c0db2222) (ReplayFast.packedGroup 6 0x1f0c32e44cb8f821972264c7b90cb9131e3db865c890f1efc32e44478f7a197221fc79b0c05005633f8014887719ec00a442180c631fa20dc5131f71074e31581d2882b021c7ce43db81120f6a053c083014d028e04180a283ef018c0fb43dd81120f721f0c08907c107ee03181fa83f3018c0fc41fd80c607f210ec0870439085e04382168433021c10c421b810e086a1f1c65109c90f7e32884e687b3194427443cf8ca2138a09dc0610275028604180a0813f020c04f40a58106029203bc05f00ed057e042815e82bb02140ae4163810a058a1e6c65109d50f2e1e28072873710446a44155831605521ccc6291f7d0d960228f62869f011c7b44335800e31f2196c00718ed0c5e0038c74862b001c6394313800e31c217ac00718dd0bc60038c688583001c63342bd800e317a143c00718b90a160038c6c84ef001c63d425d8b6a19aa129c19700c23fe211dc7990de50896071907e844319cc2f94215868219ac2da81e283df03ac04180a1013e06e40f781b6842719dc79f420f80c2065c09d420b897208263158640825f01fc0c582f3025e05420f7c6771e8107ae2dc840082cb14e40b0c53b0cd5054e0cd8535037104be09782148297149c22884e8825f1bac36540f58ec61c4a05cc18f1fc901ce807800d80e6003404280070ca206540b2802300363f4c6398c6d01020654806817502ce40ac645800718d2318484a8c5d18be094402c818f007a03d4047869d0f6a1aa405c8c7481eb001c10f8223214e319a039c07300c6003464580850ca21844302819502ca00bc63f82db067e433a057c031072101ce328800d010a06540b2801b004603cc64586110c0a0b7c00380af00e631b2057c651010a06540b2801b004640340ba902b02921c046458611015e0ae205dc00718d502be079833f00e6097400386630cc231946398c61057e0f242038ae0801b02bc0068007025e318a057c0af217e02ec00690df000e052c07a8c6a8297001c6348c730cbe198463e85ef029503d60e3827100c6181430781f705a2427205dc00d017603d4097800718e6450c63e40f58ad6003205dc00d000e02ec0978c728177003405d812f01e904ce0cb80d8825f018c0228fd281eb0bcc07a82631936001c19f8c6a81eb001c63a80f30cc619443308c5d080e0fa441e8b231eba066c21384ce8177003486f800718ce011400390df18ce03cc82240b5838e078a059d0110429003600680072185003600680af800e42fc63640ab84da175203ac05f008a01da006c0b3001a02d4055819b01ea04cc097841b0cbe19842f784c9031601f400380af18ca41c4678805f01de17740db81bd20ca14a403a839f087e1d1c38a86b1118a02e2057c07d0316003426480b50156197c33085ef01ea066c099812f015e016c20d8007206e31d405d85dd0d561e8c396815301d6001c63a805b0836066c63881bd069a15c41cb8535074e31da0a9c00718ea198c3308c5d080e0fa45fb40af81de017c05740f5831601f4195813301ea04bc85f8087000e319402d82f5208503d632f81330cc217bc07a90bf0297001c6338c7505e616345a140b3800e02ca055c007015602ce85f8c728157003405a80070ca204cc0598c6519e6017c26688990156052a059c13300b6052c05b80b28297106c09784c9031601f485f814a829f309c2de8c228297001c7ae8c79212a02ec356878b0ec21472099c007217e31f2097c007217e31a207ac20921c22d1205ad151016903c600390bf18cd02d60068007016a31cc68182f3016e340c68c8661049232441118a5881b71ab405d40b5801a42fc05a40b9881e422a05bc04100be423a05ac4c9031601f40038c6518ea319c634805b01ce103c17981c301761aa43da86c70dd2083c10f822318ba020c025909f01d6317c04f80f902ce0542006c00d000e318c01dc0451f25008602d9046801b003406a82ed007634f42e280210b1a436c67e402181aa0bb401084cd0336350201dc605001a0354176860d0b0a184401d8cef1ac241ec0cb82df082900ee006819b001a0354176803b21b602d468340b38c0a18342c280070ca2319463e8c711eba0882006d0db0c1a181400680b301b6062c69e8ce919fa17142c685851a7600842b8814f167902ce0598cd1062a0552059c315084102be07a81b6801b02cc05780db0c0a001c3068585001a31b469e8ce91a76171402f80f10ae216340978020801b1814057860d0b0a02cc06d8611001a0b7c17980b719de32f46b0907b057e2aea05bc0b3015e036c3088605001a0b7c17980b70c0a18342c280b919ee16348568ce7067e2c3a05cc2bf1976331416082f0816f2af42c68d70816702bc3088605001a0b7c67e8ce319660afc30686051a0216142ed8b00815f0034302860f062a1252006c00d015e036c0598061017202dc7bb40b980c2184430280b8825f2cf40a689bf01eb4194039403b85e6449401d8d6e81b744c434340b3800e18343028c6518da31cc63e82f30b1a16141788c70815f0bb40798061000e1844302860f084e02bc631848b016602e619f82d9206604ea057c42701e6001c302860f017202bc63c848b01660cfc69940b981e6001c302860f18e6122c2c580b3837a3ddc25a9066815f103400680612072133405987b50ebe02bc28d85291ede02de8328fd28167133420680610e6e)) (q (ReplayFast.packedGroup 6 0x21c3f087ed04fa3b2a63fc083010e39447648ead1c1e36940b481ff0fc131f6180864f043e22fe10688310fd618941a0866b0b320064015821510f6224e28087d68fcb1f940a6887090df022404184068faf186c45f43298192031c044832900191d4644987ea8e6706cc39987d70a2a31aa399c0c9005607dc180864f0c3616b443787330a2614243ec83370ea2126c22387a90c6e189441d47518112021c416889118e22282399c86f0b5a0c04327861b010602140c2810f024e1f643a887db105a128c39984468ea3186c24d84cb088e162c3a847d98c361f6441488850e2e3d4a437c083010a13b427e84f9030a049c44247d78602193c30d8083010a1f5c41388731ea61ea463d844709da13dc0c2812710dd31ee2d0887a98f3127463bc44308c931b604480850a0a31b2639cc73066e390263acc7502820afc7244c759b0e050472b4c739c7e0bcc71e4c71841a0f247698e71057e3aba637c3c90b2931b622583d898d7020c04282b703091ad63278087010a0bf466486b498d316cc12447978f2e121a633c2491153032445448ab8a86156a454c0bd0541224e0a688928e071c0c2d1859d11751c0e454859b11550b1631282c48d1f1c2438142c5858a18dc34787b098cb16844184c638112021422883d898c3222424d88a098bf20a424d882c8d1b1a3423246458c56191262ec029018e04ea62cc0c9017a0a7262bc68b090d1d7e3af844698ab1e7c231446d8ee613242fd855a84d309a40e781f8884303cc62881c7084218c413181e305320a742d785490aca0cec15486dd0c320ae416d846d03023d9a628c263183d309602680a294332864504835f13f9307e0e381f8968714341fc866a967f03cc0cd80d8967b00c44628f3502552cc62af8b239e8e18e258fc50f095e2af62248fb49577150c2ac4a3380a61b12511c3e907ce378a4f1c30504fe3d5a4e2c5e1137f1a2c3d6409187d20242351c2230d45258e1d983af1cf51a8e04786a32199239e13282988d67170426541198762118403786b3023123960298034918b153c44cc6310c31225614885b9012e0922151c0ed01450a6e15180c305351ff62a0855a8f8b142c33547c38a161c8a3e0c50b08ed1efe33686428f7b11441f147bb81fe05723dcc4770c2615923dbc44b08ed1ed634187848f6719b433543938b5e17ca1c4c389003e0e4a3d5c4870d16178a3d1c04d07f61e861a8838a8f3f162c265479b8cde19aa3ccc505089611e2393c59d0e4d1e3e85a87730ab217fc231478d889611f23c5c38108f91e1e31984948f0318cc16d477f889211ea3bec37b08fd1dde33b853c8eeb121c2b585948edf184c2b2805306a60e2a3b6c44908f11da6339866a8ec715b4265476186f63e5a3afc74d08c91d6e33a866a8eab1d9c3b490b50ea31ea423285f90c6d1d1e21985a507e51d0e1c091028e83049423e473f8a9a152c01a472989f61ca239dc44b079d1cde65783308e6b06c40d580d88e671ea479c473184fe08ca396c7170c6d1c9e040807f0e4d1ca603e807b060e05c2393c5430b291c8e33b866a8e43013405047158852316c1a881be831b1c540c4818c8e2b1c5473581911d451c560c7818b032639b20c6c18d031639e2389c0e501ba038c71143d1872e0f440384711833a04140ae470f8b721022382c05303c600cc09383908dff031406185d08def067409d46f588a2140c28f83ce8de703fc0ca817502b91bc60f182ab05711bae0cc81bc883b1bac209841d1e391bae79484111e3d1ba62a986188dcf020c0c246e58a2619aa059c07f04ae0bcc05946dd868619aa36dc0f30db5197634984130cb9068e03081a301b11b6e0cb8d148db3069409d46d780323daa36ac267053104ce03081328da3144433546cb8b623d3a35fc1a70d7d1b1e25884490e091b1634e838e8d8313f426646bf84e63dd235ec0c301820c9235cc2470cd51ad684484c68d6300cc1c646af9ef6078a356c65d22bd19ee33d813a8d5701147b546a98c921332353c5a309911a7e7be85588cf7041c15c4117811e1a7c33d81168d4b133432483308d3b0d541a98618825f05a409741ef809205fc0f7469b8c660b62097c0f9025d1a1602e8684825f095c097469980fe43520e2c25b03890a2614490528d2f0ecc7c3407180ae01c2036c05700d901be02b806e8b2f192c2cb45938c96164a2cac64b0b291646325859089ab193426a455d8c3a15720a8c07d02a1024e03d8092842301fc108439780ba0e5a047c07b011d0e5602e8394873b01741ce41f180b607c20f6c05b03d904d602c813482630164098409180f60242234c61f08d1119e30f846688cb187c23246398c3618e226bc64d09ad134e32684d285fb193c17e42fb8c9e0bea17cc64f05f118f630d863c88c7187c23146959e6e258a2afc61d0abd156630e85588ab718742ad46878f561e7a341c7ab0ee913263dd84c88d031eec39d467f8f761bc233ec7bb0da119ee3d186b48cbb1ecc88c443b8f6610ea324c7230e41180e391870e8bb71c8c37a45d98e461b922e2c7230d8917063b7876c8b1f1dbc3ad458b8ede1d422c4c76f0e81161e3b787348adb1dbc36a456b8f321e1a2b4c7990efd146e3cc873e89d71e643bb443f8f8a10fa274c7c50f01139e3e2877c89cb1c543c744e38e2a1d52267c78b0ec100563da8014899b) (ReplayFast.packedGroup 6 0x365c0bb8d7a84bb017c18980d1019a104c215840f085a373c6e488a30a4e1364466858282a7017c6578dcd0a76008c287839f095e32a402f831304b9008e031805f1b3a01846c780cd017e008c0a981b71b9e0cfc19b8dab1b76372c0738413038a05746cb4cb18c660b7a657c05f0d2e372a656c4c30a2232ae224847c9953017c6e88ca79b8e0e846ec4ca580c6328e31785808b071da42c14ca18f5a18f264fc3d1056e398c64f805f0752362a64fce5f056e0f4264ec20d05ed326e335863f09850f467808c9b07520f4264dcefb00be320c6d94c998c2e182c24a4c9581a2033c0138d0d1fc60032646c05f191632341d38dd899273c541d88f24991f0e941d58f1a99170eac6454c8d80be376a645c3a91e5915be0c7856e991316cc3354c8584ee19aa1e5c3cb062931de2788c7699070ea477e4c81804e005c1c785b5071509760138017071e09741c54c7f9e460ecc7924c7d8c6e10fc3d24c7b8a8616742ad4c738c26181c2484c6b8a821562634c3a51e31160e3ad86a28aff160c303857e98cb00dc817478b889214443c54c6189be149a62fc5b9013a102a62ec027002e16c42d7838c919b034401385b107b90f4602f8db6802713dc2964005802600141e848bf80c2017c6c948b38b5e1592458c5ab0abd2286349901707290b9631682e50d6922261d48ddc910b16dc33548838c560b9c35a46ed85060cca366cd8d027e3612351c0cd0d4302fc0de46998a1219aa342c06307b715242c041ed8d0a07b218cc0411105097e06a80c50379093606280c30ba904d61fd808f86a20f6a007c1d103ed000e1798223011e0544001800f0269023e36690290dda1a8434c8005011d06260c9825f063104d612686a281f7062407d81348be303ac0bb809e84ab114c1ac861883e309540f845ed8bda19942f8488381d201da43dc7370c7921d625a853c908310941ac83dc906b1e9c3b985588eaf1d5c0b84831889220be3198618905b11341c6482b86c22aea414c3610f1d117e2ff845f0ab1209e2a4856490470fbc2c487788f43159402987a0900718cc24548018b7a15142c847ff8b720274124437f86da0dfc01a40af803602ba3fdc0c9005607dc11487e50dae1fec41a88030fd622ca3fdc2290fca1b5c3fd87ff0196032440085cf0b7a3c1a3fdc2290fca1b5c06580c90112021c3fd8ed11dfe173c458858d1e0d1fee06482290fca1b5c06585cf019200ac0fb87eb0ff63c1a404c6830f291fee2de88308fd707a475b47e38c521ad2114c84d0fc608a446647e7821e11923f1c6d70fc319c431586428fb3150430e8f4c8c8b12e432246b58ce2190a301c61705710f7e25b8644845308a441d43298a1a1fea114cc5d06521b5c41083df0fb21f8463687f30d6a08a43e188908453186c0648083010e00ac04284f5029a0a9c180864f1d1637dc7348229099a180c17c82bf03ee3a1a35ac82107be317419486d70fb21fcc15383010c36193c0418019010a16643f184f5029a133435a8df71cd2180c11182f91d320afc2108e868fc71f84636889e8fc320841ef86d70fb21fcc461888f041a16841538301010600a400c808709fe1ad470681690256393a3ecc7dd0366022404387d90a2a14244398891114208341e48ecc8fb7162c23147d9836622143ed882d0c4a020c0428185021e318c31d88908f9716bc33543df90421b5c40483df0fb231b4180861b0c9e1f743f387cb09de3d4c3d384c90b421faa3ecc6d707be1fcc3ec84ed09ee13bc63188828fb314a4180864f0fb2126c3f047d98fb2168444447e18602186c327808901063ce43d384c90b3216b463d87d38a2a101a1efc5290602186c3278c650fc61f7462f882909ee132c2c585c10fa613dc04480830a6214b428c83df0a2a1424413882b08861f8423143df89ee02240418085030a0f7c0878c79105520260b385290fd3031c05e81b88fc30fb41f38e268daf0b9c46686d70fc21fa441047fb8b6221ba3f4c33f0106021c12485990cd216e42db87e88feb12ec23b47e98c9e186c63587e90bee1894413882f0fc6156c18185011ef91fa632786390f4e1dcc3fd88ab10ea1fd43f447fb8c9e1fac43d87f58606224a3f6c5430c4a3d223f0c2e7119a208c31287e10f4e18e23f0c6d71012020c04387730fc20cfc12447e58106021c1498c688fc316642db88431156210236bc6d710991f7604180850a26049c0c247518c5e1242399c50b095e1db236bc2e7119a317439987ed0fba1b5c3f08019067e0cdc7b687f5029a22fc3fd46d7810e032401581f7018e02f404182b70dae0cfc19b81b90fea140c28687510fca31840468c811aea07fc7004c618112021c3f18c710fcd1b5e05e86d6917f031c05e88be8fbb1fb462e82e7119a1ccc3ee475189da0c04327861b10621d4431285050a06141c630887b0b5a1cb23eec20d018e02f43ee8751117f140c0dc47dd818e02f40418085056e1fac3ee81b90a161434444887b022602346f047ed98ba0b9c46687330602193c10f832900320cfc19b8f6d0fda22fc3fac0c9005607dc04380851cce3a147448e8d1b2a0afc3fa47ed8e661fb23fac1ff0fe91fb663e83410cd600647b68337067e032401581f7043e020c04382b703c608542d78c7f0fda386c043808502d202346398e47057e209a640c083010e382c0b48e4c8fdb))) (q (q (ReplayFast.packedGroup 6 0x37de31885510c31378e6f184ef09f22f6a6f1cbe309e6306a6f0c4a51b56156a4a6c4ef129926064c084ef1305377630d872c9b9f42f431b4dc986b611f26ddc35b164536ae7a386369b4b141422584770f320d44028838c9b3b18940114d978b5e209a5f8c62317e1363e31786189aab16746aa4d8d884a17b25eecbdd09f213ec4d04d878a02253a5eecbdd0a0226da6c2cd8517c614044dd4d8589f213ec4d24d71985a13e45f64d6f8a0a112c6b6c053009e11f269dc5af1a752fee5ff84f317a510562d98414934f269c27784f51351269e5fd84fb134d2c8e2ce8b23157535ae2d584c88fb71f6c3bc4d5d89fe35726b2c5151f91358e27884fd17ad358669c84289abf16a41b187529abb13c427b89ae9ab713c427e8bda9ab3014c1c74d5786c61e3a6aac5a114c5354e21285e89aa3143429e458b8b161de26a7c4fd090d353614c85ec9a97139c3d24d498a82188c7a44d43a1ca17ca6a0d0e90be534fe32486e098ab114440147538c3e31522e2c7530b8a051a69ec04b014d1a0e34184469a7719b42f44a7f8b3a29fa69cc0d7018a34e2341c68318fd2f9e5f385ab0b522a0a5f3caa10b5a2f9a53fc5a10b3e29fa69cc2991a4d2f1e04684cb0b120fd24cdcd39178e266c27c89a8978f13ec2808bc69a7313f427b84ff133d34ce02580a09a5f167c2ce8bdc9a5b167c2ce89a08b17162c2344d2b86b2154a693c4250bdd348e2d481c48f3f1e7c2344d1f8c5e15ea68dc3b9008e0f0268cc4250ba9345e32585430b3a3e7a68ac2730bdd32e665c84928e8314441c187409a270c3466a4d0b802e21a2684c02f0062087406b8c5a99f3034c06a8cf89a0f168c6774d0588a600d2681c35918b53406317848a99ff12dc315848a99fb162c3bc4cfb86b20d442b24cf9843a00cc62d4cf78c26181c2454cf386ee209a678c5c10a6133be2648ced8f4e18f212ac25518b533ae2a486290af533a67b583ba99cf115430c4ce588aa04dc3c34ce38f1e1e9a3b2cfab0ec9338606981bc99bf14c466ecf990c79336e2de8c108d0f1a1c3c2859499b3130429e4cd786f2102a66ac7371e71334e1bb83bc882b0a4c20a47758c961dd2668c5a30999333e14187aa999b1e9c31b4ccb84da17b2664c61d0c9616742a18774800709440014cc7895221ea059c18b0165324e077807498ff167463f46a386061a8a647cc8f192531e62788c78905716744154cc18b6217ca3fac50b0fe9172e0d085ca98bf145462f48018b3a2aea37bc59b1001067e08286f681a301f40408cd719aa01fc66590df198e4574670860d0c0a3302067c65102c600c480580d518b6067c0064027819e0184013865101a2316c031907d0019331630d8f5287bf19bc1ef424187fa090466280a3003a007c10b80d707b9331606180c5042e00cc1ee4cc18ae2161445b4cbf897614f265ec7a90c7132ee0e381f690bf130425e885f06c6216a65cc80304a532de2588476996712ec6594cb586b60ef2659c44b0f8132be2d587fc9953098c0fe4ca784061ff436fc7730dbd327e0e381fa9937168c2ac4c958bc626fc31e400581c60012646c61705b907b619f8582800b00140f64c8b884e32060d3852683e3070c0f84c7f86c62aea5f4cbe918fe16942d18be698ff2fa461e85a917e52fa62cd859f0b3a2fa2630c50b08f105961d4816498bb2eec2de8bbe919b18c445fc5490af51a5e45f8dd90d2e376a45fcc8b18fd228e1b1836113f520d65dd835f17e11f1e2d1855f1012178237cc93f00d628ea359c44b07c51a8e27a8fc68cbb186434e85cd8aa200d220ac6750bdd073e0e784148b97108c630458381e606dc0de8299054215be28784d98ce632221fbc0fd059604ea1f8c5cb01ae17321e8c5a90ab107163118541106a18e207bc4f907e1008e2d48f48802f005c45f8023002e01841d48e80802f008c07b83a50752005c78c41538a2211f207bc023002e017c653402589e2110c2314017802e327c3ef813d00be376200bc02307520e7c0a983d107ee03dc06680bf00be009c00b8c950d4606e426c802507160e34237866b0b6e028c6c14025992a005c01285150ade19aa07bc3f700460ea40a983d100be32542c18d83038a0ffc0d980f68b07054c1e8839f00460ea402f8027002e0e346c18c95017e005c0e280a3036616dc07b43f782a6327c1e8810f07ee1ccc237839f004e005c0128c950d4613643358563071a15be2dc821489b30d0435143f7873e320401380d101161364686801707160fdc2b7853b168515be1cf8c9a89b30e7c6408027002e0e2c06680bf09b23dcc28a81b889b3009c00b838b1902101a215c6b30a610a7e2da8f4e84bb1824112c61705bd054e64680239dfa054c63f802282a7327c0a98022838b033405f8017036e06e4050853907fe1c8a0a9c153038a04f43e3825d066e1a8c29a813d00c6015475e8f231dca3c9c12780e5044a064432e425d838a018c75e8f231dca3c2c12780e503fe15ba0e2c0611cf9063e13f8161860a0cca0a9c153067e0e7c0b081659e2a0ebc7914161819e02fc013801718ba0a7c2dc85b70719054e63f833f0d4614e419f805f0626058435140f782ca1a8a011c05f193e36cc02f8caf1b9a01846c780f702a6372c351805f00c2363c19b8dbb031e018c6ce833f1b56093c15f802301ce097437c81c500f6) (ReplayFast.packedGroup 6 0x16bc2a58564994b0aa434d4c71855220ba612c3d7080122662d08a348397142422c815b03961e8e73c83d88397142481583e307ba056c7c0415982b20f8a09acd27085103de2d780f70ce6077483140f7809a020c07b821f0396395c09a400f8c160aa40078580826b020c02681350f4622642a485af194a18bc7aa905108aa186432f80730be5226607b821f06e203ac61241cb81ee087c09a85490b5e013404184970986144c1c0837308e611ac61280bf0186031407686bd0bda17cc32f82191c82386c0e5803520a2056c0828619113218842bc9061160e2d246268bf918e230aa830c61b0c6e1e9c54c821f17e6378c2648fd986020c1458a4e5787020dcc61280bf03b2395a340cf5520a2418207bc0f703ba0c6434b8a7881ef04d42a485af009a0d6c041808b092e130c289838106e611cc23581dd184a02fc07685f30cbe386c0e5803520a2056c30c8621156e18dc3d38681153e2ac45448a97079203da0e5c02f03963f6282cc631209a186209ac5af026a087c82c867320c717cc6a190dca0c3047415c5059826a087c82c84c306321a5c658905f843e2e947448bbf17762ebc5e284f70c9616843118ddca0b30e04612905781da415612685ec846f16b411b4f8793be27a418689f89eef129458c4f2f9eee3e1a793cc4d041a2d2209ac04d063216bc0ee813501da028c14c83fb01a60f2c3b481bc91133c9c4448f2e890312042428f7a829718cc673413583ba013404185af0bda17cc333814b0f460d441fd8425184a04d405f81271eaa056c70d414b8b5e07742f986730cce197c2f6804d0106204412680a306e23d54828811d02960ae467282e8a0a7047401a414b8296109c0d0815b0a4d414615582ad0069413e52c8a9f156e29b45f9864f05fe410c396c61b1c9e1cb2826c2af2099122624484830c31404e809903aa09b0ac401a504b8baa17b2823cee11b7e07fc75c4fcd9f9a0032820ced71e1e0bcc755414b884e052c06985d481ef13e482080f68337066c724504597c60f2460d504389ee13e45e9504187ea10bc2cf8bbe99ab0c3417f8cd4a07f36dc76d81ff1d6d40f631984550562186272bc5131e6a00d408f84788ed3143c3b44cb1a076399c72b4c8b9916149c0d28cb0a0772f1460c8499187140e60c1866a8fa702743e9503585fe0bf2819c50f0f35040608081030c3140b628a870ea05714241e75029960a0c345a35027820e1242617ca2b03d230ba812c45907c540762d28ddca037143c3915019925212845d54bfb9ab62fea1e9c3d31ee5405620383d38e2a0f4c7bc5013a026127c25188eea02729c425588f2924b2a5425188fc922b249424f84a3122924965d084ab1249249e493849f2023128c48d4927974a12ac493500d8a863d22805c62f0af91b6624886d90915346e1e08d1b1ed5204600b8810a00f150c2c85005884a3512341c59d09fa1a0a800c4b5077107161ad81c49ff70d8c7fd42098cde12dc1044cfd99fa0092269c4d3098d1f9e85a87e69fff18a433784c10c813fee1b08b969ff3144c23c4ff3893612a44904e478c9613cc7234ff18c5e18642e6c54f0b993fbe6fb80349fdb144c24b8abc9fd7128c4974fe986de11f27f3c4490eda11f42588fe580a60e347f1c03303c53f66317865c9fab150c2ce8f48994332842ad4a1589ee28527e9c59d1f2d3f26258876c9f8f014c3574fbf8b62102a7dcc67f0e313ed613e82069f3b0d8c2c58c7e9f33114c4624ca189d63282455c8ab0c791a0e30e864b0d052a3e2d5859d151d3e5e31b88ab8f4e1dcc4554f8f85d20ae267eccfd10013e1e60d84f1180935160448d449d0b3a1461b4f7789ee13bc5ff4f7589661db27b7c3e707a13da628a8f529ec70d845e94f5f8cda18b47ec4f5d8c5612e47df4aa38972191a550caa10b3616842ce8aa29ea716c43d94abb8c963df455d4f4d846a176c3bd46df8dbe081a404c8090bc53cde0f48ec08aeb151431385bd03d215d212ac42504a9161e1e483ee876b1de42c383b497cf1a741c64a7f94fe2f9a794c5f300760ef268bc61d1a2d3c7e087849708c93c76138800e9e37114c7aa4efb8c3e3b32769c28314b53b361828d3f09993b2e21184289d9310bc2984eaf84fa1782756c4530c313a8e79c8afa992b10cc13e8c949d330b8c7e244d39f56134a744cb59060a29e2743ce1b009a061271fc42f1c7d1e461bf856489cf139c3c84e858b7a30c273dc64b189939e621183dc9ce3192c2644d1f8a92347a736c27103ed10ee21d872506cd39ae31885809cd339a42d6859f151d39a65e685a114f5386e0c280eb01452f862218f3a9133152444c4b9d971213e45ce4a998c96386a53eca990b3e168453e4a9997c216b454c4e678936127c25189129caf30142528ba49ca330142548926865f09ec19740b984b60afc09e80e30171393e312862316013936289844922051b9e04286e69c93061407581bc9c8f131c7d58f3a9c830e041a883dc97e72fcc2cf85a115112fce55885ad17e92a165f985a10b362ad2541ca830b3e16842cd8a849c7f129c2154e3d8b5e1eca679c5b519e5388e0a484d69c3719346134e0f89921c641994bf39896169c5584aaf838a2aa2541ca8317e616b45574c3d86a20f82541c5a50b4e2a0a550cc3d0b4e168c5504e0b8c4a2c0a61ecc3d0b562aba700c13b0929)) (q (ReplayFast.packedGroup 6 0x2a2e32885090f6517162e2846891eb049c3cc48f3951623d424d88f291f72a4c54e849d11f52a2e25484a315153dde1f385de882b16ec20a4f7388aa124278dc2e11f893ab627a8e9d8606132273ac2a709f60c0c0b8830d0d9e422417c4e558ca23ec2677c61b0a020c1c67746ef9ef2122a2e1c053120913962b88efc800b093c002440f837206dc28686dc84b306540ae42118b6216e414d40098bba039c2c68259081e01f400484e50b85002637791450012084208cc03902310cf619e866a8d6714143594e41854e0b0a6e7cf7d07a1368e27b849b1b9d26fe4df86389b1b13fc6ee468d8d1a18da6b5c2a7061a0b0a66cc50d19b1106628c84189ac314247204d5d813a40b26a6c59d200d269e6ae89a68d43140c3504c758a1235323dbc5050f6d2cf60198b3c880b04f463a4403880a19a4201446d8c3a35aa148c61d08d90a36148828d01b1351627984469a8301447ca812a9a73010c03b4ce78ee6157a39bc7370c71323e27a8443022611947d786a2973b099c59f4abd9a8217a248ac083011210223decc8f1bb51b9e09b84908d0b04dc16e414ba09a052a074c0e90145037e2a583730ac9000e06f80028d03185430382da8af315e430c4315973a13dc27e8b8c801f0774007428781863382139c1950645061e8308b86812b10a400640278c663ab2010c1e10d01003e6a2800f092e061c6cb80530042076409384790dce18243428f348043061c00784971a8a008404a87bd1b2e16bc0298549050e1da41c587a1004e1d2c006802d0e6a0c8413988cc85830aa44624187801e125c6a28abd001e125c6a280950b5e061c3de82878ce61da432890150a79061e0078021012a16bc18a903b0ce61da432881e11ac23e1400682870582061c1784315801e008404a85af0f7a19cc3b48651000e07846b089151f0a3f340068315050e204419a82c10b1a061c6d147bd9962003a117c20d045d1a8628f87bc801f16bc00786730042025435081bf1ee60dc469c8d0d1e9d1a862d7800f0ce6008404a87690ca2358400686bd058201d41c3c2f1030e0a1a082c64f0c962d12007c00f0042351404a8127030a06543508d45024e1b9c67383810ede02540c28021032a0e1c0ec86811eaa3cd40e5810505d2097c31985270929339e3b7847d1987113c7aa476f86e6113423e400f8042003c5c38c19187228ec30f84f7156e39ec62685a11d99088e3178ce6801f351404a85af198607840ec8d0b1b1a088c203800e84470adc2618f02801f16bc3b78cc30042088c3088615055217b472a85c9001d39568278e750c79088e04a8cc303c23e142618e550446376c6478a789cab02546a28cc303c23e14261832d0dce16bc3b780211a16158430c862f0736088c8274d8d8b5e3a746c68e549d3b1e842a58f1a9ceb417c3d785c11cea3a727b0c0bd018e06f27a8d043180a13f45f14f1b87c20f747208f80920b022448242239dd638e411188111dad3bd627b8a1e9d9f1944826882e9ceb1ec432487af0b821b845168e7514253ad627b85309d3b2dd45ac8b651ceb410c7644e69817a032414c4e6781e606f272ace550a960dc42b24e558112316c7aa8e41823a056c0c24d4d82b64092417c451105d04d606b81349a8b199c1c9850f19870084079860503792e860238f8491cf0adc781474384f6081a302c0d32011107e17f8a5885831af4473424b849a1b520d4c0530ac904d60628298804306cc33a832b012a16bc2eb80210a2619ac3288135043e0a4c810824903be075c00690df043a45746848f8519f2349c82d824b066a0c8c17882850626149c20f80d1212a055437e41358cea16bc289866b0ca2183c0d781a900ea0a1c30282f1030e00343a18134830f3ff40c382230581181632886750b5e0a3c807800d200a17a2010c675012a16bc010866b03ba06a42618605217e0cb417882872026088c16088118392086a302c6510c0a183c14b828f201e00346a284230915008604a85af00420a4c0eb8249043a09b420a4021804205e62d786750be5008626190bf02f206040d485150a1213b40b390db067e0cec54c881105723f1415680209023404c81d8e6717422042010cfdb027636d474e8eb51d9e395477a8e75027a00825d0c3010c3609d448a8e69041a3d12408c81116512c662938802920b0d4401a481189363dda0c1cd4d04e6421204ac0950cea20440d98182902316bc28981270cd6183c23e81e1070207748b080a28307025433a85af009607740d7817f0306130c051866b1ea21814308865119860ae42488337067e083c00680311a4e316a20ec49b1209106620c841c84d709ac10e40f79a1a003204ac0f71c9a02521cdcc71065f052c78d42bd860a0cba04ac0f7063216bc2eb81dd012a1da40f081d904360b0415e82f5856e02ea15ec31705ea0af41cd832d075a118458c8ba1041a29c21cdc31705ea14a40d8853501460e6c1f2831306920e841ca8f61086d095613781f8812b32c412a8e4103ba03dc6cb8083009607644088f5520a204740e584591a0602540de4d4d84e61752681c1571a052046408801720bd09560ee9057012a14540258e4101ee020c2d78d0b20a209542b24d03832e043212ac6070c1a1004681825501ae3532793cf27156d41865a4830d160d415e02581dd01ee365c82b80a29caf186c6774e4181ee) (q (ReplayFast.packedGroup 6 0x3c6c5b2442b8a2214145ed861b09da0fcc2658ddd0b1e17e426b814d164d0fce288830903ba2a220b5c61b0a0a2a64237847109da125c2cf83f3085e05ac28d8c1d085613a6282830907eb077454b43f38b3e142c27686670cd20fcc2188c370e7a30b42a1835f209e1dc43bc84e90b1216441fa85bb011a17bc54f829319de2dd239ec50b07e610c461b859f1b2e30c439e862309da0c246ee43f38b3e0fca28dc59f10450fce28584ed0a360fbc1f9835f011a30b439ec1dd153d146e30d873d0a361ea4243830716ea3c6c751416b8a0a2a642768497085e167c30d876b07e605ac2fc8cf10c6d05ae2cf842b02d614c43b28f3a8ed7146c3b5853099bf337c258899899bf12cc4e3850b0a2226944dd84ed092e10bc66f4cf199e21eba411c35f0a86208c82750e984fe09ec51c50e788b2115c7aa50e58066086a871c49b1bb9433632783031bb93cfe2d886731e7d1cde186873684031b8c10050878cea16cc14985f29a7f0d8c1e843838706054a638c5fb1e9122fe333840a8aef17e42fa84ff0ebd068e0d185771835051631e81450d861eba39cc5ab0ab634fc3bd45778c46308c2bb857f1252289460e81e5184e31ec3bd85d9040601940358bab0dff12d41e045c78a9e15ea2bbc6231846188445f41a38346306a247cef71da20bcc74f41a38c4a2bc4154889f0c46308c44d86210dfe30a42e485c7184e068c1708929091e2ffc251863d0f4e1dcc2bb865d183a2004415835b20022eaa32ec2a90a920e6a2bbc6730cc2433413b448f895e112439990610f82048432e9063210e1af435f848e8347188c611862515e20aa444f889b0c42068c5ff84af08921ccc83087c1024234d432e41a38c421894578862318461bfc61485c90b8e24a4251857718e2227c44d86bf0346438c39c849298e306d435e457785521e0416c85771e0634d42418c708dff175c37f8c2721ca2eac25a8d1aa1cb24a4255859b0c4a2bc42dd863d0f5a1a2c2f090e305c22db41418a24a1c70e7c4948a2500ea01ac6db442185520b8478d834505b2013c21050e186a2316a7d7c4ff1f5d437625a84929f5f044c3af492d925a3eba86cc6650689435e61685a3186d373646c83af1b9907e603181f89c8311247204bc7861216b45e350d586f611ec30988b2a1a70d6c2af50cf860a11b2866c03b0be5432600d811d1c35431601a8f3506de3a5a3e9c5b90fa534661318fdb1e360a620fcc1c711b501c61d4807083a307440fc431f808e3daa0c4c33b063d03d607a81889843316c1ee850707c515e62bb85788d230bfc34848e58cd217ca099c0f30265095e03f82571841236e34e88e481cb030c06285d280e30394038426d84da346226ec42309b90f1e1e3849491b323646e283a91e2d23661d083a51bad235646a88d90936236a861cfc52087013c0954e618b5616a45444c01894612a46004b0196fe2d041868b009cbb2bfc5bd830d167538965368a4b061a29626f3c90321f2243a47dcf3915fd23ce47988fa9bcb18cc24741598a120562511ca231cb90fae6f28e6107d6379a6f2c3ed07ce37926c1ce252086360a85ec52718c60362725ce531b1607fc72550b995da2cbc1868b68a16f2d6418382ff12e942c62d48a6e92b30c14183895890ef0ea41d08dc690c7218c84d88769c8f167c72350af8892363a856c23b046542ae219853090e716d443950a98ada05ba7d4c4430226119217bcf391f520bda851c019214300ac0f14891841a210e0448083010e02140468e151be60f240a688428f8b19cc3e248738a220e0448a483f86f632da3bec50b09761df241ec83f107a0f244214871912221cc2778870912313cc27c8890a13b12ec630509b8112020c1bb84028fc70b9c3f15099817a06f284bc6510a0619aa84ac5b91e9d424e30586150af5278e2d389e2a123031c05e81b6a11f03240638324a11b17442bf508b8c261252842c473071d41fe2da85648f6716cc3d9507d8c96167c28084c89b5736ac4004b6b936a13ec60d4981930213ec27a8b6aa0f7192c2cd8ddca0f30c2427d84c8a0eb14f433485e8a0e7168c2f04f479e8e1572838c4b520df147c29e4b318b462cc255dc59d15751cde31287369f5f300c2548922925b126c251892c973b2e742f44f77841a0bf22f5cfaf195217aa37bc5bd1eee1bda835c28320d30c34833c64f05fe3d5a813d0270db113761ab84dd18b508be180822ea0cb1e3c66646b1803a1ac2053c049014d178e21885e29dc70ebc7714e418a220e0423b414b829600d25cec42717392026404855e96fb07a472049cf94ca2df41068b0c81d3273c1418a9080830104074506381ee0d4400650618e66142c257805108ed417e3128638a0b703fc08183e29d2f144c23e4cb7889232da58dc07f00fa3a5a58bc20d162e0f2458d505784da08726b5c62703d235aa348c2f7061a1a42827c35f07a1412630f84ff099126fe4df85e2a08707fc704503b805a0e32816c42309be023a812ce630752397a80ac35507190d361a68417072d404e2d385a314e5401e00d900685f30a9c17c500980fe01f46f9500780620e32802c0fd209204ea724c1971c913f3605a8fb185520b8402782b8858f016402d82c69f5f09c40fe4f9589463632551c62b15453e0627f811308d13df62a78580953b049c7e24a938c260f8c1ec83591cf1) (ReplayFast.packedGroup 6 0xa0c839478d8a0a1e32304cf9b097a182463050658b6e1b9278ec1271e793a8e311859b0b7a27126a2c64d1a89373e2db90329b4316a47514cbf8b5215046e743a780be0f02066c06300c20e9c3c340bf819a02fc0de8d0b18d3017c37f4603824e180c74b49698a1632fa4b2c50b0a79177e2cd85bd0bbd21de180830312c905960b28dd918d23c8a308c6150c16184430b85811e3a424a378c0530de105960b288771ba11ee651e830912d117ae1bb907e897f0dec25f86410cca199c3dc45bf8bd607a46d044e78aea139c2f0442d8b7e10b42ef4f3d8a2611fa3b0c6070c1212fc3b04d4d90021ed46a6443d8bb608ba049c093087937f603d80811bf9057e0428f3d20ca057a877cab504f62e12876c633092231cc3078617004d2ace13d82831565430630e861f1815024e8608092a1c301fc03d80811c2942ae2d98220a10b12ec285847ea0df3cd423e414b82d611f2013c02702954196328861908af116422b803486af0d5c1604faf8c263eba51bc5b9037d27de51b89d304fe27da048c03d02d20242830c5030cde41ba6c3c4f91b0d3ff62d48f7e94cf04f45334f97839e3ff416c4e6f884a0f725f2c45902192e465c88bcb06c22f92002c3a90009016e7cb897c80b3016402d8e6e8ecf1d9c77c4047808e0e42827cc19093a30e208bc0f902d2045a822c3691849384e03f807b1c2540ee27e83630b1634fa552c5b908152a1e5438beb0b5a2a92543c5ab0b522a1a817c425011d408624e8c8e9ad718742d187648d1f3ea43478d6a9577187455d4cc38b46330a80ec30d0e0e3ea2804c01920753fd631186389fdf10948704d15864a099468a4fe9826e04323c8c1d70f21000e0b480029f2f3e5c4c647c188921f02788cf110e653f2e27d86a49f7b0c343524faf821a17327d4c30d05f13e764d684fb18093e5e18689709efb305c27b8c369edf16745fa4f21989616746204f139e2624cc2ce89389e27168c2cd89309e231bcc350415d82ba0f626abc5a91aad3b262788fa882d7144c0b5422f8b4208ba0e5c02f0395000e0c580029d5b14a40d14df78b7239522e3c62f0b8d372e2888fe8870f40841c34dc18c5e3df266cc66f19b11cee282873a809305fc0244c9580f6402259ec44920c106760ce8ff4805b00b459e432f85520cba645c6232039109e2138c8a880b16b464a406580ca10120e5c01b0395323627e8f9c984b141c612482f8ca220ba3a3c4f90e8d0abe1578df68e4303ac3904c5b809e3ef246cc04d06a20fec1c643ad89be3de21d3c60919190e8e1d688d907560e9c1d18dc2875b316c6e083b1075a372a6e0cf110766370262dcc5b1e253546092811f0b9909be3398d5083fb09bc0fe4ea389f20d8c24d90649d3b12a466e8fca99c7338c31e41d389f242aa0d2c4b3034a074a71fc62b096619026f0c5b30dc9131e263908905f12df63138b7c9ba719d414b83929b9b10bc1da4d978a2632da1dad04f06be0ed2675c62919d60f6c6c7c271197508160f482048ebf187c3af44d389ea053426949c5938a18e26abc4fd1aad341630f8fae99e318bc224848a99df044c3464cdf8612169c2234cc3860e111a632c3811b2d316e6e68f2097c719442258d6f0d5d2e766248c4f0b7a3132533c07b00ae037463245258b3a16ac53341598a4a05625b2c61d0c3e2e7a593c377116528665ce85f28e230144842448d889612bc28f86a10e221232506c5491b1d0b6e24880fd0db1074616d82dd04de07424ffc2831db50fde2268cc2834b11243b6847700a20e34018835506a2122c24881a51f2204ec1fb800d10610e6e154839a92e7193c153879c92af0aa430c4955856e0b722f3c5e70bca19aa207c0f3081d228e451895705fe2552451c305060225ca450c309060e2982411c3090606295a3cfc42321c1058e30f879e82bb05740b181a1079d1d9e3b388231419007600e802f0255208e50c876706ba27fa3b5c123023a17323b3c8a314311d963278e9c8ec7102c283873d98b6100a37cc30d16b1046e230811a80e301c420888a08d47013c02581848a37015c0ff824f205d040e0818d0489d30aa41608fee885716a42cf8c3e87e70c0c3b186a282bf03fc0af40a181fe058a024c0eb009202820b5c5050a2205ac1f9842b09d20f242598c2a89d314440b5842b0a0a142c2748c3909622f142178f8b0852324c37c8dd289d311c428581bb0cce0b9c15c860b0c8510ae2598bf887e705ac2598c4c82d7337c2828a990a22142c276861b02d630d45fa8c2707e61d9c5a28ead0b522fcc0ee8c3e87e7125c76484b1177d05ae30d8cdf0a0a2a64238851109da125c0b5842b09d218f43d483f317da167428d44e9892e18dc28585050a22411454c842b0c361ea42588b9907e62fb42a1859d1bc10fce2888505153213b41f9844703ba2fca215c505079224a41e4859f0a16141428890450c3611c4276849708562bc478d8b6d060e38fc39e442b8a0a0f24276859f0a1614448228625198a37743d387af09d21dcc2e08c1d0a62150c7b7416b8a0a337c0b58a990a2210ac258849708e2167c3b2862515aa3c6c6778b588ecb13b46ee830914f207747cb8bb68e7b12c45d5442b89622e620b5c505153214440b5842b0b3a2fcc0ee8bec8857142c2888be308e213b424b842b17da150c6f0851b892e18945708e57060e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157a365c30b178913560cc8fdf037111061ad83a7895e1f0219cc6510a061c8a185cad50c4a1db43658339099e2c845db89990f1e25cc1858baf09f611043eb430b96420a9c3c789990cea142c53b84970e1a0c2c39983a70f823c44087853d1756146429084f520c605bc3678fab2112135417e8c891e7e29e458b8bbe8e1b1e3c4cc870d164129de5db8625199a1dcc63d8bbe8e1b1ccc1d38f11021e0be45d5870d09ea42a24b9c999176e189433a861b174a13fc4b98cb10c6e43343d385990b5242d45cc8e551756155e221855692e72e945db901113322e943128ccd09fe42d448d8ec902262eac234865106c63cfc5cc46cb86721be456a90b70c36133c5908bb713322d643658baf08823f2a365cb5913320e9c80e44418b3a2efa1d3c149029a1a845d5433986721b2c1d3861b16422edc56a8bbf0c4a150c31b87a712e61104289812708fa0d6c6d548b5860211b219cc1b306711b2e19c876d15aa18945908bb7174a0a9c48d84a30cea186c2678bbf0a8618dc44587a717321e742d884431caa2eaa19ccad506721b2a3e4c1271f1e318219ccb2116b22c7c5d7833919a91b2e56a876d16422edc5d28b5905fe1b2c6588d128d9719cc17f84cf177e16743c384f109fa2eac5cc86510d951db65e284d195aa18943b687c909a2133c5db8bc31332168c3eb84fb09ea2ebc7888baa8edb2b5426881270a261f2445a8a77092e1db253bcbc30c4a2edc26785a30c6e37743d38773176e049c0d98baf09de13e45d58b990896434c0a948b595aa13443e48b21024e144c45a849711933e3c23c48b59a262d623e4c78f09a21f74093851315aa18945908bb717860c0453c905306b62cc238bc5bb201513465e284d10e2e2e242678bb715aa2f0c5d289990c4a168c6c644d1916a1f2445a8b210e2e134456a8b5919622b2c3d386a10e123ea245acb210e2e2d945db8bc30b46133c56a8ba50c4a18dc6ee87a711922efa38bc78f0e2e2f123e4c1b319611c5e5908b8906022edc56a8bc3174a29e445a8625173218dc3d387731a0a2efa268cbc509a22e2456a862516ca1c5c5db44d189a21e3e5908303133113465e2878f1712134238bc4cf17862e945d586370b4613c438b44d19592189431b84d1174a2d942678bc30f922eaa268c7a70eb242d42678b9f174e13c42218c77004a395c268810f06b6212453b4ac996ca133c5688acf1592341a3c7cbc50f1e2e268088ba48f1f2edc5908bab174a2b2c3d38301216a196c32c878f1aae110c63b835b021e2e643d3875914f2212628a8848959718e43128ad495932b242788aca89a31ea43d38b65099e13442648c69173635145c44a7794ee404c5d946f9a1622b0c85886f9161142c6590830d15a91a7e30e869e8d0f0834343509389f61f5a839c0531a151d5e3ab84d6a0df11247ac50599a1611e25c5c4f50a022e2a5c6c4f3131d26564ca850109f62e324cac99509f2263a829c47d20a3113c22681db172b075401a41b7818a03540db44d189a22e545c7427384e60612416c1271e7a3184029882c9f5305247d4504d85661bc2724c19f1c913e3e09386171f1d3fee0cf8e829fe306d406c40ed81da0292799ccaf04f61dec2ec8f32802f005c8374faf802e43b20afc01702bd115e00b84569f4b005c7d74027802e009a62dc01718b51e4600b879087ef005c1fb4d51802e354250cc0171431197600b865c8207005c08145cd802e17327acc0171fe11dae00b876a89d3005c27448db802e236a2e1c0170b853d5600b90c49e6b005c82c473f802e1cfa78fc01721790a3600b828c920b005c482432f802e0cba767c0171d9d008600b80208737005c1cd4f17802e4142711c01720990dfe00b837e8873005c21c402d802e00b259fc017167d1cd600b87348d7f005c35f4da3802e3e926d0c0171ea9353600b8f5881b3005c06c4035802e00d2685c0171e693416434880099db0a0c65ac30706652e562d485a31729226e5e08b97044a226c5d6495992b225fc1848a5a94ef16ac2d18a7698d313c427e8b8a974716ac85848c98a8636ac22e8972916b196c452c363111617dc2fc87db19350f4627e83631b4217dc2fc87db07a1226e2198f169117355c666486986b6317a322c4a30c89212604e8d5d030a0f1471148378b56167453a4805894634123adc75b18f51f7e7e18f1f1d31155e4b9855700491f262788d068f0f18943eb475b887a1dea3aad0eb04911a361e48d4c8c8b355c67644d18b4a16a45d944cf8c962efa1d3cbaf067312a448d42c5802e439a112cba31ff62ed2102c5051525079e2da81be825b16c40df40bf8c9a134202ac0170246414a00bc0bf00aa0b9c00b8869017e0154338864481b717d42fe868c819b16d4109405580aa2012031c5a91a89015602a8d0a80c3339c3d3405580aa12c41d3405f8cea1f2a02ac7df111631a44648055114a13dc25480bf106e017c2968755021e3c6a02fc0bf00c6018428c80cd0c661e1c19b822480ab31a445284f7119212a43128f391b461e9c3d687a50f5e42d43718fb30b8214c442482a703ce036c02f805481b704b40c982c480bf017c65a802480ab1f24209851900c2015444d851d08a2133c24a80db0c5e01a4073820511690c4619c866a858716c43ad41e7854e079c18882c2a077128c089903a857f364415f8dbc9f37) (ReplayFast.packedGroup 6 0x1f4a378c1270de2180a663c34f01752ba627d8e568c1f1f1430780bb08fa1fd484040db822613fc06d904894d316842cd8a6895372d1c17b8ab49273192c3128a9b15d20cbc2d08939198e2952871c64b14d22a6c2d0832ea1171e1c0db89b096ef182c5bb4d63860e0c144a94cc7861a331a4cecd631339046e307811a8557185c15544d18c6a1342303c60721150c2e31a830a8d1f0bfc34743d189360f42048c0e10121418625b906098e317d463843f78fba0fda869c7dd21a52aae3ee8aaaa183168c63541cb8062072a7d4c54b1f5137f603e8dfca0eb186c86044d38c9e134a1f9c64f07e5069631581a48a37038c28d473785fe1cda5e3c501178d0cbe27b90e28237184c1974071875201c201fc03f023531c63298c7092f319cc83a4119828604624b0c96106120c044bc4a538606254a4b0ca5306062582883c6251fa54416468830911d922864508982961f44145878303130d441618382ff12f1341e2d987c482bb05741ee80d50f76341a1c8c69d00a20e425f3c1db17cd440e317844909621b62880d09d0fe93d662248733167a04847ac4b2d95c214044b8445d8c36150c591845d087d24364868b671f2a2622574cb6715d2304c54882f7165943fe09e8e82a1fb303427f89bc9b930adc6e4855ea1f730d427b8c14a1f3303427b8c2c96d72dac27784f513751e7e006879f0929372e30b8dcb0555355657284f715e52f663c38af2870700c46aa42ab85562c5c1c18f169367305482489c293472f644d984f313452f6627a850117b142761be836b162e342c84e4b6f8c5e112416d877e96170c0455a4945860227524a0c941128a0c244e5484986b621224bbd0f912ee0c1c58549b7936e0c1c5b750f985fe0c0c4c245778c3615dc7ca4d05896a3772504cd05142e13e45044e6d87b639b468f50f7982a2cbc5b48c9d152943d62268da0a1db144c87643f7824e0fdc74b41598a3e0562077c4b50dfe03bc68d42a384860a8a6c7c3db1b1e347a7efc1dd150533c62859042836f1bd40db83dc966b12c467849b19362140459a4ddd88a2147c6804d6389de267a5e6cbcd135613f44d14bcd89fe14045e64c4589621dfa528c4b503752936526830505fe2942540cc45150237725fecd63179213cc5fe4aef95de2b925cdcfdf17352fbe2d08beea1e7185415582ad21e30dfc45950ed824e3f22608cc0d094624d25ebcc11094624da4afc95f17ae2612573caf509362b9a540caa91501027e025809e9243300449050e786122962869c1270c060ae41be836b1e2d410e31784b108920b6c7e45027824e1e32700cbed09fa3032571ce0115b213f45714e0189f213dc56b4d8796ea13dc5b4415982b2114463a8e009aab114c36c4b778c2e409a55ccafb09362bb251fc0551e2e0ae220fcfd9083e29b251eca3f060a0bfc51e4a3f95720c0451f4a8f951e13ec2808ad89297361c50584fb1295088633982211a863e9a57ec59d1561291657e8a430b3a291257ec5a10b562bf2292c5251aaa2dda604c4bb0e66431c1e04b5f841a2732592c5a1187d2b7656e82b88b9317242bf49a9894626a256ecff720852a3e4b584f912d92a365478a8d0b4230221edc62f07b51a1e1538686955316b42cf8aa895032fbc56e8a8116be0bdc59250cd992602ea862c0eb049142f63178449095e0b6c3994aab8a26049c3b78aab08f142a60ae879897272e4c537859f14e92e4e2d085ad172540f64cc85011731407627d89989763133c5d7899920f229e241bc83714e616845d84ccb8b721b42619c549199526c64d884f313412f5e1848a62966b13d45eb4b1196220bfc1828a54962329a41808b1095ef16d472a4a9b98662dcc57b8a9b05ee2cd2809c309060e2732808c4ff09ee26ea4a0c30306022502805c67319813f7e17f8305149d0bde10682f695df13c45774fcb8b9a15f2723c5611c8d3ea61b8907e97bf0404095426197be0982373c4550dcd332e1c0907e9807342c23b4bdf8b36169c55449399272168447c4b0d961a2f7c27e8c02988b192c623477d8efa0dec25d83c3a18e0f0a555c44f1b411e462db8790853b03cc14e4a1b945213dc50d4261988a16845554217842e09846654295852a17b27d1c64f165d3e3e31885c903ea15f204fc09f20da4152373c6330dcd391e23586189b5734cc1244bcb9b42152c1cd47638ec6354c201495f860a0c1c4af43bfa17e0efa5cdca6306022c2a586c4f709f22f2a526ca6506022c32495cfa320792486495849b1241228e4518b9b06060c245264d8d8066007c0f14d57955a0c045a04d1388921252683c6b3084605720acc45102b10576225850502ba03fc1ec4d0589ee13f45054cef89620ee2666c6190cc611e21e5c651089618621c3c3cb070d31a60a68e4680870df41e1804308f53186183907c98ab10ac5f64be5a17e0f025d9c3e106f2026c205402d803e00b253bc2b914ee430a5d3c76b05712c5e0948b16973f144c3098d5108f12e6e18388a2971b097c1ee4577860e15da3e0cb3d0f812e2e2d88a1904dd1f061c687c08aef044c2bb4b8986d600d25b2c2e1153922d632788b49663430c00e81371f5d2c7e28f8c54962f048401a4ad183e639aa567c15b17c92b2e22b84e89593192c61f4a7781fa0b724c9c307209125ce2298f588f1f2e2c5c689928edb128c677470d86c6)) (q (ReplayFast.packedGroup 6 0x2b120dbc1c5002a12a42558021092e2b1c0db8ad5074e0d6c30d86c719e2393c31c8b230f4e25bc6308ada836f192c579896d036e167418384ed15761f5c1ad862316de2bd20e2c015094610b40108aec836f2bcc566859d208632dc0e28af4804306dc0108625088218e43d387b10e12192447e8c9d1bce0af44704441921e06de2208015036e128c39b8b2e888300542518b69036f0084312864b002a125c30d81b70a8e183c34a85690c721e9c3d48e410e561e1c220848d1b091cae2d0859f11e11a563078547036e0084312864b002a23b446891050b42125c72088931215183e4f585468ad30c1c18288ce8a8f06dc2a34441888241f427a891c8883235c6a288d2885b005424b8635088106de01086250c96005424b8635095612a40db842d0e6e15a42858e41107e2e4c3e48959091a1e3c3eb45698c96125c7208a7d163a0dec41f8d9709da1e1c183830512b910b60db8015095212ac0108625085a142c41f8b58885b192c530842d0b4213b428988a10fad06de00a84ab0042189432584970c6a186c31c87a70ee611042b483a706b62004185895f074e1b1c1b58a7f036e26c426445698c6a005424b84410c4a15a431c87a7095212ac010861b0c1e20dc5d8460f8c961b1c53f860f12be2f745ec460f8c4a18e43d3864b16460d6c65b84ed219e1e1c183895c8ad3005425484ab0042189424b861b0c721e9c3b98569074e0d6c4008b7a8ad32d3c3638fb716b6228483e89828043077401085478a8e24d2010c1dd002a008425185688043077400a84ab0616189401086390f4e1dcc34a861b0c1e0c1c83e83a70d8e0d6c4008bec8c1f189431c87a70ee61a54307864b0e560e9c363835b06d634b4400908a8e57189431c87a70ee61a54307872a8043077400a84ab061618943078695004218e43d387730c361e7483e83a70d8e0d6c4008b5c8f3b18e43d387730e570e9c1ad880112ed008601089848d2b005434a84a30952301234ac015095212ac30781dd175e189432586950d8e34bc3c384ed17ba36ec65b46958cb240344db460f83ba1a5430786350de23c4c3f689348de315bc1748d348d2b189431a8015092e11040ee8fd51241183e0ee8015094618d424b84410ad330342a3c6251fa913662518b688883144c09388c8885b20fc5a7402188822c8a00ac01500422c0a110c6510a0613620accdcb0571008600a802119aa2d1206dc6030de100865c08015802a00842a3842d0c7a1ec432480db13be056413d8cb512e105664a98ced148d036e216863d0f62192400a80210a8e18d4174822101b61b8400a80210a8e10b46b18e2510f5036e2d7863d0f4e358c32589c90b42036c3078158844318f43d88649148a08842b4827b070232d44b745699156290a2a3c021002a18d4174842d13be151c14d856904f63b6a2b4c9ff148d151e31a85470b4229142cf8a41149a003a2a3c64b0c6a151c30185af147a395c0078a4d1a6a1da457145478c961bc452583050702395c6aa8aef15ca194427e8f3f15b510b600a8ac6870316844554221915627720acc9d91326250a06dc9db15d2250a010c1dd002a18f43d3877318f62bfa00ac6250c6e1ec43248221002a00844e5890f01b6237418386ed11d5036e31286370f62192447486e111f1008600a802101b6272c31286370f6219240ac8283196a05844b341598c4a18dc3d88649031e275206dc0210b36005488382210c4a18dc3d3870913960564451898d01b643da0acc6250c6e1eb42b487a70f5218d4174861b037605642ba90bd13d9056632587f9128e27348098cdf13ca13d42da838113de07643c68c25162d008611086250c6e1ec432489cb00421cdc0ac439d8a9242ba0acc9cf0dc22952010c0150442272c34a91070c4a192c4c48a6915d22dcc48689f50c6a0ba43be8b5500d61f1200ad107044218d41748015004205640ee829b13fe189431b87b10c92063c46f4159802a243a010c015044224f200ac2210c6a0ba400a802113960a6c4ff822113960a6c00a80210c6a0ba476d827f13a9008600a822113962a6a00ac9391502441c11086250c6e1eb434585690f4e18d417489cb053629a45c289f90aea27844f6801504fa21545ac802100d6007c7c28da8802b18bc325863505d2186c4058a5d101a203c52d8021085a01ac018801f068e3e140ac80bb1b66297c4b9839d088618ec152872b022a04443ce8547002927b614d8a6504fa3b6a4f0c4b51b1e3b6413e8a649397077488349399502441c110863505d227840ee829b127227fc54089e1220e077449c86250c6a0ba44e5907b14123d847d4802092730884588893893c32a0488382210c4a18dc3d685690c9607745348b0d13c215d46c78b7e8db3130c36c49e193e227b44e689e1065f0c041974b0d96ce2c448714a81a20e27ae31a82e90c07180c3ee8373004127964a3907d13d5273e39b89e485ef12bc7814221a20e07742d7822105ee06ea3e2c733095e42046da42f7a20e18d400791070b5e18d417482f71a6a1da217bc63505d2441c52690d303ba189440881d91da239b464f8eb70f8a0bdc3f589ce949b3ea484d8020939f29345868a8085ef27a417b89d493970bfc18289ca8f8b273c0f48b5f13c10496092811f0e7d183e28587c50c1e331c6985107a20e18d417483211cba3bda884cc5f120a) (ReplayFast.packedGroup 6 0xc1a28199037202f47c5814b1e363ec415486f302f23d9c2248831040a2c620bcc63305ba071c7d7414b8cea000c26a83448073094c33d400384ee000a002cfb719620cb2001c0050366000c002890d007102ce72684c3074500e600280030a2a1b5c17380b30296130c89c84490e8223bc7fb8f55090200e41ff83f903f100e600280390005052e0598003000a3edc477817881670b9c00282e100e3393426180b280730d047a74003867e00140a580030072158c80d40398006052c00286d705ce0b8415982b703c207642b185610446327c01c84c306821b9201ccfb719620e2c1a38e651e5a3bac6ed8f251d8600e40ff8070831b399487f8dda800700140d982b7000a052c0c683f705ce0b842618cb103c207640ee83a3080a086c19b81af1cca376c051813d1ff6000a0c6c2e7001d052e00286d7029623c423c8389200e1ac4093818d068219ac15988db0b86091c24281f98e7609ca0c6cfe50295001619f8004822f3cac2c68ed681cf11cc6a040b387461b2a02cc309011a08da004c5230a42368a002c27700120adc17382e1068201640ec878b019a2bdc65884c30e26269c34b8ddb1dd639947618f251e5a00e40ff8411000a01c42b98a0513fa238c4a484450ed901661a0800905661b5c1708059038e32ec64f82710e26035c31785c71e823fdc05a81f904b2012c350873c80b30b9c08b834100120adc15986d705c20fac02c87331e821b2c059805302c902ce464816480b30d0419b88711f1632b426180530da214442dc83ff07f23fdc10c8215041e41bc87081c1090201642e786cb04b222240c6841901662124812880f1d823ba4740813d0a3502ce6df8daf1bb220dc6d38d9b01ce02ca1f5c2e705c223420bcc0531191045e1a08cc1001100f61fd8d090491002615b80090e660cdc0bc803d0cc218343d0800c807b05e40ec81e1001219dc15986d705c200f464f8393022e14e4391856302ca1bea0bcc2b700121ccc1c4814b85ce0b8446740039dd63aac76b8f0f1cca000c71c4065940a28044fd8a031282322a004c2b705661b5c17382e10012130c658832d10e232ec03281e103b205e401e81178d2e1bea032cf8b10e232c426182bf0bae421c03240e383c202e60ec803d8a92088a004c2e1066e0d044388f8b1976052c00481790df605942b190630cd611bc34b400982960b844388cbb1f160d0419b82b705660b9c13b83eb043e07540ed90870b9e242c1ad90070e422f9c482820f0d1a11bc242866b0e7608fc07180b9111209647258d83208e10640c9803d022e37646ef8daf1b4e366c0048dd487d73f947f38669157a242a0a5c2e110e232ec7c5833708920adc159862f1b8203dc1ce83eb0f7a2f9c0a547bd88923e2c19b88711976370407b839d06823f94472908c8df70fc43fc8a071dde377c0ff8ec48d1b1e6434b80e38ff213445da8ba9177a1a345cb406d8cea16cc2f94065871232ec19b832b1fee363469e820f07ba01b436580e300ca07fc37d477f920607a449b43ed82d61dfa1f5c47b199a014c80a42bf87121ef2036cd9f07da362415f896b11fe044c56b40659222038c48c806d00ca04f41f589d692330fb415f89d68447088c4b9803487d70fac5118e5a92170594268891715a6242c79b8bb891cb239423e40b9913637647868ee91cc63a0405c8ec09137226c2178435141d226e514843114151ef63de889a9227244c475491789a22812489c4ab094e28aa488ce7f12c63642486c341053d23be28a83411ec911e6478838920121ac4093907308f1101648889171232244c471840511dd226e268889a92172f045cb8433175923c6289851507111c4e43881f6822f1c4c035880f022e3aa2474c3f102ca23863fc8f068f931fb436544759e2e1f221b7c47506de21bc58b480d901a1b2a46fd03f101a281a1f6cdc51b020fb46eb48d79e023be41f68e2891a7013c5ef48d18d2e1b2a467c1650d95093e028838e842f072410b406d90921bec127806c8df73b8c77340e381c6367a145c04f1ef6186462d854b03c5038e75d83af1d7d01b607181ff05161bec03648c99fc60e3a455c40b085122867ed8fdd068916362c68f30912700c400f812a90f73cc43de87f890e3030c06981b890ab170c1a881d9071d212601c80371bd120fe6bc8d7f074235ea41bcdd51b4e16346ef46d785c21b5a407c3a91dca3af472f8e311cfa3c2c12881ff14cd20367808db7075e3be20dbc47306de06da405cf311dd6177479647f998ba2f0a3f6cdb719063c022a7c6150a9e15443e4cb1705710ed621883b48f8b020c04484028f470ae40278f668b17162c860479d89f213cc28089ae8e6f26b427a8bfe87b319cc5c54021889600841a883d88e5713d4279899e8d67253c27a8a208d2b1ffc62f87d30392170c63a8d088c1f0d6c5e3456995da13fc4b84557810e020c6334547a16a155a012cc77004a043c42444418a0a20fa216c00f0cf10af6636887085573ea46d041c5a10a075484e41b785560ae2010c44b0f461aca00ac0211276008400a84a3182a005425484ab004230d45df83a706b6142c3638cf1107e2fd46238d23187d00860108903004200542518aed038a005425484ab0042125c0db82bd085a142c41f8ad4885b3904325896d159a2a3c56c830706f6167c5b787d70c462bd215ecac30efa))) (q (q (ReplayFast.packedGroup 6 0x136630a8fa489ab186c3cb44d1a0be352c2ba446f98d611bc3b84485873e000a241c363197d11d60ed81d508e912060ec847088f3168434344718e7e43c2237cfb316f9117e0a6868e884309f44e244198a0e0b0a202c12920dd00e613980391d0d0fee1fd898b06062c4a1f9c4f507e5089605e8076841f083c11243fb860e0bfc4bd43eb905e34ac37a43df834e34521e3c5ab12b50a360908129006a1a74146439389b2243a1c5c5f702b10dbe8088f9c855b1cdc27f82ac809b188c3128ae680730134145401d803a00e21a3c61b0946110c63e432d8c721e9c3eb846d0b462ad218ac4fd1abd0afe04e8369146d0ab627889b485570dac58b427188e6093a12cc27104b1093e449824e851f04a40cc428d8252300a00ec01d0b4623da145c27301460304191427186020c14589425994ae0bfc5354237846e13dc74290fa84ab194434c4163890e058c3a984eb08bd091e59b8b75061a2bea11bcc1719b6305210dcc170b4e2a5210acba3171e16b4539420f841e085460542198f0e2bfa10ac35d06c22faa107c35f06c22f420fcc81b041a211a0dbc3e3079a19a46a98c208333342c880419789f62f520acc61d1f3d037e22187d881730c045a2406d86021d7a032d04f127d00e647c801d8b4e16ac49940059c9e18e2001cc93003a06cc01c801d00062a7403282e50009019601c801d00da01947af800e80cb007401c8f1b00da019433a8181191102ce24182dc80db00e4319801d00062a741548fb101be0774362806d011235741728cb1016602e2036c0391f620aa4319801d00062a7406f81dd0d8a01c47cc82e500d9037e00e80391e3604740018a9d01be2f2c06480cb0ba20b940448c591962130c0ac40df807201967d890a100c902e6433886510b2218442e83151149019601c8fb1055218cc00e8003153a3c6c08e828b016a184c16e84891f820192036c3f11962130c43d4039803a06cc01c40058986001201cc03903ba000c3f0806d0d9501c60ea81db147d01b600187ec8073000c3f08039003a000c30180de8073007400180390572049c3f084c311a100e630582b5209a007400186b500e1007613b801d0cee000c01c806d0c660aa47a081dd0172430c3d18455078d02e65f383a680db007433b800300da0d1401c863305523ec478d80b905ba071c0cb82550a9242bc5ef4197807218cc00182a9003a02e47e682dc817318cc1548fb10f4611241d388311ef615840f1406d807218cc154801d0cee000c19d81ad00da10841d38f4103ba2f9a036c63305523ec478d90c317be1e8c01482dd18a2152430382050a420a3201cc01d0cee02e40cc839300da007400180b91e7e06b401c8fe5074e065c56e4199803a02e433b8003052608a40d68da3007214840cc87cb0a72124a0cccf3f07be3f9440640b9803a19dc00183df01723d040ee88a1033240fc48b81b707121d9a0dbc4af0d2d0666001801d07be02e40ee86771e8209143e183891019065e30b860b078d02e605c80030572182c30b801d035a00e41e340b9809e0ad4114801d0006065c06680b911d2158c3e18d40832f0f7c6c68add0d9612bc0db87c0803b000c05d801c81b3198c3288661001a418c455401d80061f8406c819903ba007431982a91f623c6c00181f90d8a1f140cb41f981b206640ea801d0b7218cc1548f1b08921444090836f122a07e20ccc0d91f623c6c00e80030c660aa40cc844902423dec145887303c508161548adc82b3021c40581171175052e43b882312f503660a5801d000603643fd81590006007406c87fb02420aac001801d0a220b0c06c8c9f040a06de0db8696840b245c2688bb90fd62b4a0fccf7b0516236c30c8c5b0b720d6420041b7836e059206cc511089218bc7bd80d90c220ae485781290a9e078c0bcc5b910dd03663c582b50739007600e82e501b200740fc8f1b02f2000c0fdc3f111c107e600e8fb11e36000c0fc82a91062153c0bc886c83f304ac0148196803b000c3f0801c82f305940738696803b00740a5c00301bf130c032ccb11e050076001801d00ca1fec15c82ad01be1f2200ec0d900ca007400181210296077462c817882970364032801d1fb6242c07388d080cb000c10280030252048415a906f073a4024406401d8006007415c82ad0c16185c0a586d8803b052c06c800303f2266c2618cb11a8200741d182bf03f6133c0ee903f00c907e6317814b01b2130c65882bf0a92234a0a5c0d9000607e415c814b03ba1b2c3088c9f207e226c780414b80060ae41568229041e052c06fcda101be19a43b7420f8006081630882b883f30ad4090812901b2000c0fc81dd0fd241bc64f903f122e226c4898f2d08e6242a0fcc003024204a406c822920de05e60a58da106e623a20a5cc9f1fca242a06cc0d900061f8206cc6750006052c14980d91e363ec4154863302f2066626187a318e62f7a0cbc4c3166105e631982a9089204847bd828b03c6032c2d7839d157903660a582971f12052c149822902f20a3c14b80d9032e130c59f849282f33e2c0a5800308920a5c1498229051e03640bc82b90c16065c59f849482f3052c149828f052e08a406c81970cea2cfc24980e708e21f2c467414b8cea000c1a28199037202f40bc84c30892052c78d8fb1055218cc4188f7b024211c42a7873f0aa632246c641798cea) (ReplayFast.packedGroup 6 0x9dc30c853f1045054e3a086130a7e1f745cf8d51092e054c1ad88239e8e18f23a0c4490e8211244ab85688e8316c43a0865f04ee3e4c2f9480f86ee003a406c61f1a9d191e190800c8ba718ac32340e584be039467085d2900b091414d416599260592401c0d718a51fa628587e1800606ea076cbb701da2e62321c64303091f6e28990528fb3399c069c0d305411f260c6813f0286364a3d1c2710d2d0a8607982a08e77342c23d470580ae01746d941f983f222f20e8cfc5009e07640e8839a8d0b1a1413d8fba8d0b274413f8a2e85871454161454b87e20cd2092c37b024a15920efce23006a009c067855283a3184c306854b03a1075e0eb81df006907463198e2303a200d2329d0c51b55190e0ca8e668c2f18cc34245538562194a202c62d0cde190a1c3c5af0cea0ddc79443858b4e315c757437186e20e14711433d86b61a7a155c55305360aaa16ec12108090aae1f88b9d1ddd06068438fcc814f18cc78d82a905b2029c15585b302fe0604811833c8557000c154863305b20b7485f8f1b1f62078c6c681cd1d9e0aac38283e10c2e05fc1c34617855212241dd42ab8cea14542d88c84814f0aa431982dd05b242fc78d80031f621e8c25884490d8e0aac843873b0d5e029c01986168f8b28ac27b8a1c8f8718b425986468f3b193c52c47978f2e285c2788a208f2f13bc50a41638c3a058a342c2b10d0917f661c84f7183117ee221831482c7058c2fd85fd0fb615623b7cbf906c630623b0c0ed1ec5065e3ce81968c2f1bbc1c341978ec2185c0cb476d9dea28b2380ca9f09ee2a521b2cf3f20160d9413b46fb8ca22b2a359d0bf04ed194e22a8fe88a37021c041824886f3026c1bc8a36855712c428d8449009e0aac4018f8d19d109ae13590df05b115a60d780148a8f145404c8cd686eb112c6e441af804606cc001802321da11740d7863d0f4e1dcc63d8568835f008c1ba8003035e151c1a083430ffe07540ed8087147e00c48844547813a16e428a90951bee408c00687971ed609da22ec6fb1ca10dd601181b30a8e1e943d380230006194c24b845d06ea3c7222ec63511e62ae420e8625054e22d4082858d08ba43ea329c0030d8e151c3d3858d0ca61c043598a4a8e031dcc63d88b516891ace3128fd31561194e27b90fb07022a7a2c6c77318f630522a3c63d0c7218942a345738b6219d47d0441d883a163459445698eda2fd22a3cafb157212943638ad4865b16ac0ac4023802a008c001832d0b72151c2fc862512e21b1c2b48aed0ae62ae431e87a7216a119408989028ae718943638aed0672240c5608ead0946323a2a3c6390f4e1dcc63d802300061b1c31c87a70a8e0cb44e190fb210e312c6b58b448a8f008c19685b90a1a3f544e186b316890cb638085471faa0cb22a3c5f70bea18945258afb12e215cc2d584fb02b10cb600180230d8e25843808547065a31c43eb9011135a424c602432d8ca6195c19645478e02008c20c89a70a8d1c8e2d586b48a8f18e43d386350c3a2a643eb846d152a23cc5258a590a8e2a5a380c003004619dc380864b0b3a13747ea85f90c4a25c42b98aed100a240a26ec37512d21fd484284dd213e100a380c00300462ac44e18e0b0b560c2463887010d8e3052380cf9512751b462528ae88d671c8c19c8701029a309a0ccc6b309f62532011c02303321964368419983321dbc7b78023804606640dd476f9b0a1ad2011c1990f861dbc01185f70a8618e449d87c518951dbe57d876f1869008e2d480231942189425489028f8b12a42a747c3a10e16a40cc87c19b0a1ac435a46d195c218947a4854317e906660cc8ae10c4a3f545fa4199802a1b4431280030b52008c31c85430f4e1dcc2af835b06c61f0435a896103aa076c60a88c303311f065e68cb313451b4600185a9165a1ad42b981d503b620ec0cc86d08f7b0d8c673471b9822395a233c36308cd1c4e30d87190e361c4c26447b98a021ad23b0c79d13390f6619483d880431414010475385522dda395c6730ea5106632884188c2f13bc39544bf8ec212fa0afc61702bd1bde2d286f68f570ad48264797803e2eca3abc4f50ead134e18184d28f172aac4164787896a1dda3b7c5431b391db661a83d118291d9e14990aa8d6b31c435a40ed86c60d7c5d240a581da4154052475f86022a9a3a9c50320e11cf63288c6d08963cd20e8c13703a1049630981251d2d1cee85487990f6e0d440ae473789f21eaa2e7c1490b9d038632789e88127038404947219de23bcc1d48db08e2717d465e46fb89363faa379c6330c321244167800c8dd32a541808b2e8dcb134452546d98ce6425a2bbc4a30aed1b464b88aed120640ec25185f711151ac635890e712f91ad61c587d68d630c0418189668d331194597468d818e3c6c84c428b8c1609cc025828a8aa7154c4fb467b8d3a19ea343c667152500ee05b803b0491154e5598b831566154a118c27d046110862d384208cf73dec374460b8d46386a1bec7dd024e414c1be836b1729173e15383011eed0bbe3ac878309920bbc5f042a380960a8a20ec4a908390bbe1778f4a8b8f171c5e785ad1521171e2d385a514f50fde2588aaa8567180c55583f70566391a026ce57009a1f5a2c6c4a3120d15d646a84a9135115ce3dc830114a5154e13e8a6a8a9f1ebc2e081d28a3731b43db82ab0f31)) (q (ReplayFast.packedGroup 6 0xe4407385b903de407a073c5b90176103a048c01b005200bc373827101ce024415b90cc86e342fc05d409186e215840134087898632c404840858112021c042848f107a3bfa164c3bf07b6152468f86e70a6603041bf82c905a2031c4178d3709250e0e2a0832c85b706bc49042978c5e0e0a135c369006214541eb8273016e0eea132cd3f0bfe119a061c0c3018a0a5c82541fd95fe1fac51841f183fa32a41a241c3830e1c820c5c07701ed00fe230803f095a138c35b4169940e2f0c13e8ed2805b0aa47e2802d08e9054632782ff1f7904be18386a91969045e22482da81f70bfc37640f98fba09aa048cf0305760214043808301123aac76b8e3901223a0c16882cf1d863c3c82081c30316239c73280f902d204bc0a881170d92420c132856703e102467818091056e3992048c2bb010a3aac07d86bb20ee022479580831c720244796454d8c3a1a9a29cc5a90f7903762cd80dc897b049c304446b897a23d20e8c65d03a10a362248f7b0519060e859818285ab19bc16a430b8ca20c2a1a9c35308d5119e27e846686fb144c1be44e789e6139a272c30509c900de01b89788a67154456842bd857a0152177c64b05dd00f62dc803c8907187424143478c9a0d1a23cc64b08f1139e2cf858682df0c1c0b744e58b4e1cc2240c1e10901117e0298854889f0c1c2bb44398c060adc20bcf750cce38fa205c4330e6d02ce05986ae851330bc57c418383060a221f4d0b50eb200921cac59f18dd0db61b68826870343bc51c413d9ce636bc09e8e5286df0c645d0840a869b327c3f5433b85c618b41548ba1017628ca16ac671048d079e1bb81e6853f04840948480851f150c34f41258b5e0492133c50b0349023e08985c480e716bc33980730a72350c133828f0cd6325c047428f84ce19cc2d780730be614e419d86dd011f023c00642678ce616bc03985e91a8617cc29c81dd1f4e06cc36e906d04ce3efa039c5af0ce60a3c2998a190be617a404480730bcd0a3e2d78673006e17a2133d00f001a109483142658192032c2ea425795c210cc58242378966174a0e2c1c503aa0a3a09ac1350c0a10e20e3c6130ac211f2012c4430049068664f8eb682770b8478d817f0c4d04c617080c081bb16f414184e6818303741ed90bf017607441cf80dd07b604c475b80c10196032406e83db0ba904c60448eff010638a443183e91e01037685f839f038e04c42b38e6d05761c1409d8085010e020c0448e291b6e3b4477f8efd1d3e03741a684170e5e41747c180fb1cee0b5477b818b04ad04ee0988549038e39b485f80bb073504c685f8c9f183e032405d81d0821b188c13341079f1a124a060c4e51e0d011625c820b0c56197c02284551ee6041c30c856107710116104862b0972082c332810d008a31cc227831f0ac9011625c85d3021a01147b580c105c604ea086c4b9078101be06381a1021a00d2008c3ab00de1a4c80b9031072a0044098418984ca062202ac29f0702160c87d820d08be0154348827b046e0dbc50d423780aa0aec11b80150f890dbe7a885b10b060e0402a90fb041a1a4413d836f15161e5a22fc38100aa160c14f827f0d22083487d429f846e361a02ac45f00aa3cbc11b8d870eda43ec1c0858304f60dbc7a8821f0ca208dc14d820d0a9a19e414f8f7d0b061a1c87c454d8c5a0aa41718f971d8d01567978f5f00a90e0659b84f7165d01567a882370b060dbc27680550bfa43e422e838121f5015663185b1001e3ea44078b270a8e1534342805502b6066c63a42379ea208dc36a84ed1e5e318c1b782e105523f143b5882e8dab1b540d7823721f233cc00142378eda08dc36a8f2f0cae43e422e81af19420aa414cc53f105d08de2768f2f0ca2017c7be8f2f09da194402f82370daa160c14c87950f5218f47fa892c8dab220c2fe468784fa1d6a313d01f068918561f88f068b073d44797836f0e02076c04e8d6103aa0dbc88487008ab333cc007445f95da13dc57d43a390d21562185ccf91f9d09ae289812720a5025604a866a839343b400140f385520b840e4863304d500de339853d01e62f9401b83991f86000c5ac850f1332140c5038ad517562eec22f8b20806f2f9407980371789099e3138b068127324c0494037806e03ce1cf8c930d2d024e1cf8389074500de339853d0cd217cc13786730a7a143c3a0866312ca175c294826701e62f940018c930daa087c0ee81d503b60e241858003055200dc36d85831ee2031c01340379c523c046db8f0511ae00dc2098092821b184c30a810c88d711ac1c7453189f614c2342c73f20fd136e5928aa680ef007c03b827681b3000c1904077863201dc0628fe101b10f8e649827687bb000c00a42998b4e3aba112c68516f227cc13e8a628033006411241b78b5e33ec1f085af19f606dc73785ec836f16bc67d8651036e136c1ee866b0cea077409a41b7853216bc67d86131cf21a1c0db42998b5e33ec737829880cb117403242998b5e33ec45980890bd20f74333867501ae0314211802107c61e8422c87910531023e2d786730bd2109442088b30db2023a3ccc00305d11d060758d328923199445f444f8922124c2288f8c82a715a431881528073144c3cc8ff91e7a113c01c4153824e054c28985550e823fdc5f1828a8e83049c2b482a90fba07543ed81db1a160d6c7fc8497069e) (q (ReplayFast.packedGroup 6 0x3ffc2608011007e3a1c05481770a1e3a1c040807b00fe37a40d8831f023238546be8269026a050c7028e2103fe1f32054c4c10cde02a208cc08100f638d4054d02d0a7900fe09b8fff002212f445b84c1073e000474c90330a1e14a40b3807b00fe05d40c28de9033e00fc0548e19039e09b47038e3b0ae238ba054c07b00fe02a47088ded039e04fc70187cd03d21f42054c461111900fe040807b1c5a38d46f7813f007d002e054800b00f601fc6ba8e19023238420bac4c102ce02a4005807d00fe01040bb81410482390c7498e8f023236520a0c0a9001601f40408174802313047ff80012066143c0b380a9001601f40408cd9042206c4008814102ee0ff405b81759d4e366472281191d4905060c2840304d60eb2008c5b107e2020403d83f907fe0c7c71a8e331c6e37a46be8e210bba050c49e4001a06600440a0800102fe0fe40ba8dfc8283004409381232066020403d807f0ac60e241c783f907fe439470a401182ea0042058c0b100d61f5413d87ce816301ec41f40ad80f638746bb83a51c3d012603d807f099e213c4098a0710b6215c182827b215a2032008c011192601f403d807f009237cc6fc8d730362073c09a8df11bf637d41d281ff140d01260248011192640cc25b85b1042205fc0ba807d00f637fc6fc8d731bea0ec40b4401189820f0a000c66f09823f0c863804902ea02a400080b1015a01f403d8dff1ae6094c6f58141002237ea0cacd090615033e06780d0826f232c33882e70fc60b940f888b710721fac403406180c206542d581a50f4e1dcc0cc406180c215a40ca81370b56087c15489511a922704318819b131a228c35a8b6b079614fc39c419b8d8e000a030c5ab043e1f040ca85ab03360d6c03081a59fda18f20cdc555032a049c289821f0f1a3fdc14541998a26049c2af835b1955065602a85ab0ad2066478d810f032a0c0420e863d19421e9c2ff90b50d3106667ec819580aa1c8a09bc167061216ac10f85550d6a015427a84fb026e000c0cc81951e91066602a84ed0bee18e43d387730abe0d6c65b4137861216ac01186b509f613d402a8d491b1a04dc31c81958c422f8c0d1413789f601542d587a70f621dcc324855b0a7e06543708981026e2dc20cac0550332289c09bcd6f0e79016602c85a9032a04dc18487b8826f01644dd85a909f204da0cac05912ce16a4280813791461ad202ccaa714622dec4de827b0dc23ee402c411f8b6217ba073c4af0e66006407382530925039e285802f003212bc72083a71e2230f43238537110900be073802900324204017847311a100be05e802e81cf1ccc063c1bb017b00642248513017a049c39980c70c5e039c724819b0929039e0148002818f00a420d80190f32049c2248029018e3fe474b834f017600f43f681fa818f049c05e85130e66106c00c82e91c92066c64c82b8817b049c0148003003200a40638019002a144c7ba82e90e660c840c38d2901ce02f404e81078c860a1c87587fe81cf144c7ba8733005210b483240c78a263dd400a82e90e66112474b801f06e60a1c0ca8f85064e070c36540bd88923a5c28980291ada0e32048cccb005222140d240898b660a4c32940838a3e32e2014c01921da020c01491030ff64242041c1d519de0dac58b844909623f24334910121da020c01d83c0810721c410e407587761aac80281068033112431982a900321b1c258806f06d601d43068651199a0f8400680850c663f5c4aa80530c66020a042c0530c661d44041c1371eda069a03ac2a903ba0064037863308923dec258867b0ea204dc46d80bd1a3501be258863308920e9c3db848b1f1a1aac1dd403d8cea378200cc01903ba0aa43198449007a0f8c33d403d81f2000c22486330552077400c83e30cf600be1d381ba8033076c01e806f00320adc30b4019855201d431984491ef60064037803d026e0b7c2dc85110c2e0c440178733037500be09b85b90a220aa408f8acf005d01be03a80190b721444154886f20dd006601e8449055201d4462863303ba0e34037847d0242316c00c8083056e091446f406f88920aa403a88c5007a18cc334806f0242020e62d82b7018e146c00190d105b101be03a82a9089223140ee838d07d900f601e85130fd100f615480750892000c01e847d05ba0adc041808918da423c3878084807b01d431984491ef607746b6800301220aa42bc8831118a0e342dc8f65007a21bc16e403d889235b40fa803d05521ccc15c867905a2181c03782951e3d024615480cb018a03547ac81bc80eb11243318c930176024403a82b708f902462248663192602ec04882b7059a418c23e40918892198c15481dd012200c464980bb0066194430686610c6616141769057056e0924399847d11b2109c0738d12812311243318d6d0c1a07bc03a8d0d03be12bc379809080eb19443068633018a01d405d8581059a0b443cf41ef8cc611241d3847d03be031469c82f483bf194431980f71a1a32046728d131926039a0d3c65101ce0d4437740e781763e4400640919f0a02ea01ec2e30f8500be224847d0e6602747b08f551a06399c01e84068037069c528813708aa1d440488553019e24ac0488031003600a401780e6834f024478d40e78ac2077a048c1370c663dcc04884b105620edc15b80bb026e006c22a8781018218cc24a81a70d5e) (ReplayFast.packedGroup 6 0x30a40688c2b144a040432d80551d5a18e43d886490dd904066148a250506034461585a302322f6c08089b5060e1c4c65a411981a230ac1e8836303462c8c61341019852289414180d11856168c49484a30c7a338c3d8835b0c92317c0b08a9681a32a646148a250506168c0688101136903466148a25184e150c14180d10b46116c08c80550cde2ccc3ad8a971e820e8c00386de8233309c68b82ff1665040618390490e3232d2068cbdb1ab630a42d180d11756289414185e30f26406441440eb81622a5a068cc29144a0a0c5ed83630b461f1c404843318363ffc0a740b196da30a410481bb060a289413d820906661c643b985a701622ffc02a861f019f2a6426440b1824e12cc289847f15560d6c2af8c1c815b2db45128399041212cc54c8c2700aa2ffc2d08efa8153289415d80ad18561f8c05481e9184502b60018a25057606bc60e81dd03c22a5c05680b1193e24a40678c29070e01cc6e98bdb1836378c67a80a30b5a3314254872d1c121eb41158200819f09f4865905e81630aec0d78d8f183902b615d81af183a28940f281e907b6308a054c2e70fc60682050ceeb03fe3b0a04cc19f059620ba048c1e9120501d60ee83f700ea31b4439881b0fde225c43e81f9108501d6048812121ea01d2048c37b03c2076400b816b0e7501d6090844102521cfc1bd87f509621d4c7e8883100e902062d98c5f0fa63fbc2f4407f8c3e1b0203ecf4d18fd01ee180838480f30aa41708633030229da024c3050705004618483828017128c484400191820044460800100fa020403d800b0f0a1e243d485890b1e18e431e88ad0bf2188c24b88b7009221fc04c8f3b118e22743a38ddd114d012624b800119e63904435849f1119002e000800b010201ec03f80790b3622b42ca85f70c721e9c33f84e5009101e604888b700f2231c45680998002002c19580150a923e3c040807f21d606dc76a4079918e0004005832b002a024445b863500f201f4040807f0b62028429f85f70bfe18e43d38759115a156463280730132033c02a81a91f5216ec26b8f350b26168416281dd1029028604888b7010201fc2cb85bb115a0266000800b0656233400a4091810201fc2a28595115a1684024c1dd103d01062cd8e708017002c02480410132214a020c00b00820126000905f10710106020865110a601e417081d11159010600888c08017214c3d38773216a1e0c0208049118e024420c88ad0e4e00040d78f1b021e3ec432888790b52099400587fd110e078c45b844b055d02460008091013301f403d807f05c23c6c0798e0d1d1605ec0504091835e22b2024c7a70092026442280031f62077478d81d9012102663d380490cfe01ec03f80031f62077478d81d90122206418082350b4222e2048c07908e203fc4088b1a80930774384867f1096207c03e807b00fe0c0417e8235045a0a9c2d682751066209433a8cc08083214c0208001035e0122020c7a70cfe010442987a70ee601242d187830e4e205c005c00b00f201f4040807b1f620b841548f1b03aa1ff42ad88b70a7e18c430c80911d36389c0bd815e812318c40808357006901263d3867f115a077440f804180f601fc2d38041046a0c043fb404180f601fc118401198f61ed43934001826e214c0008011103d00064038001060e01f403d807f04f60104119865702e215b438f86e0808308ec38e86e0800300043f840118082000409b807d010201ec44e87f110a60c1c008888d08861d5a008c8cb0022229c3378001019e142c048401180021fc427d8041026e214c39480110d9d010642580010fe201044659061114d010602082ff119601f403d807f09f61ca473a86d30d9e15b43a690890e3e0bf43008049111a20e43ef88070cda1bb44634049803220e2020c13710a500fe30e8cd08003232c09b8001007e0b8c01f804100fa020403d8e2701623a6a01fc84b007e010442983210c8e01f4040807b00fe0bfc40f8839061a0be47508e2b0e1605f411d856b09ca231c33687cb115a1c9c4604041807e010403d807f083e214c40f80490e3219fc2728217118d01263448806808301042e5807d00fe214c4258049064220e41868e8c809301f403f82e31d15010601f804100fa01fc20f885310961c1c17d40418092010405480ad013102a60bd80a8816305ec74c40ad80f601fc1718e0c81533a6404cc85310960c3441c4049807e2042020c03f102201f403f8e95114e01f403f8c95007e3a44068852b1d2603ac020903907fa028c00f8b8c808301f403f863f1d1500fe20d81dd010201fc02a8853109622b446082ff1991004644e90891f5601f4040807f09ae212c429860120690006337850f0002002c35c866f001642542878dcf00223254870803f09c2137c67f403fa1c2384c337807b00fe3b2c61e8e111c2e14f41d084c110be215a008c00b047e40ca005c08100f601fc32880d10016321c0ca8c9080174294068400180f601fc00080d1214e429464340018cde059c09b90330002004401f84b71022002c1fe831907fe02642f881408017059c03d8de9192643845a1800a807f12dc00090330b32059c03e807f0f16012401f80a9008205dc0a082411d263a3c1d88d94815340cc00085990f16012401f816700f637a40d88c93001604d405680b1100d00fe2b18388802304dc000850f0cde))))) (q (q (q (ReplayFast.packedGroup 6 0x2841418999196a021c227871909da13d45d2877306ea001a050c0510133000c5ac4069856e015c0278c9300a2003c5e1891b140e000c4ac829b02d236bc72981430c7a1ec432486ed16b1015e028800316b2013c31a8c93015201440078bc3140e000c14180571db622a440180d321a23294131873480af013c31a8c930152143c007827700060adc02b829b100a034c121866b030a434429d85370542098c034825d1bc901a60ce8cf70131015e00082b700a2281c0078bc30506013c31a8c930152143c13b891b057636bc09e8e5300ae01a416782d10286411c759863d0142096c3d687b10a7614d4774868b0c9219ac77680fb0b32064c20985e101ea42ea027c0d1009e01445e2404f992609dc007805100060b8c2028e990166013c08e8f6103aa040c27480ad0c290346075805101a2265a075c05102ce2f14068c2e3080a1f82043c5a30c3a0a0c097400f9926014426780031ebe003c04381dd176e0344110827706ca341c3c780eb16ae265c5cb820f060e3ff2075c0d106ca01445cc80511236003c04381dd176e03441b28c9304ee341c00180eb04421e3c32285a9169a0c1c35a40eb932219144c740d1801e1f82064c0c9176d021e001800f01d601445038003176e29e45df854301a1003e7af8c9300a2281c1548003001e2edc1f180a90ade021c53c829901a31ce45ac408780a2281c7af800f01a20f8c64980a90ed215bc7fb8365042a143c5db8003178a352407b8e690c0a179404386311f960c8c35140f78a1e40fc15b828a81a3324c13b80511ebe003c5db8c931236281c154800301a215bc79f850f1fee02d409186a3035606c415c8d1905a20c8c5e28d6f14f204f413d8b4d0c8a2d2a068cf5f192602a2064c06114f102ce14d81691db502b602880a91ebe1fe2054c051123609dc5038003015a02a47db8cb0815b130c3198449003239341598fc68153376c78182b70d1a0634168828704be04cc050408797760146028816480a718cc15480b501650146064805105c608dc19d4051855201440648ba104ee021c07b82d30d3a02b40018053146602a41c6851101a2075466590590a7619e2068c053174209dc06840f79f8a02b60648ba104ee021c15480f705ae0b4434e8efd1b6e1c4405640f79742021c07b82cf0fd903de154869b010e03245d0827705520b4c34e87110d2d03265d0808704ee0aa42b084890d2d0146064805117420aa47af80f704ee040409386330d8904065d08f5f0f4603de03991390d2d032606480031ebe003c075c073037503265d08087055209dc7e282d30d3a35640438fc505a62e8413b801908923f1a058c1f50b91021e3198ba1055202c42b0808704ee1862043c0b10006021c847811a810f021c058856105520b7c60f80c901ae418c1cd40b1810e0f8c0298ba10162034635783530d2d02c615483e3146602a40ea80eb0cf5021e0298ba10552021c05882770d8902c6043801900a614cc0f140a980a600ac80481e30a2205e2043c0a905521584735857b059a021c1e58c33205e00341ce40878ac239ac0fa857b01520b8c05880cb0ba201cc04340b18152158473582cd0af6076415480b111b6117c00640b18152158473582cd006202c4006842501ed02c62b0839a815b0eac78140a997421fb2049c2230a92078a003c0071856024c1728b6d000e30ac049862d05c61efc19580b1152e077460e801901a22ffa049c0ad152e2bc40548b6d01262eac0808c1d01a200a45ff410187ea02b657880a9000e30ac0498bab1eba02c2003c007113e02b4312862315e2308c1548101152e018460e8d1f07b6046c3598578820302b43128af10bf2001c60d8093175607740148c1d17fe0154068849b16da18f478d87e70f4d02b60568119183903ae0ed8d0a815b001c60d861b01262eac44f81dd152e02b46148a99184e168431c87a720f226d40928bff065e2cca056c1dd152e001c60d8a2501262eac2d3827d137e10cc5ed8cf318463a8c6134007944a3ab40758c29000e2db414186390f4e19fc05681dd152e309c1178b32800f001c0548af0800f04d460e889f144a03ac61481dd152e09f4756863905c21eb43718207000e0742075c073015b04d460e4093815a30740498c2b026e0402056ca25012630ac09b863d0f5a1b8c1cf892900d6000c0ee8b6d0e862a5a049c39f0006024c07581dd152e02b405840eb983a12145b680d117fe106c10481ba812728946a38a251846050404980eb15e207a460e8c290b46329a075cc1d05ca2db40688bff003203aa049c66d01262894611839f027d024e6118141183a15040af8093152d057e09b85b30b7230a41da8bda812719946118141183a15045128137073e057c61485b117b6373460d8267096e024a0afccaf0ef617647da4141873e000c0a081dd01d50506512892900d6308c1cf866d0b5e04fe649813f057616fa09fcf5f15e104de49484ab094e30ac1048c1a81a3034409b8c2a81a32894068845b0aaa05045d58361027e26d45d5866d125201ac0a783891926371a0a7c5b10a2a3d3c1b7827682833d74068413f81a228941b0813f02821d3c275882b184d050624b83611f0224a209fc66d07323f0c6118af10a8207a42ae877b0bb2351c1014137826a306c24d8101820218f209acead023318e4080c7a70ee631ec61340d188b6) (ReplayFast.packedGroup 6 0x1d8402440cb894e0122064c431009102ce1b08048813f16bc67983771f52027c248876280af104c02b4089852619d42d9813a80df077403787e50e0501be0ea8f1b1f62022401a80b306aa003c037812a816707541708fb1055234d4013408983ba07541708f1b1f62166415480fd011203cc44a803b0176084c0138681063a06e2044c0f301122fa2058c3c7134102b62158bed18f62fd2054c075001d02661b18162810b06cc04e85b9057e01c43e983d30e2a035c06a8695100607b4040c6510cbe020203bc5090b7202741eb836908110126058800f00062d64024808501520cac05680b3176e02641cc8a8b00ee125c2598bbf000e3da45d280ed19f9026604c80b3176e18745038ad517860a0c2d1906916410266056809900a902ce0568085099e00dc21c81dd178601545d28a790c3e42c44f140ad865606ea01fc6ed0c9200fa03bc64700ee1d2c686409988360212024cbbb00062d6402480c9001e2b5404c8bbf0166159c0548085099e281c0f480dd03422f0c64980370cda02f40568bb71e9e2e942418b988193000c5ac82ff164102664cc80c9060e0262064cbbf0a8a02cc26780c9176e16740ac40c983ba012205fcc9f1d7101260428049006e2f0c04c8a7904fe0c1419580b30ace133c1f887f9140e0e1414d8d24809302cc5db8099099e012453c40b38ace003c5038ad503d2003c00184ed015202140d08c93015a19ac3cd863f00aa2ebc7db901c815b060c37c82848153281c05680850cc219a43d98bc3000602a41418b58815302b42db8003001e1be404286610cd21ecc5e18bb70c3a16e42cc809917322c8417f9067015213cc27e903d000e11ac5d240ad816203243348661010a3d4c50380bf00062edc30e8e890b32133c7af86f90166121c06584eb019e02b4068827b14de31fc53a40d1969631fc5a940cf810a000c20d81ba819702fc5db861d00063a242cc84cf1eae133452d8b53087a2c22064c003053605a400786f906423b8205fc0031d1219a433080851c7a16d414d81690162003c0018bc30b32133c37c83211a1e3b740598f57169610cc5a740b3810a265420d80548163082404240ad94e209ec5b440a9899e2e642058bae8143000c0078014810b003c1ee8bc480f323dc2d0893080d3193427a84c88087337429640378cda082c0018f5f006e0774675824b1a7500de2d7866d0be500160048004801700243d3861b019d002631c86230012010c00583a70e6600642fc861b001e049c363836b138205745a08d57000e2fc46348c468017002402183a70e662cf400c84490c7a125c005882102420214274400b8012002c363800e8017002c00480430e6618f424b8037000e003c59a851900f201a427a84f3024e269203cc3010612049c4be40698012010c31e8497001600dc003801914fe0e9c1ad86390bf217d42fb861b0d3e02fc5f683c9187d00de37a8d051b49002e00480430efa003a004c0ad001e01e40548007006e002431e80a1094613c4034893d121e002c608406980d200dc004863d092e16dc373836d0aae075a050c0690c7a125c44780a10b6e1b9c1b681d68143002460b8079015201a431c85f7181a02845fd82ad0b720de404e82bf037e0d6c64d87730f263034447803716d2002460b863d092e1b9c50f85cd006a3e6c0f98716814300dc0048c17181a2da431e800b81420bfc00540a18b4618e42fa838a80d318f424b86390c4618d403480370c7217dc31e80a1015a02a40038bfb09e22da454a892719e6304439c8a1e815318f46828926814318f405084a30165028605680a1016200240548c16816702b405080b1001224f4054c5a7015102c601b863d01420c141c940ad8c72188c5eb863c815300dc00486390bea17dc31e804f09aa16ec466832d18210286492863c80d332c449688f3059201847f980a0806f01e4170863d124e00dc0d980c1040900de31e800b0c72188c31e8bd70cee00242fc81b3124e341400384970c3601a42518c17182a26b42cd84d3060631a428c803717a501a649e893b11ba166c269830318d2146448f80379e863402004c043006e1d9c01b80430ce618f40048068806f003c05480430c7a125c60480370a42400429180b1064a418c37f83d900e6011c22982c08153010c03986730c72188c2fa85f70c7a2dfc61d8c471682167417f800f0e56001c5eb8019074e13741ad8bf109e61a7a021c6390c4618f40218c31095224da021c63d092e010c164800e808701e400c863d092e18e431180a1094a03240218aad00c230ea050cc2d010f018454f404388922cd43a885330dce04e402180cb18da149a021c44900862e241dc407988ba18f2004c2e1092e021c0d98b1f000e00243f988c3104222444404009892e06cc0078009035a17cc33490d90eee0c6c2908ff0801301cc004896900f1021e194826f001206d408f86bf068901a61548f1b05c201cc4268497036618cc85f80790176142c146400b80162cba000c0010875015e00086ac80a3000437e404f8702447c536828313a900b61108006801f01440078bc31926281c154800304ee013c02b80690166077415c8bb70b46352485b86b5010e27fc428897f16a213fc0168b4c810f02cc83680d3047238a43dd90d11d3e123c0b6897480d3015c0078051009e2f0c48d8a07099e01a40ee8bb70b46)) (q (ReplayFast.packedGroup 6 0xee00984971f6e2482015c01500760b6c00a85b30cea0954003803b00aa014484a801311f61e9c3b9802b002a004c30d8bed187e2cec606841505dd00ae0288675212a02b2000c01301420e7c01580150cea01bc2cc865714fe01a452280791caa0f9436385470c4a0a9c6008f39000e2a341a387a70f4a18ec08a8111088642d47d98463058e0d2c0f181c1000101be01580a100262b2487680550432015e009875f167500ae050801300121e9c0158b650d8e2e6c02b402b80de00243d380131592186c02a84c917363ec41708fcd03c600ac053406f80121ec4324801b0b3229fc28a886f00de14941708fcd014d01be00986e1154d01a659c85a1149d015e0098ac90c3629fc6b884c88037006c03480570a5202840ee80ed01c21b1c4a0894b13aa284c2d68e57095223aa034c013146227a40ee894503ba038402b852900aa287c4ea849b1132395a031c09f07b9015e0178a2c807b015414f837b002d00be07780a080470774518401b9462004e017856900121e9c3b98c7b0036004c226802311860b8423a40138ad2004c2d4801b00121e9c3b9803d0142015c2af835b0fea06ea02bc5131b922a7201ec0130b5200243d3877318f6156c29f87fd188e0aa4170863106e21862009c5690026015c5fa403b80a200f2017c01b0aaa18d40178022803715a400487a70ee631ec009801b02462fd200dc0090b1a1e9a009c569004616e405086c700260da403088931e36006c031803b00d206ea013c01f00660d64013406984ee3cfa00dc56900260284363802300c2224c78d8c7100121e9c3b98c7b0f5216e4822801b000d01861b48c5e802715a400487a70ee631ec009401b938613d462581011701004e011856900121e9c0508087010a1b1c2dc861b020a004c00d822106722c3c03086571365018658781050f521e9c2aa80d1088d006e05080130a1a008c2b48087010a0754037809b006a16e400d80970801006e050801b0045004e01180a10ad2021c042809d004602842b48087010a0754037809b006a01a4009809700c207aa04bcf7919c9004e0508569010e008c00487a7010a01bc36381d5013600d403480550116041433e87a90b72186c28384590832100458783d5088e004c04b8c21029205c44e140978b96154a009c05500121ebc2e087a70cfa18d4087905b01ae14644dc8575002626aa034c023012e028436385b90c6a01a43288df70a0e19e478d8f5b20b501a602a810500121e9c2aa8069161e002c068c54d1e4101be05086c7004616e42b48087010a02740df8aa50a0e06ec034c00700aa18d401180090f4e3c6c843806f00d2002c2ba83030839027601181db00360282042c09d00e2076c06880851ac22e52068c2e10157027428a82b7020d021e00487a70ee631ec4614069821e42d463b8b2b135635ac60940638b72436c11e8fbf0922100c33185ef1a4e0d5c0554061a0da199c660401b80362e5202cc4ef09360fa2011c0591562008c0d780090f4e1dcc2d580610142157c1ad900080b3008c0d7805780121e9c3b98c7a80730f3c00340238ad200243d88649004600e420f804f066500e62b480090f4e1dcc0974023807201a4294806114b200e4034852900c2259c01c80690a52155402c80a1004600243d886490f5e170403085d7083e29b427d839f0a5218d440e80d113aa0ccc19886c704f20a041878a9511e63ad402b811e807300e40318105024e107c30d808700aa04d2043c1210b6200e40318569083e021c36c8007024a2a52090c03900c60414093841f024100e6031856900121ec432481270ee60184050839f025a00e43708a130a72287a096c0611e7e22c41f280610a5216ac2eb835b025a02dc18b831308220d2421b874520ba1ff41cb40638256054c09387730aaa29fc09b813300c60d6c8138006826f02c403040638ad200243d4841f0c36018c544413390022aba090c5550c3629fc09084c8824f1e9c00485688073028400a80090f4e1dcc01c8b690a7231ec5b040b1814200e63ee8038810f16742d58ab080d3021c011841f014204cc36384bb0162398400487a70ee6186c2af835b0f6e01a400340b1814204cc3638555024e16a405841278c36107c01180090f521e9c3b9813301421b1c2af8127134904ce01180090f4e1dcc099813718f6261a09bc13312ce008c00487b10c921b844a84133804600243d886490f4e04cc09b86e102720384867413989fe287a09bc023026e13fc54a41378f3a00243d3841f0c3604d657e84c882672da427f8a6d00121e9c45a8b14825f31ec5c0412b8d8e0282093c35b06be35140248cb3000d049626284f10015048e2d4870c807312ec01c4121951213f454a411f893614b202ec35d0091014685f80bb06560cdc142800d067e0c4c02e8651043e0bc41289037023e10a47658317081a10940aa80510bba0cd208fc6630ca202743ff8d09056e09ca08dc2bb069a312208cc6a10a3e067c86e4077800601dc0384039824e3fe482880388207106400341018c3a330a07bcb4903ba310c51d80f701fa313c2d18b8701f61c6462687730a860e8a07ec0811e7d03de0ee8c43170e02f402a8c4d16920bfc68b40f58092033c1ae8bf7006e2fb2079c6c700a903b61fb80a081d731ec62640dd86122a9a06bc65902e50356283800681a3284c3708a88819f) (ReplayFast.packedGroup 6 0x1f2203ac4bf00e902ae32784c68153044c04d406181520184246800709ea0092054c02509fe00d2030c03b09f60092010c42f0091005e0308021002e16a400940a78086144401a40018002046a051c0011885028600080f6813f0004075409d800202a203ac00100e9026e000893e8133000414440978002312204ac0010edd024e00082aa811300041fd408780020962042c0010295020e0008a86810300045ce40798002061a03bc0011e4d01be0008e7a80d3000456f406780022d8a031c00115d501860008a2a80b3000451d405780022e1a026c001189d010e0008bf8807b00045a4403b800230e201ac001183100be0008abe8057000452440278002279a012c001138d00860008a10803700044e940178002287200ac0011899004e27c849d0131002e0008b068013000455b4005856e37a2000c00b00020774000800501da000400283dd0d8e004c727837b001200bc3fd8441032e0054459829f038e05ac86a4015820a2a0c35887d6800b001400580139b1e0002002c00b005e01540048001020a001400a8013002e09840124015800a002c01780090002006c0ee8e4f002e00845588015156900860828e4f00aa00845a28301150a1f5a010ce4f00aa168400a804d06022d1a00bc3dd00c615cc5934005820a002c01780550012000400d8c9f002e16bc84386751ba620440108005004e16840268301158207840f480a31d62089c704402780aa04147278b4506022fcc3eb4005820a2ac402a8a591512167c0268545000a1e947d987a70f06186c3b2896704aa001c1ca82eb16fa292a010caad020a015401080259aae0132010caa917dd005e08280550c3600143d38fdf0992077400b8b3706022a7a00bc0050f5a1a2c7278d57002e005405c8ab0802f312c5858b4709a2095c2ef401580421b92005c009000204c40504009802a00243d3802f0002186c0ee81e103b2002c2cc86690b6a16bc2b18805004e013c76d8d21056e132415e801700a9002e00a800103ba002c276802517e6107c01540278002077420f402589da0774050801500121e9c30d85150a0e027c54c8026801700040ee80a1002a00243d3802f0c36009400586c7013e0154082802791462a14264400b804a00040ec81e103ba0284017800b004e228c0ee801517e600ae00487a70c3604142644027857a00f2005c635002a19e4541866b0ca2228c0cb800a804b42fc01780250c6a009c06286bd005619e412a80948057009c0178f61004a0054154800103b207840ee80a1090209dc08e8093049a17b41518642804f00bc7b08025000203b40ee80a1004e120486481570379009e0178055020a005400487a70c362a0c20f84c8804b000405083771aca1aac66980a0804316f4210401383ba00060098001137a009c01280210002004c56484db005600ec36380350da2012201dc5050ca2004c4578fe717c635bc15b82b505ba18cc05a81fd187500ae0108013154e30fc012844900022b2430d8007005634f45f68d8d011a0f2405083e11c4e12c415b860f08f500ae01d8027004a0084363802b07b900ee01284490042000400984ed09ea001c01d8bdd1fce12bc041403b8256009201ac48d185900ae00487a900262b2430d84db088d009e0108056804b00840008013004a03744de4025802600940138ac900261c6a013c001002643f2012c0210026136a010c001004a028400d8021004e00243d390b5002630344de893518223b240038d0503aa0aa41f5402780260094606801b000200844de83dd15fe189449a8c110c6e1e9c85a8ec90232001a012c0010036008400988af038a0282010c02100520282010c013137a30b427d8c3f0c36303424d863d0f4e1ebc85a87830b8200845f68c5520fa25dc49a81131f0214c40e9846507ce31042ff84150b2100860098c2d181a02841cf89bd07ca24d424d863d0f5e170436187a7216a13ec0098e9d1d92044c7c08531028e0514232841300ce064422283670a3a1d7439240018042004c00080251882009c00981b3185a00ac0038035017a303201ac01315fe417c3d3849b00b200d2015c01315fe417c0d98c2d115e0724606849b005600d62a78bec8057014484a834100ed009e0008013188230fc4578021004a06cc05080091e363ec41708b650f4e1eb401d81d5021e04740388c0d00aa42d43c1868b18ee11a4030800717da1bec37b8c3a804b004c59d8013154e0c0455081b30142004c564803b1cae03cc6b840218002006c00a80090f6219240098b7b188203ec59d400180262cec01081b30001008601280210002009c2b7801300121e9c564861b010202c45fe802b09920bfc5bd402b80263152013c013000e2e6c01384db01421b1c00981251819009e00487a90026186c53f80b11a8a04945e440258002194479f80b100021b642cc86511e7e15bc01080090f4e004c564861b03662e6c70084c8804300040d98014800302840098c2d000200ac0448025000e009c07c837d0d8e056c010402780020754015803b01120094003850918c6076c22b8055004e010c0ea85c306a202bc0558070804f015400081d5005600ec0448025000e142463181db08ae0aa43288c5f039600d40138043a0561464021402580121e9c3ac90b50ee6004c564861b09de00ec01480691676303417f8025015a1322034c01316f5))) (q (q (ReplayFast.packedGroup 6 0x6c4ef861d00220154013815113d100b615b8004805712dc000402984120002013c59d1469003e009800f192603645168247125e00960358dbe804303b46de40038b4a000a00fc0010412006200dc00105c6001200cc0130375005e059858a802b01ac6ec401391060002003c0071b8e01246e8400b9e4603dc6ec400781de03cc78a40058002002c00280d9000e3bda006c90f050624f2003c0011106001c000800b9546003a004c02101d62fda003cf87000a324c6db806b1bcd001655180008007032466740018022000c01a861f00b200140048007000201bc0054003801a004c0018d8e802700042eb8080801b001405180590002002413e800c800701640008005001209f400180a3001b00f43ad80148007003417080c10005002e03d803c800f003400085d700aa001c00c80a3002a001400480590d0e00f2003c03509fa010a002c03503ba028c00080050086048c3bc85c10b1213f404a803d0c9e175c00680831efe0c0c01281b3018a00ec1f783c5002a139c05e80b1007214642974005800a187c01a4005800a0094030803d060601bc041848709d6077404f80a2800b16e40068051212a0d040028071006600c400f9108800b0d0c28d4001809a0014005800d210e001c8518007001a000c84380011e363ec47e690bf1f5a02ec0e680531946030c68d4001800e028c006908700de01540418d8d0026021456e82a50c221eac78b80970002012c08683e502063efc06f80a68027003433a90bf0176228416180010c222e9c6514001801a421c04d80070146005c33a88a11d6e020c04c800100c600ac009802e802f0034843801b004e0c0400b4007801a421c0018675217e374c1c380c1017608a43e590f31a9a120415c811d01fe035c2d78f5b036e001a005c005001a01348438003096a06cc039875315b9001601a804d000a187c00682e10006020c037800b007a00ec15380730052028c05a80970a821ff4221810d200500a625a807320020f6414b80470dfd001604d804d093a001408781130051004e180801300d100a6006908705c21b5c0128009001600f400a8077102200b4078810d0586025c30880e30052028a016c00d210e00f41708009041a2044078800d0586010c843803d0016002430f86750052028c2d78d8f00ea025c221810480530c040418043012a31fc03e8cfd0ee2022c05e90890b9e0612002c005001a026c24e84f7210e020c012800900ae01bc01e844300d90016006800501361274170803d002a184481080af020600a40168042800b025c006806f000a0b84086809b093a187c012800b007a0a9c02b844318f21d2421f85450029015e05780bd0206017c0218015005b32340514005801a421c04d8167001200f481081030086023405280048033000c06681e719e602dc040854a801b003402680350032009402b808300de264c38c8ced00b10066041802d003200d4021803d00ae019400480f9002a01bc03f85db04fe08ba032c057007a01bc17f880d09d6005463f809c803300f4006802d00320194050809280cb003c67980a30142005402c8687001100b6006804c80330c8403c82e91ded003601e80870b660064016800f00ce040403286730ade03f443a80d107be0032032c0670032021c0ee80a300de015c01a80a100ca010c17f85fa80cf006404381dd20ea020c01a802501520fca016c019010e077483a808300f200b40308089001602ac012402d810e077483a86f100ae0154041807900de0bfc3524019810e077405180350172021c0168055010600542a1801906b6019c02b804300de187c265856d09921c642d980d518be10041e287750662009417980a902dd019e04482ff18be019a00cc087005a015404180fb003102e600a8057010e077405182ff0d05021e02b80c7010e038403990750012016413d803500de020c06d80b881c30024037805700aa020c01a8efb00b1036e2788055015e3cfa03ec20d00f9031e02c80830086015c004803509fa09ec30f800900de021c05cc0771e8902760ee80a28107020c051859d0029020e00a85a1020d01d605e866a805302c45064019802a01bc147401180520044063801880230064008809d0006039a00cc011013a006403a800305d2038203ac09d00220064001879901b606ea014c003002301d4008801900523fdc8814011813a00a405184b1012e3edc04186550021020e04e806f09623edc03080a3012e1504363802901060cf404e84b11f6e018405180970a821b1c0148083089211dc05c864d02b1004603080090022009204ec4170c5612cc08b80198032027425f800e813b027400cc6330032112408881290d5e0adc1b841118c660064224800f1f9231143318fc6820b0f242a28478820302f428980350886187c02b850f0a2a010c080864d09da016408280a3022207747668008822316b4083c1dd0011041601a80650629040601e80fb85fe015a07cc30500ad03160268433007502d605a80c50f0d034621180d08157053405540e19e02324c6db80e105ed01261d0804881ef0e9402440f387520122077c3af009101ae035804881db128402440eb886a0122070c3b30091037624c804881af131428b40d1898a10a2003c3cd000d031628f8006817b142400340b98a0a001a05ac503000d02c62288006815f194400340ad821e) (ReplayFast.packedGroup 5 0x15400d802315f6435c83540358022015401880351f4601140118b2f181a0bfc01f403580a61274018800700fa01ec40540098022125c004804f00a100c600d8041004200c2013c027007600b47294031805a3962010d0290069003e0358020800b00c4002400b80360362003c039001600a400c800f00a6324c4788006801f006c0074007877a001a007c029010a32ec002800b006200bc002800b00520214007808300be00e40188c93031619ac2bf85d10b620e2400340398052021402f801b0a92000402585d1197615f2005c005056e006c0258051009e021400581d503ee015c03e801900c2007402f86650ba215f40ed84d902ee1d52005c0110015007602780190cce021a005c0230016011c0258051009e022402b8085053a006c00e803504fa012c028804f001e3bac0458ee0803b003c01c849d00ce3c3a005c04b00a2002c027801900c2020402b8055003a008c54a83050dc21c64606821b0521007602580510016013c00c808900ae021414e801b001e0154039804b00a2013c030808100ae024c00e861f004e0234707401d803a127455a85a300fe3baa049c61f00ae43a41998719011a132423685a70125020600286670cbe199402585490bd60db46d082b70102182a049ca8319e63102046cd1d1a22022e24e80688113015c0258051009e006c02a8c050c3e022457d8a9f186e169c0a88b368113012c028804f0065010e02390e901d1002e00d804b00ae014401d804f001e009c77580431dc1001e003800a80ef01dc0c4408784a601c2007cfe1001d020608581088087020406e80648017002c78c403780ca02cc0374013808e02cc02e8042801b004c0064001806e0002042c013050d020e259800081030b540004045808a000203fc013044901f600987d880f7004c072407980263e1a03bc01301a501d6009824680e7004c20f40718026392202dc01300b501be0098e5c80db004c58040698026379a033c0131c49019600990b880c71ecc000406180263d8202fc01304bd01667b4800080af0e64000405389720002028c6410001013e3378000809b18ac000404b8c520002024c66d0001011e0098b688087004c5ae404180260c8201ec013121d00ee009829a8073004c476403580262e12019c01316e900c631f8000805f082c00040278026013a007c0130dd5002607680cb1809000e000801300aa008c00780091926000c60b893d01ea01ac3ec8dc31b5a0e240ee804e8007004c00a8d691ace243c48f800305fe2422011c013000227e40148027146200dc51c802313aa0c140c78719003e10e450f80550c3e010451a40238046009e00989f90052)) (q (ReplayFast.packedGroup 4 0x324c01b8027005a00040358029006620d46dc4037803601b40058c930006000401980371b7201ac49b403780ba00ea008c011006d004e0088012808b004406d40438022033a002c005029d0106008824e807700445c840398022019201ac0051e9d00be002802e806700441c440318022011a016c011124500a60088c06804f0044607401d80222f4a00bc01115d900560088c0c801b004460b400980222cba002c04900070074001801b00d2001400d8077000623ac003877f1d710016003800311d6006c49b800d01223aca001c02700120014089801b021e008c00b802100b600a403a800300e200b40758c93002900b6029802c800700443338515005e000a016d0bf0159005e0148023003a01f400b40278036010200ec0070036327a00bd0bf208d0016008800503ba011c00d802900aa305c5768c0d0c3a168c0a88b2e800b00a402690bf0022010c01d801b0012043c002849702861b3400e8050800b0044021803b05e2004402a80430076011c00d806500823e8c3748edf1a1e3d5c00285990b8e3d3c00c4009800e0044016804d005201540048c93003601040188027004601ac6df806500da005c01c402d8052004401a804700661274016403f83d202fa016c053005a399201cc1dd00dd00d60188035166e01140088c050c3e) (q (ReplayFast.packedGroup 3 0xa1400185b1006a24dc007c0230016324c007802b0031003600d800d002a008c010801d1279005601180010036005c05980150002005c2d8800b1926006c1428035003a242446e89031e661a3c47e814d01aa018a00ec00b1926009200bc00b1926006c037802512690056034806b01da0114047800500b500360058c93003600e400682850b6200d400f4009805200b400680010046006c01c8015002e002400e80430b5211ba016c0290006324c00d8001006600b403c8069002201ac6e3402d800200cc0058023005a02cc784402d8016006c01f80330016324c00d890115b601ac02e8db88053008c00d806d0016) (ReplayFast.packedGroup 2 0x5e00042eb80028003001c001803d0016324c0188005050a000400480590066004c78440098062003c002c0011926006c03c8069002201ac6e38033000a016c02081131b15001e003800b1926006c004800d00da0a1400a801f00b2009a00ac00b1926006c004800d00da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31537 : (runProg 6 (evenMask 217) (s31537,get4 s31537 0) p31537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s31537 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4176 u84 84) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5133 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z1971 u104 104),Z5768,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2947 57),Z6959,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4552 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1199,Z5263,Z1199,Z1199⟩,⟨(R u107 Z2216 107),Z6036,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3320,(R (R (R Z7285 u52 52) u104 104) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z421 65),(R Z4807 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1509 62),(R (R Z5502 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2368 62),(R Z6468 u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3572,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z691 80),Z4983,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1755,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1755,Z1755⟩,⟨(R (R Z2663 u99 99) u116 116),Z6727,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4252 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1078,(R Z5165 u84 84),Z1078,Z1078⟩,⟨(R u7 Z1997 7),Z5829,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z6986,Z3018,Z3018⟩⟩,⟨⟨Z295,(R Z4660 u117 117),Z295,Z295⟩,⟨(R Z1233 u84 84),(R Z5299 u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2257,Z6128,Z2257,Z2257⟩,⟨Z3376,Z7364,Z3376,Z3376⟩⟩,⟨⟨(R u90 Z476 90),(R Z4862 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5531 u63 63) u93 93) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u107 Z2432 107),(R (R Z6527 u52 52) u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3619,(R (R Z7823 u99 99) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),Z5006,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R Z5668 u117 117),Z1819,Z1819⟩,⟨(R u62 Z2781 62),(R (R Z6816 u52 52) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4400 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,Z5211,Z1112,Z1112⟩,⟨Z2083,(R (R Z5861 u63 63) u127 127),Z2083,Z2083⟩,⟨(R (R Z3118 u116 116) u122 122),Z7044,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1359,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1359,Z1359⟩,⟨Z2285,Z6224,Z2285,Z2285⟩,⟨Z3428,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z555,(R Z4904 u84 84),Z555,Z555⟩,⟨(R u80 Z1651 80),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2509 57),Z6592,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3677⟩,⟨⟨Z811,(R (R Z5050 u63 63) u127 127),Z811,Z811⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5705,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2837,(R Z6856 u99 99),Z2837,Z2837⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4492,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),Z5240,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z5964,Z2151,Z2151⟩,⟨(R u126 Z3197 126),(R Z7158 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1421 90),(R (R Z5463 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2339,Z6292,Z2339,Z2339⟩,⟨Z3510,(R (R Z7703 u52 52) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R Z649 u93 93),(R Z4933 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1726,(R Z5604 u117 117),Z1726,Z1726⟩,⟨(R u82 Z2596 82),Z6672,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3754⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z5102 u84 84) u93 93),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1922 u117 117),(R Z5734 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6885,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4200 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1023,(R Z5138 u84 84),Z1023,Z1023⟩,⟨Z1975,(R Z5775 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2956 121),(R (R Z6969 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4576 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1206,(R (R Z5267 u63 63) u127 127),Z1206,Z1206⟩,⟨(R u107 Z2225 107),Z6060,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3333,Z7332,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1520 62),(R Z5509 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2384 126),(R (R Z6488 u52 52) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3591,(R (R Z7774 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),Z4988,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,Z5653,Z1759,Z1759⟩,⟨Z2731,Z6744,Z2731,Z2731⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4332,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,(R Z5175 u84 84),Z1086,Z1086⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5836 u63 63) u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z3046 121),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4680 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5303 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2261,Z6148,Z2261,Z2261⟩,⟨Z3384,(R (R (R Z7390 u52 52) u104 104) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5544 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2454,(R Z6536 u28 28),Z2454,Z2454⟩,⟨Z3642,(R Z7834 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u80 Z787 80),Z5014,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1825,Z5685,Z1825,Z1825⟩,⟨(R u62 Z2789 62),(R Z6829 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),Z5220,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5868 u63 63) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3124,Z7103,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4730 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,Z5444,Z1369,Z1369⟩,⟨Z2304,Z6245,Z2304,Z2304⟩,⟨Z3445,Z7634,Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4909 u84 84),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z6612 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3707⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5058 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1879,Z5711,Z1879,Z1879⟩,⟨Z2858,(R Z6863 u99 99),Z2858,Z2858⟩,(R (R Z3971 u63 63) u127 127)⟩⟩,⟨⟨⟨Z158,(R (R Z4510 u63 63) u127 127),Z158,Z158⟩,⟨(R u71 Z1167 71),Z5244,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2162,Z5988,Z2162,Z2162⟩,⟨(R u126 Z3207 126),(R Z7178 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4765 u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5470,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2346,Z6416,Z2346,Z2346⟩,⟨Z3519,(R (R (R Z7725 u52 52) u104 104) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z657,(R Z4952 u93 93),Z657,Z657⟩,⟨Z1739,(R (R Z5616 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2625,(R (R (R Z6683 u52 52) u104 104) u116 116),Z2625,Z2625⟩,Z3760⟩,⟨⟨Z926,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z926,Z926⟩,⟨Z1928,Z5740,Z1928,Z1928⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z6899 u52 52) u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4206,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,(R Z5146 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z6974,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z269,Z4624,Z269,Z269⟩,⟨Z1222,Z5274,Z1222,Z1222⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6080,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3341,(R Z7338 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z444,(R Z4838 u76 76),Z444,Z444⟩,⟨Z1564,(R Z5518 u93 93),Z1564,Z1564⟩,⟨(R u126 Z2391 126),Z6499,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3610,(R (R Z7798 u99 99) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),Z4992,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,Z5658,Z1763,Z1763⟩,⟨Z2740,Z6760,Z2740,Z2740⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4356 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1099 u18 18),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2042,(R (R Z5846 u63 63) u127 127),Z2042,Z2042⟩,⟨(R u121 Z3059 121),(R (R (R Z7020 u52 52) u99 99) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4696 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2270 107),Z6184,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3390,(R (R Z7576 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4890 u76 76) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5563 u93 93),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6556 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3649,(R (R Z7851 u52 52) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u80 Z799 80),Z5030,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1833,(R Z5694 u117 117),Z1833,Z1833⟩,⟨(R u126 Z2812 126),(R Z6839 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4424,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R Z5230 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5890,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7109,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4738 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,Z5451,Z1375,Z1375⟩,⟨Z2316,Z6260,Z2316,Z2316⟩,⟨Z3452,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z620,(R (R (R Z4920 u63 63) u84 84) u127 127),Z620,Z620⟩,⟨(R u65 Z1692 65),Z5593,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6632 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩,⟨⟨(R u65 Z851 65),(R Z5067 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5715,Z1897,Z1897⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R (R Z6867 u52 52) u99 99) u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨Z164,Z4524,Z164,Z164⟩,⟨(R u71 Z1174 71),Z5248,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,(R Z6004 u99 99),Z2175,Z2175⟩,⟨(R u126 Z3303 126),Z7232,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4773 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1459,(R (R Z5487 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u62 Z2354 62),(R Z6432 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3528,(R (R Z7734 u28 28) u99 99),Z3528,Z3528⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4965 u63 63) u127 127),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1744,Z5633,Z1744,Z1744⟩,⟨Z2632,(R (R Z6712 u52 52) u116 116),Z2632,Z2632⟩,Z3775⟩,⟨⟨Z943,(R Z5120 u84 84),Z943,Z943⟩,⟨Z1946,(R (R Z5746 u63 63) u127 127),Z1946,Z1946⟩,⟨(R (R Z2929 u104 104) u116 116),Z6919,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4243,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5151 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6978,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z291,(R (R Z4645 u63 63) u127 127),Z291,Z291⟩,⟨(R Z1229 u84 84),(R Z5294 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,Z6104,Z2253,Z2253⟩,⟨Z3357,(R Z7343 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z462,(R Z4847 u76 76),Z462,Z462⟩,⟨(R Z1579 u63 63),(R Z5522 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2401,Z6512,Z2401,Z2401⟩,⟨Z3615,(R (R (R Z7810 u52 52) u104 104) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5001 u63 63) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1789 u43 43),(R (R Z5662 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2772,Z6773,Z2772,Z2772⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4367 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1103 82),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2052,(R (R Z5852 u63 63) u127 127),Z2052,Z2052⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7032 u52 52) u116 116),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4711 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5418 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u107 Z2276 107),Z6200,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3422,(R (R Z7603 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4898 u76 76) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1639,(R (R Z5573 u93 93) u117 117),Z1639,Z1639⟩,⟨(R u80 Z2493 80),Z6572,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3665⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5038 u117 117),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5700,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u126 Z2818 126),Z6848,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4472,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5930,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3192 62),(R (R Z7143 u52 52) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4744 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1389,Z5457,Z1389,Z1389⟩,⟨Z2323,(R Z6276 u104 104),Z2323,Z2323⟩,⟨Z3501,(R Z7693 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z629,Z4925,Z629,Z629⟩,⟨(R u65 Z1704 65),(R (R Z5597 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2581 u52 52),(R (R (R Z6648 u52 52) u99 99) u116 116),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3735⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5092 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1918 u117 117),(R Z5728 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2881,(R (R (R Z6876 u52 52) u104 104) u116 116),Z2881,Z2881⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4539 u117 117),Z194,Z194⟩,⟨Z1187,(R (R Z5257 u63 63) u127 127),Z1187,Z1187⟩,⟨(R Z2185 u122 122),Z6020,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3315 u127 127),Z7262,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4781 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1470,Z5492,Z1470,Z1470⟩,⟨(R u62 Z2362 62),Z6452,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3546,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4975 u93 93) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1751,Z5640,Z1751,Z1751⟩,⟨Z2657,Z6723,Z2657,Z2657⟩,Z3782⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1956,(R (R Z5752 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u57 Z2940 57),Z6924,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4180 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5135 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R Z1972 u104 104),Z5769,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2948 57),Z6963,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4560,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1200,(R Z5264 u117 117),Z1200,Z1200⟩,⟨(R u107 Z2219 107),Z6040,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3322,(R (R Z7288 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1510 62),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2377 126),Z6472,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3574,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z693 80),Z4984,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1756,Z5650,Z1756,Z1756⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z6729 u52 52) u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4316 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R (R Z5168 u84 84) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R (R Z5831 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z6987 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,Z4662,Z296,Z296⟩,⟨(R Z1234 u84 84),Z5300,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2258,(R Z6132 u28 28),Z2258,Z2258⟩,⟨Z3378,Z7367,Z3378,Z3378⟩⟩,⟨⟨(R u90 Z483 90),(R Z4863 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5534 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u107 Z2434 107),(R (R Z6528 u52 52) u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3620,(R (R (R (R Z7825 u52 52) u99 99) u104 104) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z748 71),(R Z5008 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,Z5670,Z1820,Z1820⟩,⟨(R u62 Z2783 62),Z6818,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4408 u93 93) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1114 82),Z5216,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u57 Z2089 57),(R (R Z5862 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7056,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),Z5431,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2294 u76 76),(R (R Z6228 u52 52) u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3437,(R (R Z7628 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z561,(R Z4906 u84 84),Z561,Z561⟩,⟨(R u80 Z1652 80),(R (R Z5581 u93 93) u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2512 57),(R (R Z6596 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5706 u63 63) u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2849 u63 63),(R Z6858 u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4496,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),Z5241,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z5968,Z2157,Z2157⟩,⟨(R u126 Z3198 126),(R (R (R Z7165 u52 52) u104 104) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4756 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1424 90),Z5466,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨Z3512,Z7708,Z3512,Z3512⟩⟩,⟨⟨(R Z650 u93 93),Z4934,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1729,Z5606,Z1729,Z1729⟩,⟨(R u82 Z2605 82),(R Z6676 u104 104),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3756⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R Z5107 u84 84) u93 93),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z1923 u117 117),(R (R Z5737 u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6893,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4201,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1027,(R Z5141 u84 84),Z1027,Z1027⟩,⟨(R Z1976 u104 104),Z5777,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2957 121),Z6971,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R (R Z4586 u63 63) u127 127),Z247,Z247⟩,⟨Z1207,Z5270,Z1207,Z1207⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6064 u28 28),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3335,(R Z7333 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),(R Z4827 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5515 u93 93),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6492,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3594,(R (R (R Z7780 u52 52) u99 99) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z719 7),Z4989,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,Z5655,Z1760,Z1760⟩,⟨Z2732,(R (R Z6746 u52 52) u116 116),Z2732,Z2732⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4340,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,(R Z5176 u84 84),Z1090,Z1090⟩,⟨Z2035,(R (R Z5837 u63 63) u127 127),Z2035,Z2035⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7003,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4684,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5304,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2262,(R Z6152 u104 104),Z2262,Z2262⟩,⟨Z3385,(R (R Z7393 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z488 u76 76),(R Z4883 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1606,(R (R Z5547 u93 93) u117 117),Z1606,Z1606⟩,⟨Z2459,(R (R Z6544 u28 28) u99 99),Z2459,Z2459⟩,⟨Z3644,(R (R Z7838 u52 52) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u80 Z788 80),(R Z5017 u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1827,(R (R Z5686 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u62 Z2790 62),(R Z6832 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1129,(R (R Z5221 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7105 u52 52) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4731 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1370,Z5446,Z1370,Z1370⟩,⟨Z2308,Z6248,Z2308,Z2308⟩,⟨Z3446,(R (R Z7641 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z606,(R Z4910 u84 84),Z606,Z606⟩,⟨(R u1 Z1669 1),Z5587,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2541 121),Z6616,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5059 u84 84) u93 93),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1888,Z5712,Z1888,Z1888⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6864 u99 99) u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z4511 u63 63) u127 127),Z161,Z161⟩,⟨(R u71 Z1169 71),Z5245,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,(R Z5992 u28 28),Z2164,Z2164⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7179,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1449,Z5471,Z1449,Z1449⟩,⟨Z2347,Z6420,Z2347,Z2347⟩,⟨Z3522,(R (R Z7728 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z660,Z4955,Z660,Z660⟩,⟨Z1740,Z5625,Z1740,Z1740⟩,⟨Z2626,(R (R (R Z6684 u52 52) u104 104) u116 116),Z2626,Z2626⟩,Z3761⟩,⟨⟨Z938,(R Z5116 u84 84),Z938,Z938⟩,⟨Z1931,Z5741,Z1931,Z1931⟩,⟨(R Z2926 u116 116),Z6901,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4207,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1047,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R Z5783 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z6975 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,(R Z4636 u117 117),Z270,Z270⟩,⟨Z1223,Z5275,Z1223,Z1223⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6084 u104 104),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3351,Z7339,Z3351,Z3351⟩⟩,⟨⟨Z453,(R Z4842 u76 76),Z453,Z453⟩,⟨Z1574,(R Z5519 u93 93),Z1574,Z1574⟩,⟨(R u126 Z2393 126),Z6500,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3611,(R Z7799 u99 99),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z725 7),Z4994,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1764,(R Z5659 u117 117),Z1764,Z1764⟩,⟨Z2743,(R (R Z6762 u52 52) u116 116),Z2743,Z2743⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4359,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1100,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1100,Z1100⟩,⟨Z2044,(R Z5847 u117 117),Z2044,Z2044⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7022 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4700,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5310,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u107 Z2271 107),Z6188,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3413,(R (R Z7586 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z517 u43 43),(R Z4891 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z5565 u63 63) u93 93) u127 127),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2484 80),(R Z6560 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3651⟩,⟨⟨(R u80 Z800 80),(R Z5032 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1836,Z5695,Z1836,Z1836⟩,⟨(R u126 Z2813 126),(R (R Z6841 u28 28) u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4467 u63 63) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1139 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5906,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3181 62),(R (R Z7126 u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4740 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1377,Z5452,Z1377,Z1377⟩,⟨Z2318,Z6264,Z2318,Z2318⟩,⟨Z3454,Z7654,Z3454,Z3454⟩⟩,⟨⟨Z621,Z4922,Z621,Z621⟩,⟨(R u65 Z1694 65),(R Z5594 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),(R (R Z6636 u99 99) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3715⟩,⟨⟨(R u65 Z853 65),(R Z5071 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R (R Z5716 u63 63) u127 127),Z1898,Z1898⟩,⟨(R Z2876 u127 127),(R Z6869 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4528,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z5252,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z6008,Z2177,Z2177⟩,⟨(R u126 Z3304 126),(R (R Z7246 u52 52) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4774 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1461,Z5488,Z1461,Z1461⟩,⟨(R u62 Z2356 62),Z6440,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3531,(R (R Z7736 u28 28) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z678 u16 16),(R Z4966 u93 93),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1746,Z5635,Z1746,Z1746⟩,⟨Z2633,Z6715,Z2633,Z2633⟩,Z3776⟩,⟨⟨Z958,(R Z5121 u84 84),Z958,Z958⟩,⟨Z1948,(R Z5747 u117 117),Z1948,Z1948⟩,⟨(R (R Z2930 u104 104) u116 116),Z6920,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5154 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5822 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6980 u52 52) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z292,(R (R Z4646 u63 63) u127 127),Z292,Z292⟩,⟨(R Z1230 u84 84),Z5295,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2254,Z6108,Z2254,Z2254⟩,⟨Z3372,(R Z7356 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4848 u63 63) u76 76) u127 127),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1584,(R Z5524 u93 93),Z1584,Z1584⟩,⟨(R Z2423 u43 43),(R Z6516 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3616,(R (R Z7813 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5002,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1790 u43 43),Z5664,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2774 62),(R (R Z6777 u52 52) u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4368 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨Z2053,(R (R Z5856 u63 63) u127 127),Z2053,Z2053⟩,⟨(R (R Z3094 u28 28) u64 64),Z7033,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4712 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z5426 u93 93),Z1341,Z1341⟩,⟨Z2279,(R Z6208 u99 99),Z2279,Z2279⟩,⟨Z3424,Z7608,Z3424,Z3424⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u80 Z1640 80),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2499 80),(R Z6576 u99 99),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3672⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5041 u63 63) u127 127),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5701 u63 63) u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2825,(R Z6849 u99 99),Z2825,Z2825⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4475,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z5235,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5942,Z2136,Z2136⟩,⟨(R u62 Z3193 62),Z7146,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z334,(R Z4749 u76 76),Z334,Z334⟩,⟨Z1390,Z5458,Z1390,Z1390⟩,⟨Z2330,Z6280,Z2330,Z2330⟩,⟨Z3503,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z632,Z4926,Z632,Z632⟩,⟨Z1712,Z5601,Z1712,Z1712⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6652 u99 99),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3739⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5095 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1919,(R (R Z5731 u63 63) u127 127),Z1919,Z1919⟩,⟨Z2882,(R (R Z6879 u52 52) u116 116),Z2882,Z2882⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4540 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,Z5258,Z1193,Z1193⟩,⟨(R Z2186 u122 122),(R (R Z6024 u52 52) u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3317,Z7268,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z4782 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1471,(R (R Z5493 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u62 Z2364 62),(R Z6456 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3547,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z683,(R Z4977 u93 93),Z683,Z683⟩,⟨Z1752,(R (R Z5642 u63 63) u127 127),Z1752,Z1752⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6724 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3783⟩,⟨⟨(R Z967 u84 84),(R Z5127 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z5761,Z1957,Z1957⟩,⟨(R u57 Z2942 57),(R Z6925 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4160 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5136 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1973 u104 104),(R (R Z5773 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2954 121),Z6965,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4564,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,Z5265,Z1203,Z1203⟩,⟨(R u107 Z2221 107),Z6052,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3326,Z7320,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4816 u76 76) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1515 62),(R (R Z5507 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2380 126),(R Z6476 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3579,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z703 u94 94),Z4985,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1757,(R (R Z5651 u63 63) u127 127),Z1757,Z1757⟩,⟨(R Z2665 u99 99),Z6737,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4327,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1080,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1080,Z1080⟩,⟨(R u71 Z2019 71),(R Z5832 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R (R Z6990 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z297,(R (R Z4670 u63 63) u127 127),Z297,Z297⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨Z2259,Z6136,Z2259,Z2259⟩,⟨Z3380,Z7371,Z3380,Z3380⟩⟩,⟨⟨Z484,(R (R Z4864 u76 76) u117 117),Z484,Z484⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5537 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u107 Z2440 107),Z6529,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3632,(R (R (R Z7828 u52 52) u99 99) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5011 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R (R Z5671 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u62 Z2786 62),Z6820,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4411 u93 93),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1115 82),(R Z5218 u117 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 Z2091 57),(R Z5863 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3120 u122 122),Z7062,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4725 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),Z5436,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z6232,Z2295,Z2295⟩,⟨Z3439,(R (R Z7632 u52 52) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4907 u84 84) u93 93),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1654 u94 94),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2518 57),Z6600,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩,⟨⟨(R u1 Z827 1),(R (R Z5055 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R (R Z5707 u63 63) u127 127),Z1871,Z1871⟩,⟨(R Z2850 u63 63),Z6859,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z4504,Z141,Z141⟩,⟨(R u71 Z1163 71),Z5242,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,Z5980,Z2159,Z2159⟩,⟨(R u126 Z3201 126),(R (R Z7168 u52 52) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4760 u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1427,Z5467,Z1427,Z1427⟩,⟨Z2344,Z6408,Z2344,Z2344⟩,⟨Z3515,(R (R (R Z7716 u52 52) u99 99) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R Z651 u93 93),Z4935,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1734,(R (R Z5607 u63 63) u127 127),Z1734,Z1734⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6680 u104 104),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3758⟩,⟨⟨Z917,(R (R Z5112 u84 84) u93 93),Z917,Z917⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨Z2908,Z6895,Z2908,Z2908⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4203,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,(R Z5142 u84 84),Z1032,Z1032⟩,⟨Z1977,(R (R Z5778 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2958 121),(R Z6972 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z267,(R (R Z4587 u63 63) u127 127),Z267,Z267⟩,⟨Z1210,Z5271,Z1210,Z1210⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6068,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3337,Z7334,Z3337,Z3337⟩⟩,⟨⟨Z436,(R Z4835 u76 76),Z436,Z436⟩,⟨Z1554,(R Z5516 u93 93),Z1554,Z1554⟩,⟨(R u126 Z2388 126),(R Z6496 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3595,(R (R (R Z7789 u52 52) u104 104) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4990 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,Z5656,Z1761,Z1761⟩,⟨Z2735,Z6753,Z2735,Z2735⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4344,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1097 u18 18),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2036,(R (R Z5842 u63 63) u127 127),Z2036,Z2036⟩,⟨(R u121 Z3048 121),Z7010,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4691 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5306 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2268,Z6168,Z2268,Z2268⟩,⟨Z3386,Z7569,Z3386,Z3386⟩⟩,⟨⟨Z499,(R Z4884 u76 76),Z499,Z499⟩,⟨Z1608,(R Z5548 u93 93),Z1608,Z1608⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6548 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3645,(R (R (R Z7844 u52 52) u104 104) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5020 u63 63) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1829,Z5691,Z1829,Z1829⟩,⟨(R u62 Z2792 62),(R Z6834 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5222 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7107,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4732 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1372,Z5447,Z1372,Z1372⟩,⟨Z2310,Z6252,Z2310,Z2310⟩,⟨Z3447,(R Z7646 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z609,(R Z4913 u84 84),Z609,Z609⟩,⟨(R u1 Z1672 1),Z5588,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6620,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5060 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1893,(R Z5713 u117 117),Z1893,Z1893⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6865 u99 99),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨Z162,(R (R Z4512 u63 63) u127 127),Z162,Z162⟩,⟨(R u71 Z1171 71),(R (R Z5246 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2167,Z5996,Z2167,Z2167⟩,⟨(R u126 Z3301 126),Z7185,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4771 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1450,(R (R Z5472 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2348,(R Z6424 u99 99),Z2348,Z2348⟩,⟨Z3524,(R (R Z7730 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z661,Z4959,Z661,Z661⟩,⟨Z1741,(R (R Z5631 u63 63) u127 127),Z1741,Z1741⟩,⟨Z2630,(R Z6688 u104 104),Z2630,Z2630⟩,Z3762⟩,⟨⟨Z940,(R Z5117 u84 84),Z940,Z940⟩,⟨Z1937,(R (R Z5742 u63 63) u127 127),Z1937,Z1937⟩,⟨(R (R Z2927 u104 104) u116 116),Z6909,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4223,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1049,(R Z5149 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6976,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z288,Z4640,Z288,Z288⟩,⟨Z1224,(R (R Z5276 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6092,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3352,Z7340,Z3352,Z3352⟩⟩,⟨⟨Z455,(R (R Z4845 u76 76) u117 117),Z455,Z455⟩,⟨(R Z1577 u63 63),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2394 126),Z6504,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,(R (R (R Z7801 u52 52) u99 99) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4995,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1787 u43 43),Z5660,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2744,Z6767,Z2744,Z2744⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4360,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1101 u18 18),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2047,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2047,Z2047⟩,⟨Z3071,Z7023,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4706 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5311 u63 63) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u107 Z2273 107),Z6192,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3415,(R Z7593 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1637,(R Z5569 u93 93),Z1637,Z1637⟩,⟨(R u80 Z2487 80),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3658⟩,⟨⟨(R u80 Z804 80),(R (R Z5035 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1844 u52 52),Z5696,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2815 126),(R Z6844 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3868⟩⟩,⟨⟨⟨Z88,(R (R Z4468 u63 63) u127 127),Z88,Z88⟩,⟨(R u7 Z1141 7),(R Z5232 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5918,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3183 62),(R Z7133 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4741 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,(R (R Z5453 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2319,(R Z6268 u99 99),Z2319,Z2319⟩,⟨Z3456,(R (R Z7676 u52 52) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z625,(R Z4923 u93 93),Z625,Z625⟩,⟨(R u65 Z1695 65),Z5595,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z6640 u99 99),Z2560,Z2560⟩,Z3732⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1899,Z5725,Z1899,Z1899⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6872 u52 52) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4532,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1182,(R Z5254 u117 117),Z1182,Z1182⟩,⟨Z2180,(R Z6012 u104 104),Z2180,Z2180⟩,⟨(R u126 Z3305 126),(R Z7253 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z387,(R Z4777 u76 76),Z387,Z387⟩,⟨Z1464,Z5489,Z1464,Z1464⟩,⟨(R u62 Z2358 62),(R (R Z6443 u52 52) u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3534,(R Z7737 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z679 80),(R Z4967 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1749,(R (R Z5637 u63 63) u127 127),Z1749,Z1749⟩,⟨(R Z2635 u52 52),Z6719,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3778⟩,⟨⟨Z961,(R Z5124 u84 84),Z961,Z961⟩,⟨Z1949,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1949,Z1949⟩,⟨(R u57 Z2938 57),Z6921,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4249 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5155 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5827 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6984,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z293,(R (R Z4647 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1231 u84 84),Z5296,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2255,Z6120,Z2255,Z2255⟩,⟨Z3373,(R Z7358 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z472 90),(R Z4851 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1585,(R Z5525 u93 93),Z1585,Z1585⟩,⟨(R (R Z2427 u43 43) u63 63),Z6519,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3617,(R (R Z7818 u99 99) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z742 71),Z5004,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1791 u43 43),Z5665,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2777 62),(R Z6811 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4380 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1108 82),(R Z5208 u93 93),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2054,(R Z5857 u117 117),Z2054,Z2054⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7037,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4716 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1352,(R (R Z5427 u93 93) u117 117),Z1352,Z1352⟩,⟨Z2280,Z6212,Z2280,Z2280⟩,⟨Z3425,(R (R (R Z7616 u52 52) u99 99) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z548,(R (R (R Z4902 u63 63) u76 76) u127 127),Z548,Z548⟩,⟨(R u80 Z1642 80),(R (R Z5577 u93 93) u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2501 u104 104),Z6580,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3674⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5046 u63 63) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5703 u117 117),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2826,Z6852,Z2826,Z2826⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4476,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z5237,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2141,Z5956,Z2141,Z2141⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7147 u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,Z5459,Z1391,Z1391⟩,⟨Z2332,Z6284,Z2332,Z2332⟩,⟨Z3505,(R Z7700 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z646 u93 93),Z4930,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1723,Z5602,Z1723,Z1723⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z6656 u104 104),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3750⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5096 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z1920 u117 117),Z5732,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2888,(R (R Z6881 u52 52) u116 116),Z2888,Z2888⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4548,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,Z5261,Z1195,Z1195⟩,⟨(R Z2187 u122 122),Z6028,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3318,(R (R (R Z7276 u52 52) u99 99) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1472,(R Z5495 u117 117),Z1472,Z1472⟩,⟨(R u62 Z2365 62),Z6460,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3550,(R (R (R (R Z7752 u28 28) u52 52) u99 99) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z687,(R (R (R Z4978 u63 63) u93 93) u127 127),Z687,Z687⟩,⟨Z1753,(R Z5643 u117 117),Z1753,Z1753⟩,⟨(R Z2661 u116 116),Z6725,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3784⟩,⟨⟨(R Z968 u84 84),(R Z5128 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1960,Z5762,Z1960,Z1960⟩,⟨(R u57 Z2943 57),Z6926,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z1974 u104 104),Z5774,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2955 121),Z6967,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4575 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1205,Z5266,Z1205,Z1205⟩,⟨(R u107 Z2222 107),Z6056,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3328,(R Z7322 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4819 u76 76) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1516 62),(R (R Z5508 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2382 126),Z6484,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3589,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z705,(R Z4987 u117 117),Z705,Z705⟩,⟨Z1758,(R (R Z5652 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2723,Z6739,Z2723,Z2723⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1084,(R Z5173 u84 84),Z1084,Z1084⟩,⟨(R u71 Z2023 71),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z6995 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z298,(R (R Z4671 u63 63) u127 127),Z298,Z298⟩,⟨(R u57 Z1248 57),(R (R Z5302 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,(R Z6144 u99 99),Z2260,Z2260⟩,⟨Z3382,Z7384,Z3382,Z3382⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1604 u127 127),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2451 u127 127),Z6532,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3633,(R (R (R Z7830 u52 52) u99 99) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z751 71),Z5013,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z5681,Z1823,Z1823⟩,⟨(R u62 Z2787 62),(R (R Z6827 u52 52) u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4416 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1121 82),Z5219,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u57 Z2093 57),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7095,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4727 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R (R Z5442 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2299,Z6244,Z2299,Z2299⟩,⟨Z3443,(R Z7633 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4908 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1659,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2525 57),(R Z6604 u99 99),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3696⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5056 u63 63) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1876,Z5710,Z1876,Z1876⟩,⟨Z2857,(R (R Z6861 u52 52) u116 116),Z2857,Z2857⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z155,Z4508,Z155,Z155⟩,⟨(R u71 Z1165 71),(R Z5243 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2161,Z5984,Z2161,Z2161⟩,⟨(R u126 Z3202 126),Z7176,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1433 90),Z5468,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2345,(R Z6412 u28 28),Z2345,Z2345⟩,⟨Z3517,(R Z7723 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z652,(R (R Z4936 u63 63) u127 127),Z652,Z652⟩,⟨Z1735,Z5614,Z1735,Z1735⟩,⟨Z2613,(R (R (R Z6681 u52 52) u104 104) u116 116),Z2613,Z2613⟩,Z3759⟩,⟨⟨Z922,(R (R Z5113 u84 84) u93 93),Z922,Z922⟩,⟨Z1925,(R Z5739 u117 117),Z1925,Z1925⟩,⟨Z2913,(R Z6896 u104 104),Z2913,Z2913⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4204,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,(R Z5145 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z5780,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z6973,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z268,(R (R Z4588 u63 63) u127 127),Z268,Z268⟩,⟨Z1217,(R Z5273 u117 117),Z1217,Z1217⟩,⟨(R u107 Z2238 107),(R Z6076 u99 99),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3339,Z7335,Z3339,Z3339⟩⟩,⟨⟨Z440,(R (R (R Z4837 u63 63) u76 76) u127 127),Z440,Z440⟩,⟨Z1556,(R (R Z5517 u93 93) u117 117),Z1556,Z1556⟩,⟨(R u126 Z2390 126),Z6497,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3596,(R (R Z7792 u52 52) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z722 7),Z4991,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,Z5657,Z1762,Z1762⟩,⟨Z2738,(R Z6757 u99 99),Z2738,Z2738⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4348,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1098 u18 18),(R Z5180 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2041,Z5845,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7018 u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4692 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),(R Z5307 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2269 107),Z6172,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3388,Z7572,Z3388,Z3388⟩⟩,⟨⟨Z514,(R (R (R Z4888 u63 63) u76 76) u127 127),Z514,Z514⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5550 u63 63) u93 93) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6552 u28 28) u104 104),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3647,(R (R (R Z7846 u52 52) u104 104) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u80 Z798 80),Z5029,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1831,(R (R Z5692 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u126 Z2809 126),(R (R Z6837 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4423,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1135 7),(R Z5229 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z5872 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7108 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4734 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1373,Z5448,Z1373,Z1373⟩,⟨Z2313,(R Z6256 u28 28),Z2313,Z2313⟩,⟨Z3451,(R Z7648 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z615,(R Z4914 u84 84),Z615,Z615⟩,⟨(R u1 Z1674 1),Z5591,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z6628,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3712⟩,⟨⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z5714,Z1895,Z1895⟩,⟨(R Z2874 u117 117),(R Z6866 u99 99),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z163,Z4516,Z163,Z163⟩,⟨(R u71 Z1172 71),Z5247,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2173,Z6000,Z2173,Z2173⟩,⟨(R u126 Z3302 126),(R (R Z7225 u52 52) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4772 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1455,Z5482,Z1455,Z1455⟩,⟨(R u62 Z2351 62),Z6428,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3525,(R (R Z7732 u52 52) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R Z675 u16 16),Z4960,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1743,Z5632,Z1743,Z1743⟩,⟨Z2631,Z6708,Z2631,Z2631⟩,Z3763⟩,⟨⟨Z942,(R Z5119 u84 84),Z942,Z942⟩,⟨Z1945,(R Z5743 u117 117),Z1945,Z1945⟩,⟨(R Z2928 u104 104),Z6911,(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4239 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),(R Z5150 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6977 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,Z4644,Z289,Z289⟩,⟨Z1228,(R (R Z5291 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2242,Z6100,Z2242,Z2242⟩,⟨Z3353,(R (R Z7341 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z461 u26 26),(R Z4846 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1578 u63 63),(R Z5521 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2396,(R Z6508 u99 99),Z2396,Z2396⟩,⟨Z3614,(R Z7808 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5000,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨Z2745,(R Z6772 u99 99),Z2745,Z2745⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4366 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1102 u18 18),(R Z5190 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2051,(R (R Z5851 u63 63) u127 127),Z2051,Z2051⟩,⟨(R (R Z3092 u52 52) u64 64),Z7026,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4707 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5312 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u107 Z2274 107),(R Z6196 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3420,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u80 Z1638 80),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2490 80),(R Z6568 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3663⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5036,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1859,(R (R Z5697 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u126 Z2816 126),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4471,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5233 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R Z5926 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3191 62),Z7141,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4743 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1387,Z5454,Z1387,Z1387⟩,⟨Z2320,Z6272,Z2320,Z2320⟩,⟨Z3498,(R (R Z7683 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z626,Z4924,Z626,Z626⟩,⟨(R u65 Z1703 65),Z5596,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2566,(R Z6644 u99 99),Z2566,Z2566⟩,Z3733⟩,⟨⟨(R u82 Z897 82),(R Z5091 u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1902,Z5726,Z1902,Z1902⟩,⟨Z2878,(R Z6874 u104 104),Z2878,Z2878⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4536,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1183,Z5255,Z1183,Z1183⟩,⟨(R Z2183 u122 122),Z6016,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3306 126),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4778 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1469,Z5491,Z1469,Z1469⟩,⟨(R u62 Z2360 62),Z6448,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3545,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z680 80),(R Z4973 u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1750,(R Z5639 u117 117),Z1750,Z1750⟩,⟨Z2652,Z6720,Z2652,Z2652⟩,Z3780⟩,⟨⟨(R Z964 u84 84),(R Z5125 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,(R (R Z5751 u63 63) u127 127),Z1955,Z1955⟩,⟨(R u57 Z2939 57),(R Z6922 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4135 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4251 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z5828 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6985 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4648 u63 63) u127 127),Z294,Z294⟩,⟨Z1232,(R (R Z5297 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2256,Z6124,Z2256,Z2256⟩,⟨Z3375,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z473,(R (R (R Z4858 u63 63) u76 76) u127 127),Z473,Z473⟩,⟨(R Z1600 u93 93),(R Z5527 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2428 107),Z6524,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3618,(R Z7820 u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z745 71),Z5005,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,⟨(R u62 Z2780 62),Z6814,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4392 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1109 82),Z5209,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2055,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2055,Z2055⟩,⟨Z3116,Z7041,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z5429 u93 93),Z1358,Z1358⟩,⟨Z2282,(R Z6216 u104 104),Z2282,Z2282⟩,⟨Z3427,(R Z7623 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z550,(R (R (R Z4903 u63 63) u76 76) u127 127),Z550,Z550⟩,⟨(R u80 Z1649 80),(R Z5578 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2507,(R Z6584 u104 104),Z2507,Z2507⟩,Z3675⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5047 u117 117),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2828,(R (R Z6854 u52 52) u116 116),Z2828,Z2828⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4491,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),Z5239,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,Z5960,Z2145,Z2145⟩,⟨(R u126 Z3195 126),(R (R (R Z7156 u52 52) u99 99) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4751 u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,Z5462,Z1393,Z1393⟩,⟨Z2336,(R (R Z6288 u52 52) u116 116),Z2336,Z2336⟩,⟨Z3509,Z7701,Z3509,Z3509⟩⟩,⟨⟨Z647,Z4931,Z647,Z647⟩,⟨Z1724,Z5603,Z1724,Z1724⟩,⟨(R (R Z2586 u18 18) u52 52),Z6664,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3752⟩,⟨⟨(R u82 Z909 82),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1921 u117 117),Z5733,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6883 u52 52) u116 116),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4551 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,Z5262,Z1197,Z1197⟩,⟨(R Z2188 u122 122),Z6032,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3319,(R Z7283 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R Z4802 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1504 62),(R (R Z5498 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2367 62),Z6464,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3551,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u80 Z689 80),Z4979,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1754,(R (R Z5646 u63 63) u127 127),Z1754,Z1754⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6726 u104 104),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3789⟩,⟨⟨Z976,(R Z5132 u84 84),Z976,Z976⟩,⟨Z1969,(R (R Z5767 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z6928,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4172 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31537 ok31537)
