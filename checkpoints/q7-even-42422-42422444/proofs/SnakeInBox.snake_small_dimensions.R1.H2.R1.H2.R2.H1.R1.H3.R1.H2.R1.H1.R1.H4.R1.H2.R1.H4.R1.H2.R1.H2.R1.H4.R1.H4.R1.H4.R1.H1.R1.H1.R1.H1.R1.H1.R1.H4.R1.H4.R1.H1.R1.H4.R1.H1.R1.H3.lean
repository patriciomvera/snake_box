import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s41492 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571943735320) (lf 7674755353052736733222) (lf 90117)) (node (lf 270365) (lf 8486340029205837201436) (lf 270365) (lf 270365)) (node (lf 15638077641) (lf 1026920777310191670) (lf 15638077641) (lf 15638077641)) (node (lf 16040943847) (lf 8781343810401557757964) (lf 16040943847) (lf 16040943847))) (node (node (lf 385041) (lf 125353386082356) (lf 122060287754334) (lf 385041)) (node (lf 26940786663433) (lf 954863182198259752) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 8634103157169387765832) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 7674593213570546450452) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 126451891093515) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 819749695953223724) (lf 3691421747) (lf 3691421747)) (node (lf 122060489244826) (lf 101166210785318) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178801) (lf 8560199059796312801302) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 8412634115505134338072) (lf 1269787) (lf 1269787)) (node (lf 2621488) (lf 1026922976333217844) (lf 2621488) (lf 2621488)) (node (lf 131407277777123) (lf 972868788104249352) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539291) (lf 7674737335355692335136) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597603) (lf 1026906483658555403) (lf 1044936280431722544) (lf 1597603)) (node (lf 1351843) (lf 8633995046589074866204) (lf 1351843) (lf 1351843)) (node (lf 113813212455107) (lf 900822188109135930) (lf 113813212455107) (lf 113813212455107)) (node (lf 1712305) (lf 7305658327697637818380) (lf 1712305) (lf 1712305))) (node (node (lf 1695903) (lf 102260353220619) (lf 8560289158177139441734) (lf 1695903)) (node (lf 12550791331) (lf 109956934729768) (lf 12550791331) (lf 12550791331)) (node (lf 6107603027) (lf 8412697194487219961932) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 8191246162823429537812) (lf 3195149) (lf 3195149))) (node (node (lf 30238650343447) (lf 83566373699608) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387172460461588500) (lf 900814489246040108) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14966964382) (lf 5903624711100845686792) (lf 14966964382) (lf 14966964382)) (node (lf 3391803) (lf 8560009910810986151962) (lf 3391803) (lf 3391803))) (node (node (lf 981871590655615122) (lf 1026904285978066968) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13758963907) (lf 1035940071326974004) (lf 13758963907) (lf 13758963907)) (node (lf 9076870068535266394310) (lf 1071957875511640072) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211625) (lf 828753601907441700) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1630343) (lf 9060401192) (lf 14497071288) (lf 1630343)) (node (lf 55528894275589) (lf 981870488727535644) (lf 55528894275589) (lf 55528894275589)) (node (lf 59928820162635) (lf 1035930175722405946) (lf 59928820162635) (lf 59928820162635)) (node (lf 1728691) (lf 972886380558991372) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 109960223457352) (lf 11879456909) (lf 11879456909)) (node (lf 1351139264859242508) (lf 1053958868151468072) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1531287650685304852) (lf 8634058127770183745620) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3162391) (lf 855771900197208086) (lf 3162391) (lf 3162391))) (node (node (lf 819742003801809030) (lf 8412490000317058220056) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 100617327796375) (lf 8486457131592242069548) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772475619) (lf 972859992011096072) (lf 15772475619) (lf 15772475619)) (node (lf 3293511) (lf 8191246166121964421146) (lf 3293511) (lf 3293511))) (node (node (lf 88521223348365) (lf 7527046286976412385308) (lf 88521223348365) (lf 88521223348365)) (node (lf 47833655337027) (lf 1053962166686400564) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500509225) (lf 8560226073697495678984) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506547) (lf 1071957877390688292) (lf 3506547) (lf 3506547)))) (node (node (node (lf 614411) (lf 1026915279751708683) (lf 1044949475108126800) (lf 614411)) (node (lf 88858040197222780681601030) (lf 1053936877918584872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 8486421118188385828936) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 972859992816402452) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 128651921014870) (lf 5570224147) (lf 5570224147)) (node (lf 1564847) (lf 128650914381864) (lf 1564847) (lf 1564847)) (node (lf 14564360344) (lf 126451891093590) (lf 14564360344) (lf 14564360344)) (node (lf 3473693) (lf 104465953898518) (lf 3473693) (lf 3473693))) (node (node (lf 88520954912905) (lf 8412535036313332006936) (lf 88520954912905) (lf 88520954912905)) (node (lf 21072666674) (lf 1035922480349102124) (lf 21072666674) (lf 21072666674)) (node (lf 15369789605) (lf 7674566185375712411656) (lf 15369789605) (lf 15369789605)) (node (lf 3342673) (lf 972868789714862112) (lf 3342673) (lf 3342673))) (node (node (lf 14966595743) (lf 1053928081825628188) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177349128326) (lf 8043681236124437119030) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962059) (lf 7674512144379207122956) (lf 131407411962059) (lf 131407411962059)) (node (lf 3473789) (lf 104465954029606) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 155659) (lf 954846692946640920) (lf 8191291208715307974694) (lf 155659)) (node (lf 88521223381137) (lf 7822320292945868685340) (lf 88521223381137) (lf 88521223381137)) (node (lf 15638012041) (lf 8412697182392592056374) (lf 15638012041) (lf 15638012041)) (node (lf 16040911023) (lf 828750301761896460) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 128651921014836) (lf 7674755370644922777670) (lf 385055)) (node (lf 57727649128485) (lf 100063611633704) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465225) (lf 1053952272021405768) (lf 5436465225) (lf 5436465225)) (node (lf 3318163) (lf 7305703368091958116372) (lf 3318163) (lf 3318163))) (node (node (lf 83418980840616371656237060) (lf 6346382606463792283672) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3959840803) (lf 819749698234925100) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 5903588682303826657288) (lf 1826911) (lf 1826911)) (node (lf 3326257) (lf 999917874599149590) (lf 3326257) (lf 3326257))) (node (node (lf 85232590957989897410068490) (lf 8412670144302153367576) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 918844280247222324) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 7305703361494888349704) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440993) (lf 7674755349754201849888) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 1053928081825431563) (lf 7674737344151785357360) (lf 2483101701)) (node (lf 12013854883) (lf 8412670146501176623132) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 8412634134196832010298) (lf 129206375243971) (lf 129206375243971)) (node (lf 974947) (lf 8781397853597086302220) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1035930175722176523) (lf 999917878088810570) (lf 1140957193)) (node (lf 102266259734690) (lf 1053952271081603112) (lf 102266259734690) (lf 102266259734690)) (node (lf 5839151171) (lf 8486529206778466173004) (lf 5839151171) (lf 5839151171)) (node (lf 3326221) (lf 972891878654083092) (lf 3326221) (lf 3326221))) (node (node (lf 84022336846697872777953286) (lf 918817891967893528) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1396180759362289686) (lf 8633977040986658373676) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 23623090208) (lf 7305577260705321746440) (lf 23623090208) (lf 23623090208)) (node (lf 3522875) (lf 7305658335394219212826) (lf 3522875) (lf 3522875))) (node (node (lf 1286173) (lf 819740897712603164) (lf 1286173) (lf 1286173)) (node (lf 15369609411) (lf 981901273039798324) (lf 15369609411) (lf 15369609411)) (node (lf 9076870068535266164902) (lf 999903580008464392) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391851) (lf 8560036937906308562980) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79790579942186610048679940) (lf 126452897726504) (lf 909835988728627270) (lf 79790579942186610048679940)) (node (lf 125355869642914) (lf 8634112140179386712092) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495254455284244554) (lf 8486484160886587736122) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 958549) (lf 972888579582279692) (lf 958549) (lf 958549))) (node (node (lf 14026940553) (lf 1053954470104891403) (lf 14026940553) (lf 14026940553)) (node (lf 11611185293) (lf 126450683002920) (lf 11611185293) (lf 11611185293)) (node (lf 14564368533) (lf 1026937271326900308) (lf 14564368533) (lf 14564368533)) (node (lf 3293463) (lf 8191075027137100775446) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 900803493190074392) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 1026915279752052780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772442787) (lf 828747002958528520) (lf 15772442787) (lf 15772442787)) (node (lf 3457353) (lf 6493992592248802672672) (lf 3457353) (lf 3457353))) (node (node (lf 86321998758028) (lf 8412490002516081475612) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687899719) (lf 125352379449396) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608659657) (lf 8560289124092278980616) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408249) (lf 8191246171619522560036) (lf 3408249) (lf 3408249)))) (node (node (node (lf 81000833945388945089052676) (lf 102258474123275) (lf 130856380727406) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 109955995041832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 8486457146985404858440) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583272) (lf 972862191839690772) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161191059) (lf 1026940570868416602) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 918828887084269612) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 1026940569861783642) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 118759605059606) (lf 3195173) (lf 3195173))) (node (node (lf 119307280490633) (lf 7822257240352062128152) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325107) (lf 918834384642424884) (lf 12819325107) (lf 12819325107)) (node (lf 57731273482311) (lf 8781370829800298774536) (lf 57731273482311) (lf 57731273482311)) (node (lf 3473749) (lf 7674638256163890004000) (lf 3473749) (lf 3473749))) (node (node (lf 12819095703) (lf 7822239228152575868956) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 900819989085880374) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742821) (lf 8781316788803793485836) (lf 7315742821) (lf 7315742821)) (node (lf 3383707) (lf 118759605190694) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 774704900767711243) (lf 1044953871946678310) (lf 548883)) (node (lf 88521290514576) (lf 8486403079600620503068) (lf 88521290514576) (lf 88521290514576)) (node (lf 128107668906121) (lf 8634103147273783115830) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927441) (lf 972865489837752332) (lf 16040927441) (lf 16040927441))) (node (node (lf 1187975) (lf 900819990092513334) (lf 8781560015069509140550) (lf 1187975)) (node (lf 10920940892388331929608) (lf 102260353220648) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14027448525) (lf 8486457149184428113996) (lf 14027448525) (lf 14027448525)) (node (lf 3383707) (lf 936849887495585812) (lf 3383707) (lf 3383707))) (node (node (lf 117108525703317) (lf 7379400274593406222360) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388627) (lf 837764094462738476) (lf 12282388627) (lf 12282388627)) (node (lf 6376054815) (lf 7305541231908302716936) (lf 6376054815) (lf 6376054815)) (node (lf 3473717) (lf 8781695096670051434518) (lf 3473717) (lf 3473717))) (node (node (lf 102814874558611) (lf 981868287690981400) (lf 102814874558611) (lf 102814874558611)) (node (lf 1663171) (lf 1026930672914726964) (lf 1663171) (lf 1663171)) (node (lf 128108608413863) (lf 8560081958509419560968) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391845) (lf 8191291205416773091360) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 9060122664) (lf 7674755358550294872112) (lf 1105927)) (node (lf 1351717) (lf 981870486714236956) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 954865381355978810) (lf 129207314800843) (lf 129207314800843)) (node (lf 811059) (lf 104465953816588) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 918844284206678088) (lf 1044953874765250640) (lf 2214731785)) (node (lf 128655344124066) (lf 981896874993221672) (lf 128655344124066) (lf 128655344124066)) (node (lf 14698586323) (lf 1035940072535146572) (lf 14698586323) (lf 14698586323)) (node (lf 3260687) (lf 8560289130689348747284) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279781031942) (lf 1035911484024356888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 8043699245025388494892) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 8191020976244990836744) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 891813891624452122) (lf 3440961) (lf 3440961))) (node (node (lf 18143888187405) (lf 85767678656540) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674953) (lf 116556286296116) (lf 15369674953) (lf 15369674953)) (node (lf 57731273498697) (lf 8191246156226359771144) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244399) (lf 972874287541518372) (lf 3244399) (lf 3244399)))) (node (node (node (lf 110511187435657) (lf 819749693805658123) (lf 1044943977549987910) (lf 110511187435657)) (node (lf 1368103) (lf 819749693805658152) (lf 1368103) (lf 1368103)) (node (lf 14027432139) (lf 8634103149472806371386) (lf 14027432139) (lf 14027432139)) (node (lf 8121147495) (lf 999917873928060940) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252833928) (lf 1026937272333533268) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 1035947767908483112) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 1026940568519524438) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 828753600967917590) (lf 3195163) (lf 3195163))) (node (node (lf 88520954929301) (lf 981868287690702872) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651826838) (lf 8412697176895033917484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 59930162520101) (lf 8191047997842755108872) (lf 59930162520101) (lf 59930162520101)) (node (lf 3342667) (lf 972867690203217952) (lf 3342667) (lf 3342667))) (node (node (lf 2214846487) (lf 819740897712701468) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 7527109351664846848054) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 5903624713299868942348) (lf 1925227) (lf 1925227)) (node (lf 3506553) (lf 999917875538673700) (lf 3506553) (lf 3506553)))) (node (node (node (lf 112710479126669) (lf 112159246352436) (lf 936857586895552582) (lf 112710479126669)) (node (lf 819750800901554310) (lf 119852807651368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448523) (lf 1026930672914841672) (lf 14027448523) (lf 14027448523)) (node (lf 25502318700) (lf 972865490374623252) (lf 25502318700) (lf 25502318700))) (node (node (lf 12013756563) (lf 119855828107354) (lf 12013756563) (lf 12013756563)) (node (lf 3288703017) (lf 1026915279751774252) (lf 3288703017) (lf 3288703017)) (node (lf 1558297154224209946) (lf 8634112179761805312100) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260711) (lf 999903580947988502) (lf 3260711) (lf 3260711))) (node (node (lf 119309428072601) (lf 8043681219631762702360) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911309487) (lf 1026920777309929524) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808365639) (lf 7305649318299359805448) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408215) (lf 909828290536620064) (lf 3408215) (lf 3408215))) (node (node (lf 1318945) (lf 8486322014807327686684) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 8486421108292781178934) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 972859992279531532) (lf 7315693613) (lf 7315693613)) (node (lf 3506559) (lf 891817190964641830) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335431) (lf 954848891969896476) (lf 891813893100847152) (lf 1335431)) (node (lf 2617548835) (lf 918820091662532636) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 8043681238323460374586) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040730801) (lf 855774098549407756) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302663) (lf 900822184887795723) (lf 8781587036667273412678) (lf 1302663)) (node (lf 15772016813) (lf 1053944574500093992) (lf 15772016813) (lf 15772016813)) (node (lf 14027399313) (lf 1026932871938097228) (lf 14027399313) (lf 14027399313)) (node (lf 3260681) (lf 936853186030469140) (lf 3260681) (lf 3260681))) (node (node (lf 116558702747794) (lf 8486204919017992585240) (lf 116558702747794) (lf 116558702747794)) (node (lf 29140480991253) (lf 8633913990591875072044) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967062734) (lf 8190984947447971807240) (lf 14967062734) (lf 14967062734)) (node (lf 3408183) (lf 7305631313796454940698) (lf 3408183) (lf 3408183))) (node (node (lf 120407194820755) (lf 8412697165899917639704) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161600707) (lf 954875276826345524) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 936849886690279432) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359079) (lf 8560289137286418513952) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 109960223064104) (lf 1044953872617766960) (lf 581639)) (node (lf 24741763391493) (lf 85769960734748) (lf 24741763391493) (lf 24741763391493)) (node (lf 1053962173398221003) (lf 8634031091878768312378) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2023635) (lf 999900281742016524) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1026930675263766600) (lf 1071984269159415912) (lf 5436088337)) (node (lf 59926672416781) (lf 112158239719464) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 1035944469373567060) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 7305604289999667413014) (lf 3195157) (lf 3195157))) (node (node (lf 100615985488019) (lf 6862963498122637312024) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 918828890037256236) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504023779) (lf 6124994647185017716744) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 1044936278955327514) (lf 3162439) (lf 3162439))) (node (node (lf 1279039888305586188) (lf 1053928081825529884) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125358554284226) (lf 128649974693940) (lf 125358554284226) (lf 125358554284226)) (node (lf 57731273269289) (lf 8191264170624869285896) (lf 57731273269289) (lf 57731273269289)) (node (lf 3482023) (lf 936849888569327652) (lf 3482023) (lf 3482023)))) (node (node (node (lf 109961364447366) (lf 918828887084204043) (lf 999910180299456586) (lf 109961364447366)) (node (lf 56628540153895) (lf 954857684640038952) (lf 56628540153895) (lf 56628540153895)) (node (lf 114362968260748) (lf 1053944575440011322) (lf 114362968260748) (lf 114362968260748)) (node (lf 974935) (lf 6124994653782087483412) (lf 974935) (lf 974935))) (node (node (lf 3422724115) (lf 1053958868151468043) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 1053967664244621352) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 1035953265466703958) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326235) (lf 8560036930209727168534) (lf 3326235) (lf 3326235))) (node (node (lf 119307817394327) (lf 83570937200664) (lf 119307817394327) (lf 119307817394327)) (node (lf 12416630936) (lf 8486529189186280128556) (lf 12416630936) (lf 12416630936)) (node (lf 13134604255219359170596) (lf 828750301493461000) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490125) (lf 828753601639006240) (lf 3490125) (lf 3490125))) (node (node (lf 6375596055) (lf 85767678754844) (lf 6375596055) (lf 6375596055)) (node (lf 927851487757353094) (lf 8633913996089433210934) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1630363545496281186) (lf 828743704692031500) (lf 1630363545496281186) (lf 1630363545496281186)) (node (lf 3375485) (lf 7305703377987562766374) (lf 3375485) (lf 3375485)))) (node (node (node (lf 112160656195725) (lf 9060401204) (lf 118760813346890) (lf 112160656195725)) (node (lf 8486322024707295297670) (lf 8053489704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 8412697192288196706376) (lf 13893198023) (lf 13893198023)) (node (lf 25636487262) (lf 7674584206371291693076) (lf 25636487262) (lf 25636487262))) (node (node (lf 46732801122323) (lf 1053967664244621323) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 6863008545114027376684) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066907) (lf 666609718516678668) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457321) (lf 8191246163922941165590) (lf 3457321) (lf 3457321))) (node (node (lf 7969822190145161576596) (lf 900803496411463704) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015844192414) (lf 918836583665713204) (lf 105015844192414) (lf 105015844192414)) (node (lf 65427854647335) (lf 6494001586253917896712) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391835) (lf 1044936279357980704) (lf 3391835) (lf 3391835))) (node (node (lf 2214830105) (lf 7822257242551085383708) (lf 2214830105) (lf 2214830105)) (node (lf 114912455614601) (lf 8412670160794827784246) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833839) (lf 828747003226963980) (lf 61030076833839) (lf 61030076833839)) (node (lf 112159246352395) (lf 7453376409769309945894) (lf 112159246352395) (lf 112159246352395)))))) (node (node (node (node (node (lf 155653) (lf 83571943833624) (lf 8560199068592405823526) (lf 155653)) (node (lf 270361) (lf 8633913981795782049820) (lf 270361) (lf 270361)) (node (lf 14027399305) (lf 1035927976699150390) (lf 14027399305) (lf 14027399305)) (node (lf 16040943823) (lf 6051252709085342334988) (lf 16040943823) (lf 16040943823))) (node (node (lf 253963) (lf 125351036878859) (lf 127557845893224) (lf 253963)) (node (lf 57727649128487) (lf 981884780365135912) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040845519) (lf 1026930674257133640) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 8191102047635353419796) (lf 3252619) (lf 3252619))) (node (node (lf 46732801122309) (lf 128650914381831) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 8043600165833586163756) (lf 3959857203) (lf 3959857203)) (node (lf 122060489179290) (lf 5460866824533992112136) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211569) (lf 972891878788300822) (lf 3211569) (lf 3211569))) (node (node (lf 50031738724379) (lf 8486421091800106762264) (lf 50031738724379) (lf 50031738724379)) (node (lf 2621472) (lf 1035930175722176564) (lf 2621472) (lf 2621472)) (node (lf 128108608643271) (lf 8191102041038283653128) (lf 128108608643271) (lf 128108608643271)) (node (lf 3318163) (lf 972886381901168672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106663500726406) (lf 1035913685262712860) (lf 891817191635730480) (lf 106663500726406)) (node (lf 12013838499) (lf 918820093944234012) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 7822338323837052616762) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857454665904) (lf 7453232280287582666764) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1695919) (lf 981886979388424203) (lf 8781650087062056714310) (lf 1695919)) (node (lf 15772016803) (lf 981894675969933352) (lf 15772016803) (lf 15772016803)) (node (lf 5704933443) (lf 8486484170782192386124) (lf 5704933443) (lf 5704933443)) (node (lf 3244301) (lf 8560181044298291658772) (lf 3244301) (lf 3244301))) (node (node (lf 47830836387863) (lf 819738698689347608) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 8043681230626878980140) (lf 1499191) (lf 1499191)) (node (lf 122610177917086) (lf 6124985639985762959368) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440955) (lf 7305649328194964455450) (lf 3440955) (lf 3440955))) (node (node (lf 981886983952629915) (lf 1053925883742339096) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14295834819) (lf 1053954470104891444) (lf 14295834819) (lf 14295834819)) (node (lf 9076870068535266394278) (lf 891817188951375880) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3228009) (lf 7305658340891777351716) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 119852807553035) (lf 122058542874718) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 8486529180390187106332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 1053944574500323386) (lf 44535388921869) (lf 44535388921869)) (node (lf 135255098540210) (lf 8191246158425383026700) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940557) (lf 112159246434380) (lf 14026940557) (lf 14026940557)) (node (lf 11068532859376786243596) (lf 116556286296104) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 186924762046484) (lf 981901275053113428) (lf 186924762046484) (lf 186924762046484)) (node (lf 3211543) (lf 7305631311597431685142) (lf 3211543) (lf 3211543))) (node (node (lf 819742003734659206) (lf 774702706844860440) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 8634031084182186917932) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007363) (lf 8191029983444245594120) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 8560181047596826542106) (lf 3342663) (lf 3342663))) (node (node (lf 720662262378037388) (lf 7822194192156302082076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56629748359235) (lf 119854821228596) (lf 56629748359235) (lf 56629748359235)) (node (lf 13282128667113555558440) (lf 999917873659625480) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539315) (lf 891817190830424100) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1155085) (lf 1035922479140667403) (lf 1071971072872398928) (lf 1155085)) (node (lf 88859811084653856798556166) (lf 94566053412904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 8633995070778330677320) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 8559964871516177481748) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 128649974693899) (lf 10134659219) (lf 10134659219)) (node (lf 1958063) (lf 819749693805723692) (lf 1958063) (lf 1958063)) (node (lf 119311240331416) (lf 128650914381910) (lf 119311240331416) (lf 119311240331416)) (node (lf 3490077) (lf 891813891356016662) (lf 3490077) (lf 3490077))) (node (node (lf 101715631349909) (lf 8633895965198249279512) (lf 101715631349909) (lf 101715631349909)) (node (lf 172627285393434) (lf 1053936878858616876) (lf 172627285393434) (lf 172627285393434)) (node (lf 15638241445) (lf 972865489569316872) (lf 15638241445) (lf 15638241445)) (node (lf 3375445) (lf 8560036935707285307424) (lf 3375445) (lf 3375445))) (node (node (lf 10671579287) (lf 85769960456220) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 8412616117599299239990) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 972858892767887372) (lf 16040943819) (lf 16040943819)) (node (lf 3506557) (lf 891813892429758502) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286731) (lf 83571944112152) (lf 8560226090190170095654) (lf 286731)) (node (lf 725166411895472272) (lf 900805693153017884) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 128107668971721) (lf 8486484158687564480566) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407411994831) (lf 7305631306099873546252) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647199) (lf 9060679732) (lf 972888583474593862) (lf 647199)) (node (lf 57727112224777) (lf 900822184887795752) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448841) (lf 954875276960628812) (lf 5436448841) (lf 5436448841)) (node (lf 3449251) (lf 7674638249566820237332) (lf 3449251) (lf 3449251))) (node (node (lf 86321931657363) (lf 702645108243398680) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959840787) (lf 7379535393577343860780) (lf 3959840787) (lf 3959840787)) (node (lf 6376087639) (lf 6124949611188743929864) (lf 6376087639) (lf 6376087639)) (node (lf 3375413) (lf 1044953870872936470) (lf 3375413) (lf 3375413))) (node (node (lf 87421711769747) (lf 8486457120597125791768) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 954873077803057204) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 7674638242969750470664) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 972888580924456992) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 85770967646236) (lf 972886382974910512) (lf 1409392645)) (node (lf 15235080355) (lf 8486457122796149047324) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 8486421110491804434490) (lf 129207314784459) (lf 129207314784459)) (node (lf 974931) (lf 7305703363693911605260) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 1053944574500093963) (lf 1044953874362597450) (lf 2214731789)) (node (lf 128654538801314) (lf 109959216431144) (lf 128654538801314) (lf 128654538801314)) (node (lf 5839151123) (lf 8634103159368411021388) (lf 5839151123) (lf 5839151123)) (node (lf 3162383) (lf 8560226080294565445652) (lf 3162383) (lf 3162383))) (node (node (lf 84023517438318590189256710) (lf 954846689523728408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 900814491527741484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520355377184) (lf 7453151213295266594824) (lf 193520355377184) (lf 193520355377184)) (node (lf 3350935) (lf 7305703371390492999706) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 837755296490520604) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674947) (lf 1026937269984591924) (lf 15369674947) (lf 15369674947)) (node (lf 9076870067985174806694) (lf 1044939576282251272) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441003) (lf 828759099465662500) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760533807327459983364) (lf 9060679720) (lf 936857586492899398) (lf 79791760533807327459983364)) (node (lf 15302172834) (lf 1035913684256079900) (lf 15302172834) (lf 15302172834)) (node (lf 1495239061920104460) (lf 8634058113476532584506) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 958517) (lf 8560199054298754662412) (lf 958517) (lf 958517))) (node (node (lf 11879587985) (lf 112159246712908) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 128649974693928) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761551708308) (lf 8634112170965712289876) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326231) (lf 8560009908611962896406) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768329) (lf 918817891967991832) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 1035922479141011500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 7453178234893030866952) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 855774099891585056) (lf 3490121) (lf 3490121))) (node (node (lf 87971467526284) (lf 8486276978811053899804) (lf 87971467526284) (lf 87971467526284)) (node (lf 98530627489893313900199942) (lf 1053968763756265524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 8781650052977196253192) (lf 15638257865) (lf 15638257865)) (node (lf 3424633) (lf 8560181053094384680996) (lf 3424633) (lf 3424633)))) (node (node (node (lf 81000834017446539126980612) (lf 109955995041799) (lf 1044957171689521246) (lf 81000834017446539126980612)) (node (lf 100617059360931) (lf 112155286732840) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989319) (lf 8634031099575349706824) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161204) (lf 828750302298767380) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403111059) (lf 1026940568519524363) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 954857684640104492) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 8634112174264247173210) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 999900282413105174) (lf 3309861) (lf 3309861))) (node (node (lf 119309428007061) (lf 837753099346460696) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819325083) (lf 954863182198259764) (lf 12819325083) (lf 12819325083)) (node (lf 61029942616135) (lf 6125057697579801018376) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 8560081971703559094304) (lf 3490133) (lf 3490133))) (node (node (lf 14966579351) (lf 819740899860201500) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874249) (lf 7822338321638029361206) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742797) (lf 828744804203675660) (lf 7315742797) (lf 7315742797)) (node (lf 3408255) (lf 999900283486847014) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548899) (lf 85765396856843) (lf 8560289140584953397286) (lf 548899)) (node (lf 88521290481808) (lf 8633977032190565351452) (lf 88521290481808) (lf 88521290481808)) (node (lf 8560262142083443769480) (lf 1026920778652483638) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927409) (lf 8560009903114404757516) (lf 16040927409) (lf 16040927409))) (node (node (lf 1302673) (lf 918834384642424843) (lf 972891882009526342) (lf 1302673)) (node (lf 10920940892388331913224) (lf 981886979388424232) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14027448521) (lf 8634031101774372962380) (lf 14027448521) (lf 14027448521)) (node (lf 3178761) (lf 118759605043220) (lf 3178761) (lf 3178761))) (node (node (lf 85772108734610) (lf 7526974227183351070744) (lf 85772108734610) (lf 85772108734610)) (node (lf 12550824099) (lf 8043618180232095678508) (lf 12550824099) (lf 12550824099)) (node (lf 778319) (lf 7453115184498247565320) (lf 778319) (lf 778319)) (node (lf 3506485) (lf 6051252716781923729434) (lf 3506485) (lf 3506485))) (node (node (lf 120407060603027) (lf 1026904284635775000) (lf 120407060603027) (lf 120407060603027)) (node (lf 1728707) (lf 1035937872303685684) (lf 1728707) (lf 1728707)) (node (lf 131407143526599) (lf 104465953783816) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 8560226086891635212320) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 3489988619) (lf 972891880533131312) (lf 73735)) (node (lf 24741763391523) (lf 1026906483659030556) (lf 24741763391523) (lf 24741763391523)) (node (lf 129207314768067) (lf 8043735281518988918842) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 891813890684928012) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 954873081225707592) (lf 8560289163674697580624) (lf 3288473609)) (node (lf 1417261) (lf 1026932871938015272) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1053954471044661324) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 8781695095570539806740) (lf 3293455) (lf 3293455))) (node (node (lf 87421443301523) (lf 1053925882802274328) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091735) (lf 8412634126500250615852) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913040483) (lf 8559955857719852957704) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 909828290133966874) (lf 3506497) (lf 3506497))) (node (node (lf 1279039888305635348) (lf 981870486713860124) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15369674957) (lf 119852807929908) (lf 15369674957) (lf 15369674957)) (node (lf 57731273498665) (lf 8560181037701221892104) (lf 57731273498665) (lf 57731273498665)) (node (lf 3285391) (lf 8560081973902582349860) (lf 3285391) (lf 3285391)))) (node (node (node (lf 83572548509830) (lf 837764092583575563) (lf 1071965575314260038) (lf 83572548509830)) (node (lf 30239321546787) (lf 837764092583575592) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082829) (lf 1026922977675739194) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 1044953870201847820) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1026937269984591883) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 1053962166686400552) (lf 7449485359) (lf 7449485359)) (node (lf 65426780905495) (lf 1035947767908483158) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244315) (lf 7305658333195195957270) (lf 3244315) (lf 3244315))) (node (node (lf 101715094462613) (lf 1026904284635496472) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 8486484153190006341676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 59930430971941) (lf 6051252706886319079432) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375437) (lf 8191093047033168429088) (lf 3375437) (lf 3375437))) (node (node (lf 6375612447) (lf 900805692213329948) (lf 6375612447) (lf 6375612447)) (node (lf 113812943986883) (lf 8043618185729653817398) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030211084363) (lf 6051198665889813790732) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539321) (lf 1044953871812460580) (lf 3539321) (lf 3539321)))) (node (node (node (lf 112711552868493) (lf 112155286732811) (lf 118760544911430) (lf 112711552868493)) (node (lf 1035923583015338118) (lf 125351036878888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 1035937872303800392) (lf 14027448519) (lf 14027448519)) (node (lf 210014640652382) (lf 8191075026037589147668) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14161240211) (lf 119854821228555) (lf 14161240211) (lf 14161240211)) (node (lf 3288702993) (lf 1035922479140732972) (lf 3288702993) (lf 3288702993)) (node (lf 1558295504352788506) (lf 1035953266674679908) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 7453376400973216923670) (lf 3309863) (lf 3309863))) (node (node (lf 119309428007049) (lf 8412616101106624823320) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911309471) (lf 1035927976698888244) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808365607) (lf 7674584199774221926408) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424599) (lf 936849888300892192) (lf 3424599) (lf 3424599))) (node (node (lf 2214846493) (lf 8633895967397272535068) (lf 2214846493) (lf 2214846493)) (node (lf 15638012103) (lf 8633995060882726027318) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 8559964867118130970636) (lf 7315497005) (lf 7315497005)) (node (lf 3539327) (lf 118760007843878) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597575) (lf 85770967367708) (lf 936849889374634032) (lf 1597575)) (node (lf 3422871587) (lf 8043699236229295472668) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 8412616119798322495546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908945) (lf 7674584201973245181964) (lf 1908945) (lf 1908945))) (node (node (lf 1433735) (lf 918836583665713163) (lf 999917877820375110) (lf 1433735)) (node (lf 12550774947) (lf 102262634922024) (lf 12550774947) (lf 12550774947)) (node (lf 941365585509941392) (lf 1035940071327055948) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293449) (lf 118760007696404) (lf 3293449) (lf 3293449))) (node (node (lf 116558702772373) (lf 8633778871607937433624) (lf 116558702772373) (lf 116558702772373)) (node (lf 1387172460461703204) (lf 837764096744439852) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610177917086) (lf 8559919828922833928200) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424567) (lf 7453205266386399789082) (lf 3424567) (lf 3424567))) (node (node (lf 120409073901723) (lf 8634058094784834912280) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 112155958018100) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 118759604944904) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424615) (lf 8781650066171335786528) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122439) (lf 112155286634507) (lf 108864403341382) (lf 1122439)) (node (lf 55528357437477) (lf 8412697168098940895260) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173263995074) (lf 954865383637680186) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2023603) (lf 1044936278015803404) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1035937874518523976) (lf 8781695136252470034526) (lf 5436219409)) (node (lf 59926403915789) (lf 116554004594728) (lf 59926403915789) (lf 59926403915789)) (node (lf 981901281160872082) (lf 1053958868151484500) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227925) (lf 7453178242589612261398) (lf 3227925) (lf 3227925))) (node (node (lf 6715326495144419672198) (lf 7527046284777389129752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 954857684774584364) (lf 135802102669463) (lf 135802102669463)) (node (lf 15772459235) (lf 828744803935240200) (lf 15772459235) (lf 15772459235)) (node (lf 3211591) (lf 999903581216423962) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 85769960357916) (lf 88521223397525) (lf 88521223397525)) (node (lf 125358554316994) (lf 8053768244) (lf 125358554316994) (lf 125358554316994)) (node (lf 66527500738633) (lf 8560199052099731406856) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 118759605174308) (lf 3359091) (lf 3359091)))) (node (node (node (lf 900803498022609030) (lf 954857684640038923) (lf 1044946176573243466) (lf 900803498022609030)) (node (lf 30239724199971) (lf 94563771711528) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 918844280918343752) (lf 1695823) (lf 1695823)) (node (lf 974903) (lf 828744804740546580) (lf 974903) (lf 974903))) (node (node (lf 5570207763) (lf 116557293224020) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 125352379449384) (lf 12819243183) (lf 12819243183)) (node (lf 119311307448473) (lf 1053967664244621398) (lf 119311307448473) (lf 119311307448473)) (node (lf 3375389) (lf 7305703369191469744150) (lf 3375389) (lf 3375389))) (node (node (lf 101715094462601) (lf 7379517368183718068248) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416630936) (lf 8634103141776224976940) (lf 12416630936) (lf 12416630936)) (node (lf 13134604257418382426148) (lf 855771899257683976) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178833) (lf 855775199403229216) (lf 3178833) (lf 3178833))) (node (node (lf 10805829787) (lf 981870486713958428) (lf 10805829787) (lf 10805829787)) (node (lf 8486430125394151096454) (lf 7527172402059630149686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630363545496281162) (lf 855765302456254476) (lf 1630363545496281162) (lf 1630363545496281162)) (node (lf 3391869) (lf 7674638259462424887334) (lf 3391869) (lf 3391869)))) (node (node (node (lf 112161729937549) (lf 119855827861556) (lf 118761216000080) (lf 112161729937549)) (node (lf 26940786663461) (lf 837769590141796392) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 8634058121173113978952) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 6494001592850987663380) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 125352379449355) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 7379517379178834346028) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 720652914045222924) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 8560181045397803286550) (lf 3391789) (lf 3391789))) (node (node (lf 7969822186296669536392) (lf 7822338305145354944536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015844126878) (lf 954865381221548084) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798918) (lf 828753600028393480) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 891817190561988640) (lf 3440987) (lf 3440987))) (node (node (lf 2214830105) (lf 837755298369716252) (lf 2214830105) (lf 2214830105)) (node (lf 128107668906183) (lf 8486457137089800208438) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927759) (lf 7305604284502109274124) (lf 7449927759) (lf 7449927759)) (node (lf 9060401163) (lf 7674737338654227218470) (lf 9060401163) (lf 9060401163)))))) (node (node (node (node (node (lf 286725) (lf 83566373568523) (lf 8781559997477323096102) (lf 286725)) (node (lf 270353) (lf 837755300651417628) (lf 270353) (lf 270353)) (node (lf 15638143177) (lf 1053942375477067830) (lf 15638143177) (lf 15638143177)) (node (lf 16040943791) (lf 6125039685380314759180) (lf 16040943791) (lf 16040943791))) (node (node (lf 385035) (lf 126452897726516) (lf 1044957172092174430) (lf 385035)) (node (lf 57727112241161) (lf 1026920777309929512) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297862) (lf 8634112164368642523208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3260675) (lf 8560036929110215540756) (lf 3260675) (lf 3260675))) (node (node (lf 83417800140907063963435012) (lf 128650914381835) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 8412535047308448284716) (lf 3959873587) (lf 3959873587)) (node (lf 120410617757850) (lf 5534653800828964536328) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244337) (lf 8191291199919214952470) (lf 3244337) (lf 3244337))) (node (node (lf 85231410240267290920763402) (lf 918817894920978456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 21475229728) (lf 1053944574500094004) (lf 21475229728) (lf 21475229728)) (node (lf 128108608643239) (lf 8560036922513145774088) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375457) (lf 8191246169420499304480) (lf 3375457) (lf 3375457)))) (node (node (node (lf 872488965) (lf 1035913683047514123) (lf 118760007925808) (lf 872488965)) (node (lf 15235063971) (lf 954848888681562140) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 918836584336949306) (lf 129206509478091) (lf 129206509478091)) (node (lf 974965) (lf 7674593209172499939340) (lf 974965) (lf 974965))) (node (node (lf 927837191354318982) (lf 1026922976333217803) (lf 8191291228506517274698) (lf 927837191354318982)) (node (lf 15772115119) (lf 1026930672914726952) (lf 15772115119) (lf 15772115119)) (node (lf 5704933395) (lf 8634058123372137234508) (lf 5704933395) (lf 5704933395)) (node (lf 3260685) (lf 7674755343157132083220) (lf 3260685) (lf 3260685))) (node (node (lf 47832447000599) (lf 837753097467265048) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 8412616112101741101100) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376005665) (lf 6493920521460625080328) (lf 6376005665) (lf 6376005665)) (node (lf 3473723) (lf 7453223280784909303834) (lf 3473723) (lf 3473723))) (node (node (lf 981886983818403986) (lf 774704900767809564) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15369576643) (lf 112158239719476) (lf 15369576643) (lf 15369576643)) (node (lf 8781695141208057757862) (lf 936853185225162760) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309929) (lf 7674593222366639472676) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40133852209157) (lf 125353386082344) (lf 127556101013608) (lf 40133852209157)) (node (lf 125905692565667) (lf 8634103132980131954716) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928551710733) (lf 102262635151418) (lf 59928551710733) (lf 59928551710733)) (node (lf 991349) (lf 8560181039900245147660) (lf 991349) (lf 991349))) (node (node (lf 10805715081) (lf 1026932871938015243) (lf 10805715081) (lf 10805715081)) (node (lf 11879686309) (lf 119852807929896) (lf 11879686309) (lf 11879686309)) (node (lf 14564368595) (lf 8486529211176512684116) (lf 14564368595) (lf 14564368595)) (node (lf 3227927) (lf 7674566193072293806102) (lf 3227927) (lf 3227927))) (node (node (lf 1253401) (lf 819738698689445912) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 954857687056285740) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504007331) (lf 8559964864919107715080) (lf 15504007331) (lf 15504007331)) (node (lf 3408201) (lf 999917874867585050) (lf 3408201) (lf 3408201))) (node (node (lf 87971467575444) (lf 774704903586414620) (lf 87971467575444) (lf 87971467575444)) (node (lf 47834058006599) (lf 1035953265466703924) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757367775272) (lf 1044953869933412360) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3252619) (lf 7674737337554715590692) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42334217805837) (lf 94566053412875) (lf 122060287705182) (lf 42334217805837)) (node (lf 88859811120682653817520134) (lf 100059182432296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 918844283200045128) (lf 5302214727) (lf 5302214727)) (node (lf 16577773750) (lf 828747003763834900) (lf 16577773750) (lf 16577773750))) (node (node (lf 10403094675) (lf 9060679766) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 837764092583641132) (lf 12819226791) (lf 12819226791)) (node (lf 14564262040) (lf 8486529214475047567450) (lf 14564262040) (lf 14564262040)) (node (lf 3522845) (lf 909828289865531414) (lf 3522845) (lf 3522845))) (node (node (lf 119307817394325) (lf 819738703118647320) (lf 119307817394325) (lf 119307817394325)) (node (lf 21072666650) (lf 837769590141796404) (lf 21072666650) (lf 21072666650)) (node (lf 127558718603428) (lf 8191075019440519381000) (lf 127558718603428) (lf 127558718603428)) (node (lf 3391829) (lf 828759099197227040) (lf 3391829) (lf 3391829))) (node (node (lf 12819095707) (lf 7379517370382741323804) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 8486403093894271664182) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772442827) (lf 8191020978444014092300) (lf 15772442827) (lf 15772442827)) (node (lf 3539325) (lf 909828290939273254) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 1035911484024225803) (lf 8781587019075087368230) (lf 548875)) (node (lf 725166411895472272) (lf 8043681221830785957916) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 119311039013001) (lf 981884782378696758) (lf 119311039013001) (lf 119311039013001)) (node (lf 1076488969238724782) (lf 7453205258689818394636) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647215) (lf 8053489675) (lf 8191264204709729747014) (lf 647215)) (node (lf 57727649128457) (lf 918836583665713192) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436416017) (lf 8043735291414593568844) (lf 5436416017) (lf 5436416017)) (node (lf 3514795) (lf 8560081965106489327636) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235091) (lf 6715317487938654404632) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550856883) (lf 7527109346167288709164) (lf 12550856883) (lf 12550856883)) (node (lf 778331) (lf 6493884492663606050824) (lf 778331) (lf 778331)) (node (lf 3391797) (lf 1071975468637208598) (lf 3391797) (lf 3391797))) (node (node (lf 102815008792731) (lf 8634031073187070640152) (lf 102815008792731) (lf 102815008792731)) (node (lf 5570650179) (lf 109956934729780) (lf 5570650179) (lf 5570650179)) (node (lf 135805324288199) (lf 972874285662470152) (lf 135805324288199) (lf 135805324288199)) (node (lf 3514795) (lf 8560199065293870940192) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 85769960259595) (lf 8191246178216592326704) (lf 2483134469)) (node (lf 1466531) (lf 8634031075386093895708) (lf 1466531) (lf 1466531)) (node (lf 120410416439491) (lf 8633995063081749282874) (lf 120410416439491) (lf 120410416439491)) (node (lf 974899) (lf 8191147079233580695564) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 102263642062906) (lf 8781695125257353756746) (lf 3288473613)) (node (lf 128655344124076) (lf 954875276826345512) (lf 128655344124076) (lf 128655344124076)) (node (lf 6107586627) (lf 1026932873280389196) (lf 6107586627) (lf 6107586627)) (node (lf 3211535) (lf 8781587009179482718228) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546404981246148614) (lf 83568655400984) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 7822338316140471222316) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520355377184) (lf 7674512142180183867400) (lf 193520355377184) (lf 193520355377184)) (node (lf 3375425) (lf 7453277323980437848090) (lf 3375425) (lf 3375425))) (node (node (lf 18143888236557) (lf 900805692213231644) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295867593) (lf 1035944469373550644) (lf 14295867593) (lf 14295867593)) (node (lf 1908841) (lf 7674737322161552801800) (lf 1908841) (lf 1908841)) (node (lf 3457387) (lf 7305703376888051138596) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605864921497911300) (lf 8053391371) (lf 118760544862278) (lf 79791760605864921497911300)) (node (lf 125355869642914) (lf 1053928082765594652) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495254455082893324) (lf 981886981401952314) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2023543) (lf 8191291194421656813580) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 112158239719435) (lf 14027071633) (lf 14027071633)) (node (lf 96768634421388) (lf 8053768232) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232641470487) (lf 1035944470581657684) (lf 52232641470487) (lf 52232641470487)) (node (lf 3490073) (lf 7674584207470803320854) (lf 3490073) (lf 3490073))) (node (node (lf 18143619751945) (lf 954846689523826712) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 1053936877918928940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 59930430972003) (lf 7674539163777948139528) (lf 59930430972003) (lf 59930430972003)) (node (lf 3162443) (lf 7305649331493499338784) (lf 3162443) (lf 3162443))) (node (node (lf 1302559) (lf 8633850931400998748188) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 126451891093556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 5534689831825006821388) (lf 15638241481) (lf 15638241481)) (node (lf 3449251) (lf 972891879727824932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 81000834017453136398098442) (lf 109960223064116) (lf 1071984267011932264) (lf 81000834017453136398098442)) (node (lf 127005875298467) (lf 116553870114856) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 954873080219074632) (lf 7449731143) (lf 7449731143)) (node (lf 206716307144808) (lf 7305631310497920057364) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12013723795) (lf 1035947767908483083) (lf 12013723795) (lf 12013723795)) (node (lf 3288719405) (lf 94563771777068) (lf 3288719405) (lf 3288719405)) (node (lf 1558297154224275530) (lf 1035947769116541018) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 1044936278686892054) (lf 3162407) (lf 3162407))) (node (node (lf 101715631349897) (lf 8412553050711841521688) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550824091) (lf 100061329932340) (lf 12550824091) (lf 12550824091)) (node (lf 61029942616103) (lf 6493992579054663139336) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 104465953980448) (lf 3539285) (lf 3539285))) (node (node (lf 14966841503) (lf 8043600157037493141532) (lf 14966841503) (lf 14966841503)) (node (lf 1477237857751474246) (lf 918834385313693750) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 7315742765) (lf 7305586270103599759372) (lf 7315742765) (lf 7315742765)) (node (lf 3441023) (lf 1044936279760633894) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755296490422283) (lf 8781650069469870669862) (lf 77978150488493595035746308)) (node (lf 88521156264080) (lf 900805695434719260) (lf 88521156264080) (lf 88521156264080)) (node (lf 1663051) (lf 1053942376416755766) (lf 1663051) (lf 1663051)) (node (lf 1958097) (lf 6125057699778824273932) (lf 1958097) (lf 1958097))) (node (node (lf 1433745) (lf 100061329932299) (lf 8191291226307494019142) (lf 1433745)) (node (lf 11745468579) (lf 1026922976333217832) (lf 11745468579) (lf 11745468579)) (node (lf 14027432137) (lf 954875279242330188) (lf 14027432137) (lf 14027432137)) (node (lf 3211529) (lf 999900282278887444) (lf 3211529) (lf 3211529))) (node (node (lf 954848893111279762) (lf 8043483061248158040088) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550824083) (lf 8412553061706957799468) (lf 12550824083) (lf 12550824083)) (node (lf 778271) (lf 7674476113383164837896) (lf 778271) (lf 778271)) (node (lf 3522869) (lf 828750302701420570) (lf 3522869) (lf 3522869))) (node (node (lf 120409073885339) (lf 1035911484024733720) (lf 120409073885339) (lf 120409073885339)) (node (lf 1859779) (lf 1053952271081603124) (lf 1859779) (lf 1859779)) (node (lf 131407143526567) (lf 891813890416492552) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 999917875270238240) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 102263641554984) (lf 8560226095687728234544) (lf 188423)) (node (lf 29140078338083) (lf 1035913683047989276) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982156300482) (lf 8412670162993851039802) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13651122103079349665842) (lf 936849886958714892) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5435957257) (lf 109960223178824) (lf 1044957173837004894) (lf 5435957257)) (node (lf 26941055082509) (lf 1035940071326973992) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 981901273039814740) (lf 14295916691) (lf 14295916691)) (node (lf 3326223) (lf 828747003898052630) (lf 3326223) (lf 3326223))) (node (node (lf 100615582834835) (lf 83570937102360) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505339063) (lf 8486421102795223040044) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181475939) (lf 8781316786604770230280) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 118759605092378) (lf 3522881) (lf 3522881))) (node (node (lf 1279039888305635340) (lf 1026906483658653724) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 116561924391106) (lf 125351037157428) (lf 116561924391106) (lf 116561924391106)) (node (lf 66527500755017) (lf 7674755336560062316552) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309935) (lf 104465954013220) (lf 3309935) (lf 3309935)))) (node (node (node (lf 900803498022609030) (lf 900814492534374444) (lf 936859785516154954) (lf 900803498022609030)) (node (lf 30239724216359) (lf 900814488306286632) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980237) (lf 8634112156672061128762) (lf 13758980237) (lf 13758980237)) (node (lf 8121147447) (lf 8560289126291302236172) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1035944469373550603) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 119854821228584) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672326) (lf 1053962166686400598) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277083) (lf 7674593214670058078230) (lf 3277083) (lf 3277083))) (node (node (lf 119307280507029) (lf 1035911484024455192) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416630936) (lf 8634058105779951190060) (lf 12416630936) (lf 12416630936)) (node (lf 13134604257418583777378) (lf 6125039683181291503624) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3391821) (lf 8560027928508030550048) (lf 3391821) (lf 3391821))) (node (node (lf 2080595991) (lf 918820090991247388) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 8412553067204515938358) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930565173323) (lf 6124985642184786214924) (lf 59930565173323) (lf 59930565173323)) (node (lf 3187075) (lf 8560289139485441769508) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112711552966797) (lf 116557292929076) (lf 999907981678854214) (lf 112711552966797)) (node (lf 1035927981061849222) (lf 126450682724392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966989007) (lf 1053952271081717832) (lf 14966989007) (lf 14966989007)) (node (lf 25636552814) (lf 8560009907512451268628) (lf 25636552814) (lf 25636552814))) (node (node (lf 7748434236364146507923) (lf 1035953267681312868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288670225) (lf 1053936877918650412) (lf 3288670225) (lf 3288670225)) (node (lf 12765570287405265141786) (lf 1053967665184194660) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326247) (lf 7674737329858134196246) (lf 3326247) (lf 3326247))) (node (node (lf 6789122479188201341064) (lf 8486403077401597247512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 860289795624386718) (lf 1053942375476805684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 56631493189671) (lf 972867688592605192) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490135) (lf 118759605141536) (lf 3490135) (lf 3490135))) (node (node (lf 2214846493) (lf 7379535384781250838556) (lf 2214846493) (lf 2214846493)) (node (lf 13490512009) (lf 918834387595395126) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 6051225687487578062860) (lf 1957999) (lf 1957999)) (node (lf 83571943604235) (lf 999903582021730342) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1335443) (lf 981870486713761803) (lf 118759605272624) (lf 1335443)) (node (lf 6644097059) (lf 8412634117704157593628) (lf 6644097059) (lf 6644097059)) (node (lf 99740291179273090748661770) (lf 8486403096093294919738) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908913) (lf 6494001588452941152268) (lf 1908913) (lf 1908913))) (node (node (lf 1695879) (lf 954865381221548043) (lf 1044953874094161990) (lf 1695879)) (node (lf 15772000419) (lf 918844280247222312) (lf 15772000419) (lf 15772000419)) (node (lf 1728595) (lf 1053954470104973388) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 7674737328758622568468) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 702645112806801432) (lf 1237015) (lf 1237015)) (node (lf 1387172460461703188) (lf 7527172396562072010796) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967062686) (lf 5534689829625983565832) (lf 14967062686) (lf 14967062686)) (node (lf 3522871) (lf 972865490777276442) (lf 3522871) (lf 3522871))) (node (node (lf 120409073868947) (lf 981868289704280088) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 981896874993221684) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 999900281473581064) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457383) (lf 8781695102167609573408) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 116557292929064) (lf 111063426596938) (lf 1237127)) (node (lf 55528894308389) (lf 8486484144393913319452) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173398212802) (lf 981886979388653626) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1859795) (lf 891817189219811340) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 1035937872303685643) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510409228) (lf 981901273039798312) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1744981) (lf 116556286312532) (lf 1744981) (lf 1744981)) (node (lf 3277077) (lf 972862191973908502) (lf 3277077) (lf 3277077))) (node (node (lf 711652314142883974) (lf 7822194189957278826520) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015642841255) (lf 8043735273822407524396) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789635) (lf 7305586267904576503816) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 7453376403172240179226) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 774704901304713244) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358554317000) (lf 1026940568519524404) (lf 125358554317000) (lf 125358554317000)) (node (lf 66527500738601) (lf 972891877848776712) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391859) (lf 999900283352629284) (lf 3391859) (lf 3391859)))) (node (node (node (lf 106507) (lf 981879282806915083) (lf 118761215950928) (lf 106507)) (node (lf 56628540137507) (lf 981879282806915112) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465227) (lf 8043699260418551283784) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 7305586274501646270484) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 119855827861590) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 1053968763756265512) (lf 16040468655) (lf 16040468655)) (node (lf 14564360392) (lf 125352379449430) (lf 14564360392) (lf 14564360392)) (node (lf 3391773) (lf 7674638250666331865110) (lf 3391773) (lf 3391773))) (node (node (lf 119307280507017) (lf 7527091320773662916632) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515672) (lf 1026915281094344748) (lf 1515672) (lf 1515672)) (node (lf 13134604257418583777316) (lf 7305631303900850290696) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3211601) (lf 7305658338692754096160) (lf 3211601) (lf 3211601))) (node (node (lf 10805829783) (lf 1026906483658752028) (lf 10805829783) (lf 10805829783)) (node (lf 1035937878814244998) (lf 7822320307239519846454) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1630362445917470794) (lf 7305577262904345001996) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3416479) (lf 972874287675736102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112161730035853) (lf 119852807651339) (lf 999913479236993104) (lf 112161730035853)) (node (lf 22542605918217) (lf 900819985864507432) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 981894677983346760) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 828753600833699860) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 1053968763756265483) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318457409680) (lf 7527091331768779194412) (lf 97318457409680) (lf 97318457409680)) (node (lf 120410684874907) (lf 936825696159399948) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 7674755344256643710998) (lf 3457325) (lf 3457325))) (node (node (lf 7969822190145161576584) (lf 918817892639277080) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015575691422) (lf 102260353220660) (lf 105015575691422) (lf 105015575691422)) (node (lf 108203214782563847118798886) (lf 7305658325498614562824) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473755) (lf 118760007794720) (lf 3473755) (lf 3473755))) (node (node (lf 2214830097) (lf 8043618171436002656284) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147913) (lf 8634031089679745056822) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 7453178237092054122508) (lf 7449927727) (lf 7449927727)) (node (lf 9060679691) (lf 972886382303821862) (lf 9060679691) (lf 9060679691)))))) (node (node (node (node (node (lf 548869) (lf 900803497418096664) (lf 972891879862042662) (lf 548869)) (node (lf 88521357631641) (lf 7527172387765978988572) (lf 88521357631641) (lf 88521357631641)) (node (lf 14564270217) (lf 100063611895862) (lf 14564270217) (lf 14564270217)) (node (lf 16040911055) (lf 6493974566855176880140) (lf 16040911055) (lf 16040911055))) (node (node (lf 385031) (lf 126450682724363) (lf 1071978769856446558) (lf 385031)) (node (lf 26940786647049) (lf 1035927976698888232) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 1035937873511891016) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 828759098391920660) (lf 3293443) (lf 3293443))) (node (node (lf 83418980732527781374738436) (lf 702645107438092312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 8633895976193365557292) (lf 3691405347) (lf 3691405347)) (node (lf 999919527894007962) (lf 5682227753418909384712) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309873) (lf 8560226081394077073430) (lf 3309873) (lf 3309873))) (node (node (lf 85232590831888008332066826) (lf 8043735262827291246616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 21475229728) (lf 102262634922036) (lf 21475229728) (lf 21475229728)) (node (lf 135805726957799) (lf 828759097586614280) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408225) (lf 8560181050895361425440) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409359877) (lf 1053928083772227612) (lf 1044939578966605872) (lf 1409359877)) (node (lf 1368227) (lf 8043735265026314502172) (lf 1368227) (lf 1368227)) (node (lf 120410282221763) (lf 8043699252721969889338) (lf 120410282221763) (lf 120410282221763)) (node (lf 958563) (lf 8560036924712169029644) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 1035930177937129530) (lf 8560226109981379395658) (lf 1187857)) (node (lf 15772115107) (lf 1035937872303685672) (lf 15772115107) (lf 15772115107)) (node (lf 6107619411) (lf 981896877006602316) (lf 6107619411) (lf 6107619411)) (node (lf 3293453) (lf 8560199058696801173524) (lf 3293453) (lf 3293453))) (node (node (lf 47832447049751) (lf 900803493189976088) (lf 47832447049751) (lf 47832447049751)) (node (lf 1396180759362289702) (lf 8486403088396713525292) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 23623090256) (lf 828743704423596040) (lf 23623090256) (lf 23623090256)) (node (lf 3506491) (lf 828753601236353050) (lf 3506491) (lf 3506491))) (node (node (lf 981886983952621714) (lf 85765396955164) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14295867587) (lf 116554004594740) (lf 14295867587) (lf 14295867587)) (node (lf 9076843046387410583718) (lf 118760007598088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359083) (lf 972868789983297572) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40134926082057) (lf 125351036780555) (lf 130854635896942) (lf 40134926082057)) (node (lf 11544076450) (lf 1026906485001322524) (lf 11544076450) (lf 11544076450)) (node (lf 59928820162573) (lf 8412697184591615311930) (lf 59928820162573) (lf 59928820162573)) (node (lf 958565) (lf 8781541968785162420236) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 1035940071326973963) (lf 11879456905) (lf 11879456905)) (node (lf 11879686285) (lf 125351037157416) (lf 11879686285) (lf 11879686285)) (node (lf 14295916693) (lf 8634103163766457532500) (lf 14295916693) (lf 14295916693)) (node (lf 3277079) (lf 972865490508840982) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 837753097467363352) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 981879282807259180) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772442819) (lf 5903651732698609958920) (lf 15772442819) (lf 15772442819)) (node (lf 3424585) (lf 6125057710773940551712) (lf 3424585) (lf 3424585))) (node (node (lf 87971467575436) (lf 8043555121041219354652) (lf 87971467575436) (lf 87971467575436)) (node (lf 56630151028807) (lf 1053967664244621364) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257893) (lf 1071975467697684488) (lf 15638257893) (lf 15638257893)) (node (lf 3375481) (lf 972886382169604132) (lf 3375481) (lf 3375481)))) (node (node (node (lf 80999653353768227677749252) (lf 100059182432267) (lf 127557845844072) (lf 80999653353768227677749252)) (node (lf 88859811120685952419553286) (lf 102258474123304) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 954873077937373256) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583272) (lf 7453178241490100633620) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013707411) (lf 8053768203) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 900814488306352172) (lf 16040452263) (lf 16040452263)) (node (lf 119311240331416) (lf 8634103167064992415834) (lf 119311240331416) (lf 119311240331416)) (node (lf 3178789) (lf 936849887629803542) (lf 3178789) (lf 3178789))) (node (node (lf 101715094446217) (lf 7527109335172172431384) (lf 101715094446217) (lf 101715094446217)) (node (lf 172627285393434) (lf 900819985864507444) (lf 172627285393434) (lf 172627285393434)) (node (lf 1892455) (lf 8560009900915381501960) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 7305703374689027883040) (lf 3424597) (lf 3424597))) (node (node (lf 14966579355) (lf 7527091322972686172188) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 8633977046484216512566) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139978) (lf 8559955859918876213260) (lf 130857656139978) (lf 130857656139978)) (node (lf 3359103) (lf 936849888703545382) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286739) (lf 83571944390680) (lf 999917875672891430) (lf 286739)) (node (lf 88521290514584) (lf 8412616103305648078876) (lf 88521290514584) (lf 88521290514584)) (node (lf 128107132035209) (lf 8486529194683838267446) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958121) (lf 7674566187574735667212) (lf 1958121) (lf 1958121))) (node (node (lf 81605370723245044590002182) (lf 837769590141796363) (lf 8560199086184591867974) (lf 81605370723245044590002182)) (node (lf 10920940892388331929636) (lf 954865381221548072) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12396576851988690042896) (lf 8412670172889455689804) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3547567) (lf 891813891221798932) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670547) (lf 6862891440528599253016) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 7822257251347178405932) (lf 12282388643) (lf 12282388643)) (node (lf 778327) (lf 828739306377019400) (lf 778327) (lf 778327)) (node (lf 3424565) (lf 8560289131788860375062) (lf 3424565) (lf 3424565))) (node (node (lf 120407194837147) (lf 954846691940007960) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630403) (lf 981894675969933364) (lf 1630403) (lf 1630403)) (node (lf 135805324288167) (lf 8191147077034557440008) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539297) (lf 972891879459389472) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483200005) (lf 94560953106443) (lf 8560181059691454447664) (lf 2483200005)) (node (lf 1859747) (lf 954848890963263516) (lf 1859747) (lf 1859747)) (node (lf 129206509461699) (lf 918836586618650682) (lf 129206509461699) (lf 129206509461699)) (node (lf 811091) (lf 8560081960708442816524) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 102262634921995) (lf 999917878491463760) (lf 5435957261)) (node (lf 128655344107682) (lf 112155958018088) (lf 128655344107682) (lf 128655344107682)) (node (lf 6107586579) (lf 8634112166567665778764) (lf 6107586579) (lf 6107586579)) (node (lf 3244303) (lf 999917874464931860) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279848181766) (lf 1026904284635398168) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 918828887755554860) (lf 101717107957911) (lf 101717107957911)) (node (lf 23622975520) (lf 972858892499451912) (lf 23622975520) (lf 23622975520)) (node (lf 3408193) (lf 104465953931290) (lf 3408193) (lf 3408193))) (node (node (lf 15944730714125) (lf 954848888546983964) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609417) (lf 1053958868151468084) (lf 15369609417) (lf 15369609417)) (node (lf 66527500755045) (lf 972886380290555912) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162479) (lf 7674638258362913259556) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79791760605869320014209030) (lf 94561490010123) (lf 999907981276201030) (lf 79791760605869320014209030)) (node (lf 15302230181) (lf 94561490010152) (lf 15302230181) (lf 15302230181)) (node (lf 1495254455284244492) (lf 8486529196882861523002) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 991351) (lf 8560226075896518934540) (lf 991351) (lf 991351))) (node (node (lf 14027202705) (lf 116557292945492) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 1026940568519524392) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 1053958869091172436) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162395) (lf 972867689532129302) (lf 3162395) (lf 3162395))) (node (node (lf 1261025489527685128) (lf 83568655499288) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076626847213796245654) (lf 94566053756972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 57731139264549) (lf 972862191034384392) (lf 57731139264549) (lf 57731139264549)) (node (lf 3195211) (lf 7674584212968361459744) (lf 3195211) (lf 3195211))) (node (node (lf 2214846491) (lf 774704905868115996) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 128650914381876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108541542600) (lf 5682263784414951669772) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473785) (lf 8560226089090658467876) (lf 3473785) (lf 3473785)))) (node (node (node (lf 95118293082253) (lf 109955995041803) (lf 909835989131280454) (lf 95118293082253)) (node (lf 127005875364007) (lf 5771788328) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449862223) (lf 981894675970048072) (lf 7449862223) (lf 7449862223)) (node (lf 958573) (lf 7674566191972782178324) (lf 958573) (lf 958573))) (node (node (lf 14161207443) (lf 1053962166686400523) (lf 14161207443) (lf 14161207443)) (node (lf 3288719401) (lf 981879282806980652) (lf 3288719401) (lf 3288719401)) (node (lf 1558297154224275482) (lf 1053962167626055770) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 118760007712790) (lf 3227943) (lf 3227943))) (node (node (lf 119307817394313) (lf 837753101628162072) (lf 119307817394313) (lf 119307817394313)) (node (lf 104466155454618) (lf 981884780365135924) (lf 104466155454618) (lf 104466155454618)) (node (lf 57731273252903) (lf 828752500516749320) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 891813892027105312) (lf 3359063) (lf 3359063))) (node (node (lf 8191210140627843104918) (lf 8412535038512355262492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027399367) (lf 8412634131997808754742) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 7674521151578461880332) (lf 7315693645) (lf 7315693645)) (node (lf 3473791) (lf 1071957877524906022) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 900805696441352220) (lf 104465954111536) (lf 1204359)) (node (lf 1335331) (lf 7822338307344378200092) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 900822185827434554) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958065) (lf 6493992581253686394892) (lf 1958065) (lf 1958065))) (node (node (lf 1695889) (lf 900822189115768890) (lf 8560226107782356140102) (lf 1695889)) (node (lf 12550791341) (lf 1035930175722176552) (lf 12550791341) (lf 12550791341)) (node (lf 14027432081) (lf 981896874993303628) (lf 14027432081) (lf 14027432081)) (node (lf 3227913) (lf 1044936278552674324) (lf 3227913) (lf 3227913))) (node (node (lf 116558434312338) (lf 8412417942723020161048) (lf 116558434312338) (lf 116558434312338)) (node (lf 837769598262853778) (lf 8486340038001930223660) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6376087639) (lf 972854494452875272) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 855771900465643546) (lf 3359031) (lf 3359031))) (node (node (lf 102815008776339) (lf 83570937479192) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 109959216431156) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 909828288926007304) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 1044953871544025120) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 102258474024971) (lf 999917876343980080) (lf 319495)) (node (lf 29140078370853) (lf 1053928081825906716) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576194228418) (lf 8486457139288823463994) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2023651) (lf 118759604977676) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 981894678989979720) (lf 1071978771601277022) (lf 3288604689)) (node (lf 59926672416805) (lf 1053954470104891432) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569923) (lf 1026937269984608340) (lf 14698569923) (lf 14698569923)) (node (lf 3178773) (lf 855768601662275606) (lf 3178773) (lf 3178773))) (node (node (lf 100615985504407) (lf 774702702281457688) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 8633995055385167888428) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181492323) (lf 5903633718300100444168) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 999900282681540634) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 1035913683047612444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125358017413314) (lf 126450683002932) (lf 125358017413314) (lf 125358017413314)) (node (lf 66527500754985) (lf 972888579313844232) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342703) (lf 891813892295540772) (lf 3342703) (lf 3342703)))) (node (node (node (lf 109960827576454) (lf 918828891043889196) (lf 118760813297738) (lf 109960827576454)) (node (lf 56628003282983) (lf 918828887084204072) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027432077) (lf 1035930176930496570) (lf 14027432077) (lf 14027432077)) (node (lf 974951) (lf 8781695091172493295628) (lf 974951) (lf 974951))) (node (node (lf 1812111379) (lf 1053958870097805396) (lf 1812111379) (lf 1812111379)) (node (lf 1450159) (lf 1035953265466703912) (lf 1450159) (lf 1450159)) (node (lf 12618104422856248672278) (lf 119854821228630) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293467) (lf 972868789043773462) (lf 3293467) (lf 3293467))) (node (node (lf 101715631349911) (lf 1053925882802372632) (lf 101715631349911) (lf 101715631349911)) (node (lf 1515702) (lf 981879284820557868) (lf 1515702) (lf 1515702)) (node (lf 107598678076773038304280612) (lf 6493974564656153624584) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457357) (lf 6494001599448057430048) (lf 3457357) (lf 3457357))) (node (node (lf 6375596059) (lf 954848888547082268) (lf 6375596059) (lf 6375596059)) (node (lf 127007486189767) (lf 8486340043499488362550) (lf 127007486189767) (lf 127007486189767)) (node (lf 13355938164705535475786) (lf 6493920523659648335884) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3219847) (lf 828759099599880230) (lf 3219847) (lf 3219847)))) (node (node (node (lf 94568470151309) (lf 116553870114827) (lf 1044943977952641094) (lf 94568470151309)) (node (lf 1035927981531652230) (lf 128649974415400) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730831) (lf 109959216545864) (lf 16040730831) (lf 16040730831)) (node (lf 25636552798) (lf 828752501322055700) (lf 25636552798) (lf 25636552798))) (node (node (lf 1220629) (lf 1035953265466703883) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 94566053478444) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245066955) (lf 1053968764695822438) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375401) (lf 972886381230080022) (lf 3375401) (lf 3375401))) (node (node (lf 7969714099905612644488) (lf 8633977029991542095896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015844192430) (lf 100063611633716) (lf 105015844192430) (lf 105015844192430)) (node (lf 61029808136231) (lf 8560027915313891016712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 999900283084193824) (lf 3359067) (lf 3359067))) (node (node (lf 270367) (lf 7527109337371195686940) (lf 270367) (lf 270367)) (node (lf 119311039013063) (lf 954863182332723254) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449960551) (lf 6125012663782550487052) (lf 7449960551) (lf 7449960551)) (node (lf 9060024331) (lf 1044939578295517222) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 1597587) (lf 1026906486007955484) (lf 999900284157935664) (lf 1597587)) (node (lf 11208532131) (lf 8486421093999130017820) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 8633977048683239768122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638077617) (lf 828753600296828940) (lf 15638077617) (lf 15638077617))) (node (node (lf 1433759) (lf 102263641784378) (lf 1071975471858434118) (lf 1433759)) (node (lf 15772115117) (lf 954873077803057192) (lf 15772115117) (lf 15772115117)) (node (lf 5839167571) (lf 112158239801420) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 972886381095862292) (lf 3178765) (lf 3178765))) (node (node (lf 30238247673875) (lf 774702701744554008) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363716796102272647188) (lf 7822320301741961707564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610177917086) (lf 5682263782215928414216) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359035) (lf 8191075029336124031002) (lf 3359035) (lf 3359035))) (node (node (lf 837756402579759250) (lf 8634103130781108699160) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15235375299) (lf 1026932871938015284) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 1044936277747367944) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178857) (lf 6494001601647080685604) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1368199) (lf 116553870016523) (lf 114361961480272) (lf 1368199)) (node (lf 55528894341157) (lf 8634058096983858167836) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 1026922976333447226) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 7453376395475658784780) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1053952273028038728) (lf 10805715085) (lf 10805715085)) (node (lf 1351139265060642852) (lf 1035944469373550632) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 186924762046546) (lf 8412697198885266473044) (lf 186924762046546) (lf 186924762046546)) (node (lf 3293461) (lf 828750302432985110) (lf 3293461) (lf 3293461))) (node (node (lf 819738705199775878) (lf 8043555118842196099096) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841239) (lf 8412670155297269645356) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789603) (lf 7674521149379438624776) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 7674737332057157451802) (lf 3260743) (lf 3260743))) (node (node (lf 86322065875085) (lf 6715389547731715719196) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1035947767908483124) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 8191291192222633558024) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424627) (lf 1044936279626416164) (lf 3424627) (lf 3424627)))) (node (node (node (lf 221195) (lf 1026915282100977708) (lf 999913478834339920) (lf 221195)) (node (lf 56628540203047) (lf 1035922479140667432) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 8412634141893413404744) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 7674521155976508391444) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422740499) (lf 126450683002891) (lf 3422740499) (lf 3422740499)) (node (lf 1433767) (lf 126451891093544) (lf 1433767) (lf 1433767)) (node (lf 119311240331416) (lf 1053968763756265558) (lf 119311240331416) (lf 119311240331416)) (node (lf 3440925) (lf 972874286601994262) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007063) (lf 819738700836945944) (lf 119309428007063) (lf 119309428007063)) (node (lf 1531963) (lf 8634112148975479734316) (lf 1531963) (lf 1531963)) (node (lf 15638241507) (lf 7453205256490795139080) (lf 15638241507) (lf 15638241507)) (node (lf 3244369) (lf 7674593220167616217120) (lf 3244369) (lf 3244369))) (node (node (lf 12819112095) (lf 1035913683047710748) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177416278150) (lf 900819986804178998) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1630363545429098570) (lf 7453151215494289850380) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441021) (lf 8560081975002093977638) (lf 3441021) (lf 3441021)))) (node (node (node (lf 253969) (lf 125351036878855) (lf 1044949475510779984) (lf 253969)) (node (lf 57727112241189) (lf 918834384642424872) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972615) (lf 8486529204579442917448) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 7305658332095684329492) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 126452897874022) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 7822239236948668891180) (lf 1466419) (lf 1466419)) (node (lf 122060489244874) (lf 936830094205911060) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522861) (lf 972888580253368342) (lf 3522861) (lf 3522861))) (node (node (lf 7969822190145161560200) (lf 8043699234030272217112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 860289795624386718) (lf 981886979388424244) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214755541699262988326) (lf 7674593206973476683784) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490139) (lf 1044939577892864032) (lf 3490139) (lf 3490139))) (node (node (lf 2214830097) (lf 8412553052910864777244) (lf 2214830097) (lf 2214830097)) (node (lf 14564335817) (lf 954863184614424630) (lf 14564335817) (lf 14564335817)) (node (lf 13503516619794991923246) (lf 972862191302819852) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 702645113813434392) (lf 8191246172719034187814) (lf 702645113813434392) (lf 702645113813434392)))))))
set_option maxRecDepth 524288 in
private def p41492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c09552358b8e092a919c6970ebd48c614683e90d0700cc341522f8d56023a8d5d1ab04c51ef63ee87bd0c691a9e35386f2a45b00cc13e8029009148ae34b8704a3b3115c24d51b5829602c414082d10d9300cc36487830de60984007800523691b26019869b0d924762376c6ed04cd48a636286d2a373005404791b90cfd04fe01e813e8e871cac3a146898d12023a913c2c9244b088412346ad8d5a023a911d20b070d488606082fca387087c8e1521f82c60d7290ec0330152019c025921b8d2e1a8a90cc4a70a1613ba8cfc03f233d485e16d837a851f480c14786f90f9d480e3229202a42b0bc41c352138fd61c863ee8720a4231d8439586a887b30104239838f07b11a9e3c186a6a41f030416582fca41b03041658076a4171f2c3984957931a255c5d780fd13c126364c680fb01fe28b24c6c98d0202246a343c7830d0d19a633492098ce21f243ee87da8df31ee437c4053812602640295207807a038c09f468d8d1a1daa8cfc2d9233d48168a08528a407193c33452018fd61de63ee8778a3ff17d42d151778caa19a4193828307011c7e8bb871e8f971f343e546b38d66023a8fec7750f1a1fc23b2c7dd0ec947ee3258303063947e61c0917fa2fe1c7a8fbc6590a1e19da8fac30306350dfe0f2837ea3e70c141b151cb817e472a3f3c7e90fce463a8f8c477014947be241851ea3db02f403b51e98c960c0c8f446f1806e1ac4378808f0bf609a2377c7c50ddd1a5e3e28696a3c700dc14091e2a3d700d404791d5026147a618d822b06c5479e3f4871ea3cb033410947038c960c6c8c686688d431a8438182f6a3c7009c02451e18fae1a828d2d1a505ed43be31a867121de1eea8e9c6910ced473e3228691231d1bb68e986ee8d131aac3ea869e8cfb1bb4379867d0d121a4c3a091ce8e7b1abc0474683811e1aac357867d0d061a4c39e91cfa39e01328efc7c50e79477637987830e81476e1c584d107a14766024800302511c0e3eb8702a3af11c405251d1a3a2023a362c7c50d89475636291d38f8a1aba8e8c6b1224e04a2383c6890e0d473e00383cca39b17dc57951cb838201da360c7d50d8147260a28052a38f00d401480b10296471602491a3811e468c34951c385ca00fc19882708dab1ecc36a51b1a3621bb28e0c1d5025146fe3ea86eca37b00ec02946d18fae1b428ddc22105611ce63ea8738a3731f5c35651b781260bf2363c6c70f661bc28dac129009246ce36091b18faa1a4a35cc7d70d7146be34486f2a35b1fac3d4c7dd0f5146ae379808f0d121aca8d4c2e10559469e07581a6a34b023c38091a38faa1aaa8d0c03f05ca467e10f827080b300ec02c519d8c9e19d48cdd0d70ccd4666020838f07b9465e0108246a2cb195c3ecc6750d231f9c34883798fb219c21bbc379013e0dda38ec0a106f51a3e347871c8457459438f4229845208ac321468d8d1a1f428cac1fb0a51464e32885b50ccd46460c181b2a31f193c33b5155a2aa1c7a8c6c7c90e1b1f74386468b8f961a2c3988380a3170bac1c0475b8cfa1d6c2475189819a08428c3c65d079213528c2c1ed06f6460e0518520a2df19c4295916f0fb546063c5868d0e660e0a8bfc6910e5945f632d8676a2f71cb48bcc203070545de348872d070545d639687178fd21c5a8b9c52722e31d948b7c7dd0f0d45b61008382a2d708248b4c11103891c3e38783830d161cc28b3c7e722cb1fa43855163863a4476338911d0e1d19ae322866aa13f0f2484f5161824a0ca28afc259064d1efe3df8634a2bb1b7c3b3c7cd0ecd1b3634686cca2b71dfc3c68726a2b31d8c3bbc7e90eed455e3bb91558fd21f1a8a9c0cb05f94546345871b06511dbe3f4876ea29f0dbc18982aaa29b1b7c8a5c7cd0e1d452617082a8a28f0b7c15551458cce450e29391418f961f343c4513f8cb60c9a89ec649093e12fa89dc01f076944e61b78221226f0b8415551358076031c02944118076104402c5101872e4402899c479072e10f2898cdbd07ca36ba897c2f70dda1f54380512d8126025c28d512b80820f6202ac03b018a058402a51298e7e449e3d986c6a24b160c2c68642a247027401151218c8e157488fc6710f2644763e687de844b088c1128642a237010423c83d8a23311ec21e51178906029288ac0e90975444e0f0851aa223007c08c510f818a00ec0b68052a21b031401d816f080e0152885c16509cd085604880990421083e10a8093041d442601d840f00ad441e04f8210a20b00ec0638056a20700ec2048056a20311e421a420b83c2082a87dc39121f51476239804107de0e3c1ed45198a3a028428c50ff807603242018056a1fb00ec064840300a943ee22890f988e210d287bc67107021f6c3ee872ea1eb105c2f590f389da43c6338877721df1fa43ec50ed85c60ab2875c227055143a632286690aae439e3e487918fba1e42872c2bf21c719c437e87b90fc14386320863903c607941a650df882e13ca86ec59d2189436e322864f0b4e16ac2d685f50cd2436633a90d78f8e43563f487e6a1a71914329866aa1a303cc0d050cf8c7a18e42d385a105ce09c2336c6450b8219b2866c6450caa19aa865c4b3096a008a864c6450cd618b418d50c7860a0d82843d08720ea15dc7fa50c5844e0b7c13c50c38a16430625384eca17f122c85e46678c8a199a85ec3c907d9) (ReplayFast.packedGroup 6 0x4c863e4866aa63f14fc29e8022a63b121c293531b896213fa98cc63909fd490e17c9242a62f482c1c153158222132a989c101036d4c463d687c2a61f05ac0e2530d86f24c2e18191e706cd4c261818366a60f0884155530580c24bca981c7cb0f554c06904866aa5ff4bd436f52fd80be01740dac20103694bee90c92f9a5ea1dea97bc3670e464bd63e5866aa5e714d42ee52f1894213ca1bfc2e106d60dfa977c0370e82477c8d792ed8e7a002c13152eb80c211a43c652e9817e029279dc38f07e244aa778cf3b03aa3bc279dceb703b23cea778c1d71de14b9e14692e587160fa4971c3cd0eb60132970c1e1019a1eca96fc03509a21f5c8948130a5bb00ac01a80ab25b21f3496dc6c10d3d4b660d88066a5af15042f352d58eb6012a868c1e301d6067a27cc4f921a14b4e2b585fea5a30b6c17e5103818e440a967c643044a008c29e824ca59b067c0d180f309fd1a1e3438262a59707041075269881a016a852c54924d14236274851aa11311d429045938b26118423590888b27429422f908c8737164c2cc864287330e6c1cc8642a36346c413152c98c3e392a963d23707694b16110824aa5871bbc13052c1843248b48d88260a57f0fcc1ed52bd807a07a405252bba43601a292dc03d24b54ae621f8068a56f028c24d52b585b607b4928511783da445a959c60301494ac60718142a55f48dc1dc52ad868e0cfc321511785d2445a955c6bb0d454aa635c8106a54f0e3c23f912aa54b0c0c1b052a38ac2190a950c40700b14a7e1918374a53b38fc2b78e4aa53711cc895529986364a5e386872f07014a56239849aa5270e3c895529186460d5a947c38f07694a3601083b6a5171e3435a86930e860134944c007079544be8978262a50f134409846358e5218d2942c12b2452061a941c38f07c14a0600c8246a4ff0acc03d527d89020f7a93dc481014949e6174837aa4ef0e3c1f983b8a4eb447c2ad52738ac60ee2938c7750f7549be0f48140a4c31b048e052418186115c03d523f8ce248ee39a8382a46f0e541c98642a46301248d991c0a45f118c247521d85d20df28eec0c502c246f28edc7df0f16149a8e3c0cd093546d63ac87dea357038c09e46a18d42019a3f4c14b23810d461f184e486930d2431d83508fcb47741e6468980ba1a223f1c03723551bb601b86ec8de30b5437847e180c248c23eec2d1247519f601c867c8fb707448e347d788ce476a3eac05d24391f360e892608d6300ec35847c583a248da3dfc1d123691ee622f923e8f6f0174920404d80660132024c0330091012e019804a809f00cc02745598c8e15622adc6470ab5061602f818484c300dc130406b80ba01aa0c3c05f030d062602f8188879b00e41e6406780ba019a20ec06108390f2e01c83ca87a300e41e843cf80720f3a132c03704c909a601b826884c700dc1314267806e099a098c035026104ae01a812a825b00d4096412f806a04ba094c0350251106e030841a80d30174034406d80ba01b218fc64b063d0c76325831c8643192c19044c38c92130a260c64909810c6e325831a883f018420f44bf8c9212fa2aec6470ab9155632385548aaf191c2ab47b58f9a1efa3cdc7cd0f351dce3e687728e8f1f343a3471b8f9a1c6a3c9c7cd0f251ebe3ee87da8eab1f743aa46fb8fba1bea36ec7dd0db91a063e286808f471f143d146bb8f8a1aea3c6c7d5245d19ee3ea867a8e9b1f543d747378faa1d3239ac7370e691ca639b87288e2b1cdc38a46ff8e6e1bfa372c7370dc91e2e3c6878a8eff1e343bf47758f1a1dd23b5c78d0ed51d663c687588e971e343a546e38f1a1b8a3d6c7b90f591e763dc879c8eaf1ee43ab47498f721d223cac7b90f291a163f486848f4f1fa43d347998fd21e62395c72b0f6d1d8639587608f071e0c3da47a58f061e92375c7830dd519fe3eb867e8dd31f5c37446718fca19c23efc7e30ce11f6e3ed86708f871f8433847c18fbe19c231ac7c30c691eee3e086348d0b1eec31a40158d0a0052340c681002919fe33f80148cf719ec00a51c181ba00d48e0526b839e49aa903c0bd237947d632591f4a1bb00fc86e4271807e09c213cc03f04f109d601f827484e700fc1394277807e09da1edc04107b504ee01e813a828700f40a1405b8076016a09ec03d02790f7602083dc87bf01041ef511b872e446a884c0c92211431601f90c482a7054c903526d8566091a935c05f01ae06ac0c252698a8e008a933c7110dfb1ee437e51e38166478a932c1dd028300f40a051c9817a00ec8e443e180820f82931c1e10a411d462878b468de71cac3a846cf8faa1b3a016c05d015a0ad401680668d0f005434386f2a4c303540a38128a4bf079c928525d81ca008a92dc1dd0149496610f824aa4af04d407a525585c6183202bc03b00ad1ac62e58056811f1ac40475253894e43d2928c0cf0f6711d405246898d1201aa35ec7b30d79493e15982f68eb71ce434946ab811e1d6c355524da26616aa925c50f19a91bb6376808ea493033c923474f8fae1d3a923c2d701494916019808f0d561f54349804d000a46aa921c2fb0149475604791d502554906012806aa46302cc2329230a47b1174019838b247948fe019923d87ce0f3291dc0b308d615bc91846af8d5e023a91cc49701491abe357869700991ad635a808e89bf132426f52378066)) (q (ReplayFast.packedGroup 6 0xec6e1547da8f651f4693803d007651fe0a38d3aa8fb00f4a3d803b1ab151eea3d814b029a396aa3dce6b02923afa363c2690d8e04c2a3cc017022d51de04c8091042542ee01e803b1a8635940a38d30a02b00ec6d45013a176404c7ff856b202942ee85d90a10ada428a85dc56f0aee42eaa3ad17d28e70e04a38c7350fe5364613d8d909cbb06540e24e59808200fc01e814b029a396472e856f1cc551be1018806a8db052c0a68e5ea8d7010401f83e9050a3feaa34cd550506355aa33c285051a3d5aa32c2c505f9518e7468d25050a39eaa30d3d523f5517e01f803b28be51847d282851ae5518601f803b04fe0a2c6bf545f807e00ec6e0900b04fa3f3aa2ec03f007635ec7eb82871f41516e140827d1f55516601e803b1dce36640a58f72a8af010401f94558a72169aa29c041007636541409018a8a30064125544f8cba49c48c3544d8ede1e12a25c6990e7e0f9c1e58007009551262f185e50b41511e16892eea88b0b443f1467d8cfa098aa21d17507055106158943f861a0dbaa1ec1e302ba04f2a1dc21928730b541315437817a016aa1ac48107b550ce7b582811ec550c6050809702b2084aa17c60b0a821682a16c097012a1832a15c45528530e4421a542781960842a12c2d3015a1cf2a11c22904e106262758188a84300d40ec86b2a83f02fc0de8076a83b0e7c321415182a204f2a0dc3b707761324209528583aa03740d581472509506605e8056a7bf4f7c2ff54178406505698b92028bc311f42f0839f086d504e20a8502a8231f0c3d685d6a81f1eb43be4989a81e262448b80ff1451262607d81011311503e4a989dd01fa2eaaa06d40d108a08dc440540d847e08ec418540b8f921e442aa54098ca2199a224c5f3089150162f79404a80f14d42aa53d98c5618b49ec54058b761552a01c1df26e150062f98065089f1f0c3ab844ea7ff109422c53fd8a1a13b29fdc3a500454fe62f8823b05e20b0a88ec64b22394fde12c8feca7eb1f048a5831aa36346c402653f38c8a4c029f8d3750a511eee3dd876b097d4fbe2fa86749ccb39ac73281ad1bb14fb63e4870d23f54fae18e93e98e2a1f4c33553e78f2a1c429f2c30101f60c729f1c30106394f8607b81c8a7bf1e0c359511da23a47d29eec41709d9458625084c08cc319848b053db882e17729ecc4c127af0c749eac7150ed94f4e25885048b03160432147258f5a1c929e8c7c30f2a15529e7c7ad0bb14b9623292e4a6234c442ec53cd8942143487a43298caa0ca28a8d1510fd94ef638a93bc86530ca49e5c66b27931a3c3e953c78606458a9e2c50d09dd4f0e012804b24361eda9e0c7b50fd94efe45484bea77b1f4c3334e11835e38429ddc2df2773089c13953b7a36604a29dac2d927510aee325870d0f5e0aec19051658bda17dc8b253b38bda0de48f38360a76308b41178642a75f430c28593ad8ef24eae3c38528a753087c13953a7806e086433d52bf871e4afa9d2c469071615dc1e853a38aee0f3a9d0c0dd23a94e7e03084670f194e761468feca73702b405b8d08a7330304163807aa72f07941b5819ea72b195c33a539381964e460ef80a4a71f032c9c6c1e101494e2e16b82c5271308841545387818a46f2864c3830e5e1cc438687cb219144862d89120a70b1f9c3e350b98b6a42e4808857721394e0e8738666a70314d42ad537fa412433296ad2d507954df690084eea6f7033405f8de0a6f300942218068830b075406e8184a46748cc2475377a436019a9bac78b0fbd4ae605480252312126c0d492b8a6e702d422e91d4a6e30b84052536f81aa03746e7536d8cfe1a528eac03523a948a60ea8185245204aa9b5c54326d3198c321536788da15ac1e6536583c603ac0a1530588f24c129b1c36b22914d86060807aa6bf452c398535d80ea072a9adc5330aad4d6624f84c0a6a7127c9a953578a524d563c587f0a6a747dc26087670fd94d46072819e92030b841be41b7836e2402982c39707b51d4e3a9844c91ef1154476c3910769231e1808715063522a63b587de90c7143429448258962132a0dbc1b70f924c92225c5e9260906de47e844b11ee17c443185ef118e1de40db935111da1c8436e805f25fa20949a588a8a6a3017c030933091fb19143d748d58eca1e442aa862f097d13d628b84f491530d94454444b80c24c943e4877900be06dc3aa935111aa4bc447687c721aa1ea43b287210dba12fc24e862f0c66112c463888711fa17742f6836710c622a49a592fd10494d2e03a88bd832a0722443c64f0a7610ac27f934b0bcd112e99287c90eaa4d4446a8765097e18cc386806100ba112c226848b0bd622f42e688fd0a761594118831b110d4d46030805d07620ecc45e88c7269f122c22545db86f21e9c2ed534d8a1e14a29a5c5f50a1219ca9a4c30106514d1e3e187ad0bb94d161c983b4a68706549a0c42b0a094cfe284918ea67b1c8c8a591faa6774cbc26053398a76179a99bc42b09fd4cd637187de8ea71e9c3a953338f0e149a993c1950a01237e8a0866a836f4c9c0db480d8a7e008a0dbc8df11aa193c33587c90fa21b743c58529036e20940888203101906de07b805f00ba06da998c50d09e1237e07b93310982127c46f53318c9e4cbe3b5932d8fa219aa995c4a10ef64ca63b384c0a64f143c46f53258c9e19aa991c2e106f5) (q (ReplayFast.packedGroup 6 0x1bbc131544584f65112a2ec195287d4fa69f491faa8a31324a3c502d899240b2a06c4c902d6045a816c16b28f13e467c883e71f093d062908dc29d13026404894b29cdf1f2438693e29b23010401f8ffc9a63424c1f5909c91eb1f243b284c2843b087410d868489bf00ec26f88f5290a34c26c2c73f23be449c39e800902551d2e2b7874b11fd23d647a835d11ea137c01d816b290a370a47ac3e30076137c7988d9a8fef14e42b2474b8b6a16ec47a45a99b2236122bcc03f007a00ec6bd8d3b1b42361c10c81d108da15dc13d80b70fee51122bac74b0fa1047e100882a81bf0b4401886ad0d66511433f91af0af215d406f80e104c21a1408f87c70cce203a26fc5a91cde0f8ca5684de9cdf39bc2d68489205a3a2274cc03d1e06026404881450296084c7c74e899cde122401f80191d12158c1254e8990963a2413e8287200e187c7ee4e899f4e3f34140861f1f6139be2d484df09120f8c04c8091008239bc7448e99295a52cc7c14e9987c652b405883e3013a0244020803f007a3bdc7fe909302960a1424d843f08ae390401280490d2a478403487b70352005c08c82b3008200641d9824d281a3f1a744c3e3008252b484e4e6f87c6137c2d494ad07d20274a4190b48b5339bc2d483e9290a3ac272cc0311cb207448e24e7f8e1a0c822d4c09d013201047a045a58b5218dc2d24e6f891239bc2d680411d3a187c744803f1cfe0a04a2e4e6f89be122430d94891cde514473c4e6f807e3a0401e8e5f0b5a09f47378e8b0fee212c90186130fa23ab43c5846d05aa1f6c2964e6f9d5200fc74082d10166086413e803d1cbe0264a588e6f28da1efc91683230d263a648df921d04c615dc75654b1813202446dc5489807e3a042d685631cf209f4a2ec84b205b450c90144df8912010426f8e911d1e0fa430d8e9689bf137c816927382ca51da816c489008240b430d905ca05b41341f4906689bf0f8c01e902d028a137c774814b1ee940b624483e3013a0244020803f007a00ec816817d101e41347748fe920ba3dd41f481d1093602c490190670c22187c22887c720d2407482b90d508da15dc140838b288e47dc1e8502d87c63cc27ffc01b24e53f26a2d945c9007010401f8fe3050a514c30f905089130f8c02087f9100641342448e8f1e63132426e4489900601043fc803b1b2a41341f5803d1dc61224245848d07c6026407b8149004e03547e486930d2a1a6c8f086b90e0e40ec7ff8e331e6240b40ba94270352412608384bd09b940b63fc804110060d448264f31807a010477180d500763654013814901ee00fc7f1809100624064a2982d105ee0acc03d807708aa06a4824810700c212f43c684e703aa05d40de8f309fff00ec0208d95004e006403487b7035e0acc9b18f309f9300ec0208d95007a3b8c0a49051007e3f8c9168fb71013158ca2848038ff2010401e8803290a3be2401c7f91006027404c804110123d062908ea09c87158c165824890130f8c246848b0ff2372c404948909ba12f40b88145013202440208017004e0354a428f85098a52847218fc9035206ac03c8f4108aa13fc0d04fc9807e01047ff80270136041c35e8699245a478c7e4920f205952860d894a09e3352c478c81af1c1552c60d881ab1bf5522604e8099296120264018dcb07d61fe41f1809d0132010401e84e529123bdc74f851b02922094407880b101252d6901868d8d1a44f2401c0990122200ca59c1630425200e04e8099100605aca58c52129114a66319862d09a9200e07b8dcb07d61fe41f184e52532203c405865324061f243e3870d0ede200c18e863309a952be020803d1d860524736540ba816480aa46c7f70f1949ae3278672a02b10ac2f34dcb8ff2363e01d8041290a36c26a8c4fb0a3d350e1f184dc8ff31fe4a42948c8ff30f9c244848b091a0f8c04e8099007a00ec018860f0c3a35442908dc31b3a350c6c784e509ba13140a2816b02e213fc6988d6501aa07443fc90151b960b4c8e8501581360264191837d20291fe601d805d0ff2115468c4db982e2084a6a8c09d0136026401f803d007600c400c851f1b8636746c18d431b960b542bb8db91aa2017c0ea86ad0d6a1b4439585ff0ba21394158816b02e20d7c698926b1ac936e601d803f013a026428f8d831b960b5401e8d430062005c0d084e5028a05ac0b881cb1a623594a1580d503a236e403091d106460dfc80a54ad82d61392a55c38b08354e860ea93a0a953128425f87630eee479c277836124d5529e3e494a58e1a0c6aa51c23d23e94fb69f692029a0f341c68481af1a8d341e0d881ab1a0d51f604c8091028a084ca3e54a180d24aae9558106a93f00ec02e80610ff2343c22a8d96a93b1fec8ea549b85aa0b446d086131b0d52663c88770a92f14cca275495808200ec6ca83e51b3d34a6020803b1a660f9469453ab8eca4eaa971c013000a4b8aa49c0410076359c1f28d5ca923010401d85b9079236caa47c1f102e951f601e803b28f9047e090811f23715236020803b291642841f58db0a9170f9c1f28dc8a913010401d8dc307ce426a94cc041007a0f9c77b814b1f05097e916869304be1e327edc30125313f66020803f007635f47d1cfa3050e3f627d2c03f007635fc7d282871fb5521e13d827d1b194f9e9f3831aa45748ac17b5485813a520e04c8520a903) (ReplayFast.packedGroup 6 0xc43c68693009233fc68e4d2b835606a40a680b10082024401f803d00623c647948eb91e8601e40e884551e7a1874030845d1e56478c16891a28eeb194c26a87752659347e68f81d109be003c01e8041007e3b4c0a680b1004e0f8c04e8091093610fc30d8efb050a012422b86951bda47844204d1f89be003c1f1809d0122126c68f8d21087e05340588027008200c430d86210c2a34ac14280490d261a548f088411c56391c168845125d638fa695c14d004e391481788411a53486c8f14d21813a02441f191d89a3f027404883e30936137c020800f007e347c22b8e209a3f00f4020803f1da6035404e8091093610fc0a680b1004e528425e84dd1ff93476a5c80411fb223fe13e8fac8af3026c04882fc89bf00ec020803d1a7a003c6ca84df0af235740e880d5028e04ac36183e311fe36b4688c525091123fe01d80411aba0274048849b1a2200ac47f4d11887e478401d804111fe21060d8884099ff0244164807691ff115c68848458056210605580688af3010401d94b11b5d15d605594a089bf137c30d83e309be0274048849b007601046d78db309ba15d42bc473b8bda4c022bcc84b0b760ecc4224575808200ec6d9803f1afa1704a48828311fe362430c85a489bf00ec0208dad1b2a137c6d781711aba14946c744df807601041f184e51b5d0fb615a806a801f3a241f1809d0122006c1f6800f076a132426f857507ce0fa424d8eaa8aeb00ec1f1801b076a132404e80911a52126c69644df9d120f8c00d800f076a13241db83ed0af2137c04e80910076158c2ba817109361cec69085251a591cee01f803d07ce397c7408e7909a221022bac3511d11003e2bc8e89002e503400740df8eca1302022c7350701003e2ba803b07da137c01e800f09a2347472f83e90c36398a007c57509be0fb423585791d1200fc01e8d1f07d21cec30d8e5f1d0233fc0ec8d2b1bc21154752838b0c3a3a2c03082d1050202cc1f4803121161cf40a2804523be037c1e8800f04ba47aa695c61b087e00940548d2b1d1600fc740809b012200c417e861305663ab416a86889a5702a4012803f1d0200c400c828105a20f1c3448e790566158c124473b9a3e10fc235803f007a3aac7428e6308a2115c7538de700c20e2c01280a90e760f449d28eb30c323a3414082d11cb252c473a473b8152026c00c873b0e9e478420e87b71a4b174415982aa9a3f00ec21f846b013200fc01e8031002e34b468e8d231a92114422b81d91a56340c1c58d251a6615bc3eb873b0e9e106c27484eb1a3e0684a5881ca9a4b00ec01f8d230062184430f8d351a4a4e948ef94249a9301740308d0308aa34aa2bace890af20fb401d83e709be026404885251b7234821f6c5791d12137c04c809100820fb42ba8e9d0a4a36e473648e984c2200e0a2832306b115d62bc902d1d110fb674483e309be142404e80910936114426e84c509fe0ecc243850d11d223c42dd92030aea0fb22bcc041007e00ec74c85791b2a200c30d861520a2212c2d29482907b1c5419045799d320f8c747803b1d12137c41e8d270076006c1da84511b2e115c21f8d491b3e3ffc93986110c3e35bc2bc8d589a930e2c01d803d1a76076401f8d7b08d6026401880170ade1f5c39d874f083613a42758d49034218840dd8d8727360a0ca23483d89be11ac74c83e300363a3c1da845708a23a2401f803d00620fa472d883d20b63bb47f68e3b00c2076426880a91b0a4084845814528a1361601f8fed007a3bb400d83b508a2416c018861920da51e416a93a5028a361241ec3e91d320f8c7478fff0c3e3f2441e884b11ea480a72dc3e91d320f8c00d8e8f076a115c21f84df007e00f40188e5b1cfa376474b81d9004a02a47ff8e7704fa0f1c30f8e869d1f3a6401d8e8909be010401f803d0992349c7478e5b1cfa0fa42688e971d3e39aca3b861f028a53347434e9f807a396c01d8d2703e2052c0ba880a9d333a24020803b1d3213246938e8f07ce3a4274cc03b1d12137c1f1803f007a00c474c846b1d3e3a446cc8ee71fce0fa40ec84d120c23ffc9398fb928b23dcc014827d0162012434987390d8204bc3e280090022097c1e84e9f89be3a6401d8e8907ce349c93985251ab13a6674484df00823a3c82592730a4a3dba420c27d10813a2626f94c51d3e5224a648e8901320244a5994c29d13522474c804121263a242928f829d3300fc01e83e7200e3c0c8198e9929993a7ea6284df2996186c74f54cd88d600c40ec84d10ff6422e059828105a21e348ea86930006012274fc03f007a3a7c1f49039202253347854e9f87c60274048849b087e010401f803d0062005c74f902b1dee3ff405981d905020b442288457211639049cf80250d3e1a4c03480490352051408954cd89a20a0442054cba98a137c1f1809d0122126c020803f007a00ec0188d8d1b5e35046c0846b03b2186c6e2856f0506114422b8db71a2e1f5c0569446a9930104a648e9f07ce3aa2a64c03b1a5d52260209489209a531e1f3905ca98b010401d86210c3a530469891311b655306a5f94c0a98700ec6b185251b795306020803b22623712a5fc3e707d242c2a5ec27d258152ee15a87b724360122a5cc2eb05023f62a5bc32306f952b69c29202a91300ec6cd54838b6a2122a36c66306ad0f1e1688219056a1a2403583c70d46)))) (q (q (ReplayFast.packedGroup 6 0x358a10ac215001e03dca3e4351828a51da10ac4df001e00f401d801906a234ec06a8d251b32117ca4a87f903b213446dc8d87042a00ac0178d0f1c8635ba10ac2151c1600ec1a883e3001e00f469d80d51a4a366426f845f0ff207642688daf0d861ae46d69495007e35ec0188cff1ffe35bc10c867f0716365c22a8d0f015e526c8ea4cff807600f469d80d519fd085601d835107c6003c01e8d3b01aa34946cc8daf0d861ae46d6949500360ed41db84bd0ac635bc01782149c1736bc36186b906a200ec007803d1a7603541f1805d0002527c687843f1b0936e601d803d1a7600fc6bd82d1017652723fcc3510076137c69287f91b3136be1a8803b09be34946cc800f007a34ec06a8d1f0ff136b61a8803b1a4a36646888d589b2305d42724d25801e00ec01e83511a76035426f83e30fea343c0158d25087e11446cb8465071636b43618d9103b252146ce4dad80ba00fc01d8d7b013600c400c874f23c219fc20e82190ba235bc15582b3058a01ac0568d869b230d4401d800f007a34ec26f80d5013a026409584d10a4236726c7c02b00ba03540e8884101561a8c34f86c50d021e3412d81289a4b0f8c3ffc09d0122126a3fac09d012247621a8c4df07c6027404883e707d20d4405487f520c2476471d47f586a202cc26f83e70c3a186c80d46bf8122006c1db807b1b0a152c15986bf0dd6090a1a8c4df07d20f9c01f83510fea3f9c830922d10123ee23fac00f004e0d4402487f50c3e20247e447f589be0fa41a8800f007e3fb48f1862120410d4626f83e907ce003c01383e3013a026c04880190d261a5439b91e106a2418424d843f08a2115c82d8e3b08ca0e2c20e8d2500d50d4634a83510c361fd400784df07ce00f477380d507c61ae48f0802700361ffc1da8cff897a085610a81068fff10fc22a8d8f1c691fd600784df07ce00f477380d5007e3f9c34a86b90d26009c1f1801b20aa01841c593a71f723ffc2b184bd076e041c0d48cff08b10d4634986c10d2a003c01384df01ee0f8c01f803d007600c40ba87f51b220d447ba8ee91fd238ac3e681d101aa415c232838b0ffd364601d800f01ee00f40ba87f50d261b0434a84df07ce009c01f80311ee63b9c7f387cd03a2035409583c1078a1ffe3ff867e86a300ec00780f7007a05d41a84d1f83b23476268812a8fff096c3c644df89be003c01e80411a3a3b8c0a4803f1fc61ffc01383e3013a024468f905107d60a14825849b087e115c71980a900921a548f08d8f80d208560d482149a3f137c68e8041001e00f477181490c36412c05a803f1fc600c468f904f03b2118430e90191b1e0b448f1948d0d25347e68e80410c36412c28484889a3b1ffc26f80411a3e36bc8158daf0ffe003c26f80410166382c0a48db91a3a364414082d110123f1c94892c09b0b024400d8079076a06a46d64d1d80820f8c04e80911a3a36126dcce0b07c601046dc8d311c82052404e80990122010401f8ffd23c61a548f092b89c57006c22890fb104a0ed26dcce0b029202cc01383e30082364414091e30d2a478437488091f8e390410c801b1b720ad421f82430a960eda6dcc041003201a403581af07da0acc6dc93631e45382e020803d1ded37b615a80669b7301047e14dafa9621ffa6c2c49b1a61347e30e8041296218846984d1d88ae34c23ffc4df001e01043ff8d1d1ece361468f8daf00820f8c04e809107d6126c7c04d1f8082347c6d7c61d1f0d3616020803d1d86035401f8f5d01ee52bc01383e30036382c0548daf1b721a8c0338069056610fc9408f4d1b0a48b26dccdaf0082382c054803d1d86035401f8f5d01ee52bc01383e30d2e1aec024922d020e0a147a684bd1ffe3e1a6d7c04103523c647bd8017272d347600780410ffe137c00b8f7b1a3a06a46d793971e3136be00784df0ffe010468e81a901ee52bc01f8f5d23c61a6c38382d1050202cc048924f00ed347e1f584571f013476020803d1d86035407b94af007e3d748f18f7b0d2a1ba435c91e10166009c1f18107097a34747c0804100360ed421f845700d2382a68ec03f00823d7414080b307c6024400d801907d63e1c7ff83b507723d3421f854b043201a41218e0b056601dc9b181c48fff347c68e87ff09be003c0a683e3008200fc01e8d111ff63bd481491e31a5a424a6d6c4bd020d363e020803f28a63f8a3ffcd110ffe347468f84df001e03dc01e80411dea03540a680b1004e0f8c04d809100360bf49ae861d212e51ac0248d85876a1a5425e92a88fff347468f84df001e053407b803d00761ffc0bb84df001e0f8c688803d00823bd401f8ffb029a02c400c8d2d245a3f146a4c2c5048d34b606a814d004e34ae34a86b92091347668f800f008206a40d58d1d1e7e005c020939720e1347600781b10352137c0a680b10082024401f803d00620fac6958d1d1da637b477d807908aa18747798edb1a5a018422e91e30d2607cc3c64d1d802e06a404c800f09be0fac695819f008200fc68e836b1fe134d629084fe9a3b003c0d4801709be0fac69581b1008234749cb8e3c9a3b137c007809100ee0b1c00b8099033e0fac0208d2d1b0a34d46a48d1d08ba423a6c2c09108aa01e26a4cd2d0132005c0cf80411a6a3474231845d0c1e424269ac06106d641ba696c041002e0b449cb90229a3b07440a680b1004e) (q (ReplayFast.packedGroup 6 0xec01886bf0fea1ffc6898d091a1610fc461c06108ca0e2c0e886211a1a02dc168867f04a613443a78d19108b423420d46bf82e2051406a803f007636d46bf8d6108ca0e2c0e888451b161afc09586cb0e860f442b7861d1b811afe01d86be908b00ec6da846500c200fc6bf814501aa0b4433f86bf89a252146df468981120d4410a8171028a003c06a84df01ee0f8c04e8091007e00ec00d86bf0d120ed421a84bd118635fc6b081d11a56362c42282d1016e345403c81c509f636fc23584d1293934ae34483e300360edc04e8437118614ec35f8089013600ec6958d150c3a483c2b248c389be122c46184d1091134ae1f1801b0d1202741a883b5097a10d435f8089042a05c40a284df001e00ec69688449a4b18042d24845805613a406a8d6103a206c408386b70d821b3c68f81871b7e13ec6a6468987c60d4435f8089042a05c40a2800f01aa137c01f803b006210fc22a86891a5634946968d7f1ac207440d880ab108a0f0635191e10d8a094c095808d0782363a696c08906a208540b8861d1a22524a692c08906a208540b8803b1a4934ae01d805d1a2a0f9430e8d1a8d1311541f183510d7e022410a817100761a2402e8d259a2a3444684468988aa10fc1f183510d7e022410a817109be003c07b80990076005c6928d611aae342422f949301761a240ec81d51aca351c27d81cb03411a26015803b007e355416880310d120ad44048d529a4b115421f83e30d7e022401d8d251a223452692c1d10112051400780d509be00fc01d8031036202ac42291e11a22094c6bf82d11b151afe22887fe8cff074405b91d484a71b0c12986ac8af30c8c1bf43c58076005c0d481ab272e353212ac0d50f1a1adc8244253878a04aa044c3e304a61fd412a825309be0fa4007802706a208540b8814507c600fc0448f631c0a20243ff80a91e8e10fc30f8f57050e52ea044c2530c4209541298351042a05c426f800f011202a40598e0681130f8c3ff8451087e05c40a2857907d2009c06a80311c0e3dac04488091e9115e61f4802701aa478c14082d10d261a6c38382f70af2384c706880900c20e2c9d38e028af30acc06a91e30d2a47841f480270062005c00c808900d206a40d783c310123c849b18f7e87873d2c9cb8f1284ab094c26f800f028a0f0c69083e3013a024424d843f0062095405883e9004e15e4361912723c21a64420922d0c4238bc4048e168af30f8c04e8091093610fc018825507d2035404c8d1f0f8a0f041e28d8f0a42395430f8e2c8787094c26f83e9001e05141f180b1004e035404e8091007e00c424d843f0fea11441e1861b1c4e400c42094a108ca0e2c351869f0d8a1a0436787371a3e1f3418394a908350f0e02e80611c45094e26f83e907ce003c0138351042a05c40a2803f078602c41298579201619fc024861d10123e9233fc3e7007e009c06a83e3013a026434986950d821cdc35c8d1f0f8a361480483c1078a10fc22a851b200213a420d457981620f9c01882550af219fc35f922d1a591afe33f803104aa0f8c1f3802701aa1a4c34a86c10d721f146c283c108aa18748188faf00c24e9a33fc0b107d20f9c01380d507c600c4a2f8fcf0092086434986950d7e1b0422a87c5214e0f04030867e8af300c412a83e707d2202481a82cb0af109560e880b101aa478c14082d10d261a5c36091bf0f8a0f241e292ec84a70f9c1f48d2b04a62024727425387d20f9c01f82531012402a129c1b100ba02c401383e300620064692804904a61b0c8f0926d00cd094e0e880b1004e03543e687c504aa094c1e083c5237134ae05883e907ce009c06a803f006234ec695900b01123f3a69dc0b107ce027404c803f1c4a386c91686930d82347c2908e4c9a5702c41f183e7004e03540d88d3b1a9e34ac0244d4f8c3a3e9269dc0b107c60f9c01380d50062022469291e31a5b18747d74d25836234b2044c05d01110f0e1f183e707d2009c06a803f00623d7c7c983c31c1e017405488091e9e022610c8089245a0f049b643c3878620247a743c3807e3d7c013803104fa086435f84550c3a3e247b4806107164db48f14089843209f402e80a9245a1a4c36091bf274e04ac1e1808904c5345e3b284be99ff12ec321452d836206ac6ff435189be33fc1a884d111c90d4626f8cff06a2003c0a483e701ee00f401d880f02ee07c48c0852c9a1f07c42974cff89be0d441f383e919fe1344269914499ff003c1a8814909be0fa41f380f7007a00ec405920302ee1f440f8878b0a5d0d4600784df01ee00f401d835119fe05dc68783c51015343e1a8803b001e03dc67f8d63007e360426f83e3013a02440188d0f1c561fd46db8d170716363c21f849a9a1f00ec6b18d111b7933fe26f8cff298234ec00780d506a200ec6de845f013a026c04c8091006208440d48d0f1b4e34946d6832306ea0d7c6cb808f23aa1b542689481030a444c0ca8d4e9b2f00ec67f8d971b7936b626f8cff298200ec6de800f01aa0d4422f8d25013202441088d0f1a7600c48e88d9783b2372a69dc03f0076360416882d51b1a184c6e34d25807602ec30e8d8c9a1f017402f8d17037a353a67fc03b013202441a8821107c6027424d8d211a2e06a421f848703e23d04007802b01aa137c68f86c323c201a405683870a5e1fe63c5873286a300ec007814706a2) (ReplayFast.packedGroup 6 0x38cc1e1827f1eb53b3e4f08bc714ee2f3c10085bd1efd3b2e9d88eca9d2b2634748ce911cd6149474a4ecd82f2101c0ba4ecb85620b5c7624eb982023b0a40fcd690599205e213819d0536205c43a8eb8902f0a6c0ce8181084e207c1d78023001e21b47598816903f192414d819d0302109c20a80231d523acc40f8e5b104d3b1612582cc9d87130c9ea83209d73008c468c00f116521d620a83af004621d446b88d10c96396a759c1011d5a45742614ead840206ca754c8811cb62222753c2011f353a76101890a8817102c74e4ea5844e0b7c1584e9f820208047384e9d87ee169274cc09501260ac400e819e9d1f039408c4e8d971a2edc85c8bba9d174b141664e898e4a177a743c5f7213d3a0690986749cf30b849cb81e5002e029273bcbab175e39d63238e5b8bd2396a736ce711d5214947574e5f898218cc18e4e5b8a6a4d1a72cd3032405393618192f69c87193c9804e41a412480a71fc5dd0c6214d41b38b809c6738cc3278e3d9c66199c3e487211c6a17a41b28b809c6b0d945c24e33979217a45e74e2d8f96480a715c2011a3138960ed82109c371194973448d816e123270bc0b52895384ea3394329c230174a124e0f8b6e4fda706c1d925bd382e23692d289b3194c26c418983ae0622703c5e9280d381623693a29c070b6c9c94dff81ba48a26f9c02b25b113d625384f48faf00e43eb47d5804a1f523cfc1e70f3d1a1e0608686908300ac420415183ba05426f7c5e9270137b6075943c9b9707b490e47cd806a1f323dbc0a90f6d13e60f384f89b8f0b7c8754dad9b5a01ea6e0c391086d36f621c843700420e7499382ae9b730aac05184369b6f15dc33e4db5832a140a6d7c05f261136b604a80970556008421b4d9789060b8c0524d8f88fe3cea471c06111c6430c4774d8b847e0b026c2c1951a0935fe10f8270905f08f44174d738b6608ec2f8935a85b30b6413b4d69803a092a6afc21f04e9356e981866a84cb4b8c1324d4f8c7e169a6a6c53b0ac9351e18d8633097d350e059867c9a7f19041a7467da5c619f269dc4831a6f07b428f44d9893e1362698c52d1c223c72696d47b1b3534ae33185390b41345668a91309a530b1489c4d219b8a3456a5f8d309a2704049a947ff804a1ffa688c0bd00f1342616285631a0f08841244d058962140247fc1e726a1230e3219237108b151401148238c9e466c33945898b1250d2404c227228d1ffe054937700911fd607984fd034d1e867d1828111fd1e7e23d8d508e97151c21485e68dd3032c10946bf83d20df2353c21f04f11a2616c82728103117c2b785530432170c3d0879f0f461ba439c91bf0ebe0f3413180070102090c2f9848e8d0f0b1c03b45558bde15522bac0990122058c0dd820c89bf0c0487743ed8a6616bc10ac6670f7a1f22044c5772871003e04e8091007e00f41f1800f09be022410a8575004e0f9c1f48ed71e063c2c3fa861f1be23b7c05482810936184421f8f0d0aee202476783ed0d4e50ea2bac03d0076350210ac03d0076022410a84df0aea1a1ca588d368d0f0fa401e86872962186c765468787ce00f4a588ec48aeb00f404484df001e03dc01f81f10aea009c1f383e9029a1a1c21f868903961afc76a8f071bde18744208d291db91afe01e8041007e186c30a8df31db23c442d281b10aee208a344c68707c61fd421f814d01620fa41f3803d013a026401f80311daa3c1c22a861d1dfa3b74030846507160b448f186930e6e1e3420d81d309d2147c782468787c6053405883e907ce009c01e809d012200fc00d849b1daa3c1c1db854b0ac618747668edd04fa0864916869523c21ba4246824324fe37ba2bac00f011200f401d85751a0a06c40f884df01ee072c6888d3f007600f401f8d390082186c30a8d450b4a15bc41145758076022401e8d211a2234fa246c1b11bd912260de8078878b127425f43c1894212fa1a8c4a11a2d095633990d70cd5094e10c9444811308541ae84df001e08541a880890d12094c0b8803f007609546888d5484b71a2c901425589be003c10a835101121a24129845f02e2051406a803b04aa357ca498061091212340ec84d123aa0b4430e8d5684ab003c26f821506a202243448d1104a70f8c0b8814501aa026c01d8031003609541dc83b7097a10fc12d83c10aea36d46b08d1500c20e2c1298081016e362c30e920f1b8235cca2f856f005e086434342538716018406a809b0076094c6c5920f1ae600bc9d386b7020e0f146d2425383a20e2c2328061013a026401d803105a219fc12984d10e9e21146df457587c605140b882550036096c1e083b7087e035404e8099007600c43fa8d13118634221e0c03f007635fc3fa8d0a84b70f8c00d83b7087e0ee425e80d5007e00ec015825b0aea355212dc06307c6006c1db843f013a026401d80310782358412d86bf1aae4e6c68381d90a42359235fc041007e00ec30f86191ace16943a5425b85a20b546ab86191ad109560b8814501aa0f8c01f803b0062006c35f805d00561ffc6da8d7f1ac211941c581d1036202ac1e0843f076a12f408382550d6e1b0433d825b0f991ffe1f187ff0766350a68cd3750a5d341e01883c10056018c02e80d50076005c12991e11ab601a40d493971a0d0f06015805d01aa074405583c110811afe0b8814501aa0f8c04e8099007e))) (q (ReplayFast.packedGroup 6 0x339c0808cef27da16b42d785a519d541be8c692029f8711f41719034970b02041e18b851d673f0c1588021045e10f42488eb2a09341245e150559c6a0ac47e1c0a31f8541262d685c7177e396479e4e35845e08842b24b85882a39dc3248b851cb62e045de89dd03064bc43c0872906c92e165c28bc113c241240c187810e5238d2824cb85178227840c192f0a06b0ac4010843ca063193c817d2f91a4140b627a8cbaa05306ac1c1502383c603ac0d0501b8cd640263e4870d0eca397a800c63309813ffea5392029ffb4bfc7564fc9a68e1f0431793289f8b192c72d87af268e291c3e486290cd53e8e4f082011f453e4610081b89f134cac6904f6fa1e234827b2c5171ec93b6e1188eda9ecb0f248514f61a0363d94292901e996b14342878cb49ea314dc9a34081878602047e24ec59cfe1f22753c2011499348625093fc916712849fe88278c9e209a336cc7118fe283c28785f71d4d020623e84210922028404b809d010114b65e08bcf1ffa2ee2040cec5058a0bac89984150422401c296864b0cda22cc1d780570c3a1594298853927764d1c26e8d15010208045068a110a1a4002040cd151ea23e3c7c18f611f2e358c14280809a2b345469048b38c96396c7b788b31dab193c46bc8d707013596250900925e119b610882eb1aca0ebc1c0872d0cda3a3686a91f69acb0b14175861d1daa0e04397872d0eca435426191f7020228da296c211058e0b141758f89075e015c30e8d650aca18dc29c93bb0a5a2ea45d88a6d175a2e2c28685c11f2114b67e4836b09ba3ffc7468d150a1e4d4c4e9852d1f293f2618a836f1d1e03ac1a984dd06ae05dc6968e8d1f9225127c4cedf1cee40647afcf5f13b6278c4ee8f89134d40665e0900b89424ff4804d159097d401e14d80229c6738cc26e8d149d8b0a6c7624e8798da33347438cbca00317dc85b4fff9ffe2e5c5dd8e8717993ffe3278667233a1f242fb8779176e430c5df4f918bee208a6b2cbc113c22e5428682011f2235927fec51729593fc6286924a9fb31434a564ec588aa3b3c7624fcfa6be0e1a7e4c50f28e93f161e18fc3872210f27d2d0d522f93e8e5e093af17713e6e05d86aa9f1314342de94ac9eff08042868f769edf28a465f8201275e32da7b5c3872416199a7b4c64f1ecf4be499847858eee1e127afce5b177a2ed47aec201275d209e8ab86668787209c1e14f558c96396c6294f2b8032026c15848278846109c79588269dc7192c72d8c34904f209c03a81c9038e14040748ee29e83027c1094ee39e06045c1038ee29e57109c21188271e5301d40c9818f1dc63c0a77dd14124053b8e00c822124860b32413c075052e065414d934b038e140407481510c721904771836f2806077c109803f0c6b0df40b1834e87870f0c280863d0972209c31a8efa8f571eac79e4efb884e105477d8f291e56192c72d8f4119923d3e3298f4d8a1e3d0e9c2866a9e83396c65b4f2998723c3465d4efb882a2ebc73b8f03044215942d685c7175a2ec42fb919c8af70f242bd46358786209c280863d0c72127477d86351e513cf629b85f70bbd18d679586490846109c20a8e5b1e7a1924752850f1e824d4c08086350b56168c2e5912a9e8319642fa92550c1e19cc2d387ed077e3cfe3b984d49e7b28cc66e81010c9e4cea744ccd90bee3a22794c4151e523cae2288eb388aa3aca794c6491cb627745da8f238a1e0804790d35723ed18d64ff863514853a2661f8cd9254a14dc744463586064a9429b865d0c693bee1e188270a02127477d8ea89e3315dc05d82529df73bec51b8f051e271c84788c72f22d93bee77d8f0da54a1ca43f991f69df7280c77d8c589e0b4a946214f038562026c0114efb82023bea336ca3718ea2b2c671866d1dfb482c8b64ea993c22ee4287820126ae3bda413c501097218f431c849d104e3aa277dc6532675209e14d88269cdf28b46678cbb11c345b432988d7a5ea1cc2413c427104e008a459ca471a26337243ace6f2199209e007882711ae21d445948d7808200fc46b864f21b619ac3e487c70eca4354260867523ee04042fb8a3491af2394689882a904f235c4138d1311c13bde8fb8bb896eb27845e78b751deb0804779d31721993aa6280829b0972109c76f841500463aa41d788169dcf452c18e4ee38122008a3d5c7b50f553b7e322864917613b760ed80a49db70bac1664ed982024cf276bc23106410f0e22a83c29d1717dc29b8d5b0bbd38fe3e4920290db19c43e187290f5a38fa1e1c4510785205e007886c87db193c87443c389fa109c20a881707860fb474c81811d163894175938b0c3a39dc3258ed51cb628a461a820106060e1c8bf83669dab28b46638ac1199e080411e85bd1ea90f0e40b842309fa109c1e183ed87da18dc759ceb31d9e4e2c769c61d0ac93b3e1668ecb8ac6188a759c61705c646ec1664e958f92199a719c4dd1a4126d62878bb887db4ec4158809b05ae008c16680f125450f0e7478e9921a213f40c08415077238941e18ecb0c920fb472d89b51d9a262474849b586ae198c75989b5148e28cc521850f0b6e52b21f6c3ed1d9a3a521f6c64d0c920d5c3318eb31406293451b8a490606127c1f68a4487873a647128e7909fa1054765864d0c923aa47528e9903023a2c9c5861d248e06647678e5b13ba2f2453993010402) (q (ReplayFast.packedGroup 6 0x131420a82411f1e3e8c1d6881f09ca41548248fc31d4a44cc60d85a50b5a0e4421e8f03012e08bc35885ab0cc6050c1ab8e9917b205d260dcfc3082a306c11093b1183e193463c8c7b0cce1f2439087791e0a430c84b8c4a98f716ec2da8cf098f3192c62c8cf519c633bc67b850f0606129ca4b4c1b85620b5c2e7862297b303dc90187c90e1a47ec18e830117b1207e1208f8f209241548998415075a11441c88455087a3c0c051809704420dec10882cd0c3a015c68a881f183e39d460d8a0f18f2060c9404c1f983e284c6448c7b030648a27c7c241104e3acc14d8f6580ea3d947bd4f839d8a19aa7bfc6310bb93dee86584cb0722043c0114f6587221324011819103913d7e2fb8f64904f0ecc41347ab86021eaa413c29b04823acc86588269eb70f1c7af4e79a6aa149a4cdc7af0fd647da413c241052e0a6c413899b1eb639e27b4c10d24ad3d761c880229cf33acc20a84cb072210f40118097014204341088e751eba39e47b3c2030402245a7aeca3b19a208042878f9493370904413829b13360a5c7adc29b1d660eb42728391087a008c0508315021a0dbc07a813506f9266e75984cb13360e441078f53821a008a7a5c0a106f93aa69fe862b0ced3a665268f7f19dd266e7599133082a0eb42658451072210f40118097021a016c74c899b1d523ca6101820112353aa69d78d631f1e3e0c1f38c74933731ec4cd8ce70b76505a74cca4d19de080473cc50d1f29393629491410ccd38f6265839124b9209e120829b0766209c0ed82110342025c00f843c904f209c20a8e75030221b64368a331476291c3298f6690db21b4100864f0cd61f243e887790f164cc4481c5291173143c668486d99d24cc428682012759209e1d681811d6610541c880231f46209c6738a451eba336a413c827040221b47b48cd521de143c6b48f5290db33bc998850d2759209e51f8a13149a4cc42dd8826848312c421384230a0222e47948240903f2e5473a8b90878f19143238bc8848312c428088b908463a6479582410332491c1d98455103d090625885011172108c74c8e791d4a06042138415087e067c78183ad039a076c11093b107661934895886d0482192c72d92a30c96396c7aa8f13148d090612092291c9a49fa120cc59149a240c6448cf52612080439387211ef63d6c7a586e30e5e08f412081b5078e0e12436c4151d52193473a8bc913ba2e44322820110da38f477985b516e2198c5e252a39c9a27fc948cefd0cd54a065078c1b1e273c4c984527f940631442dd92739dfa480a936c73522d948a63258a13183e32049868201212e154c7a543c7815a0f1a45cc427082a401c1d683b31171468e00788c09173463445f8e5b001e22e245fc00f117d4636322864b1115401e0ce9006a2bb194c9805055803a007c15880a30879412604f80a120693e261708ee383ca0dea3fcc7f9070d33ae3bc9332970b032402b471383024c221e1c01f022d037e675920281030f0c5c28fc3010201d420a80df1f12415482487131dc64634327850d22af4a9490986768e271c4c66050559f86412432584152452333a7c4c4151cee2ea428690550b5a52b45d840df878602045c280df22ae3e228add097240631243e487a91e79412682a80750c3618747674f89882a3e2406f915d0e4b10548d190550b8e31346768f3d0e4a4a9206fcf89082a402c324841501be412482a4f899f1210548ad900b1896478e327908d0cd5456e677841518b234848ad92a49f1310547c451d9803a069a8cdc5630599463632591d8a28f192c8cd501981fe0c72759c01b20312e161e18081170a0a6c759914723c649b48c65223a44619aa936c64f00ea1054286866b0f921f443bc878b266214a40c0922d83e2071a8c6c64b082a4634914ce5b199148762f492f2a2bb12848ae51e385363acc32584152346455c8ecce5b197d455e3278075228a19ac11887c90fa633ac166870d0e6a18cc175831d22ae0e1a8d1c64b082a466e72d8ce8a28f0f0c040807505363acc5c28415228e46346678713998e14348cd933127fa060431981c9038e03dc0f8831d0e261e2c294519b8ef61f2c90185bd15814636250841522bb14349fe877b0ef21d9c3c385290982455e0f880f726b9451e14d8eb3170a33046738cef0c9e43bc8a2c66b0f9233ac38691318c660c6a877c23d15a543ae32d8674a1b7081c05250a38412045a5c2c29b1d662e1284fc0f703020722816c6290ccd3ace03a83a91d66406604e843c9f1340645d74eb3875210f40118097014206440e481c70216084a675cd170f912e1620a8e770c92402c06fcbc11cb62ef2040c3c30102037c5c242158a6e194410a422b84564a92388c64b278d037e32584151d66037c72d871119d630d4514818326121c9c3bf933099d73acc06f84150c96396c3888fc31d4a44cc2508ceb13fe0c0c3d58a430b4a16b44598a468f5714dc32b87aa99d7040420a8f888e233f0c7529133082a32fc51d8c47020233a48fd93ed0e2216b43d685a51e7a339206fceb3082a33ac06f8c39145a060c98487270efe40b206fceb319d63f0c752913301be29145268a03212e16b42d785a51491425e901908da2aa4a9206fc41502024234250913318b2314406f87c9240616b42d785a518a942360c192f122b64c22675cfc31d4a44cc6258a3f1982) (ReplayFast.packedGroup 6 0x4aa69548649149a273c2f687df0ed644f451c52a98c9e19ac3e4876522824aa42f6940da27a28da954c64f0cd61f243b2915ba27a271239dc1b32546176c7ad89e30c921cea7add27f08460654280864106de0b8422a82ab038e428c00c94028e77193c4de873b13c138b61868b758cc60d3a0d9ce2d16ea04049518f5b040206cc7e18ce29eb708040808fc3169d06ce32485ed0ce21f7c372876b03663d6c2604e2da5462dd457b8201179e19242f693f10a1e2eea5e5c50f1e412dd696081a922b6176c9518e2d25522dd4100940d075e2e545e591930fa21e2c4da8528a55317b4954540d8a724a04331830d227213f43214e2da2b6176c10084512546176c1d784dd15ce446c576850f0a52426c857878907ca38b29dfc649277d456e8ad86492546503467a8ce316c6196428785f123a550368ad92a3082a39d4a06543da3ee2eeaa08c64928795036324940999ba2d7432c850f0bda474a8add4110bb6108c951940d281249fc3f3915b28a11ac635890cca8a327342f892a88fcf193c3358cdb0f8e143c3f3544ba94e19aaa04d40d2822176c9518423281217a49545409a4fe50248adc1950a0219041b782e105560064851940322b60712a04c64928122722a06d2a3281a2bd45e385f125b22ee26adcd5b243950369518415275a1924a06543d8f861e546f754258182188a851c071038e428c0e45411a5465044a1292c10202192467a8b63047e17c441e5425a54650443248415284a396ca1e5447847e37baa1ec1012879511611b8320a87b19245ae85ed0f821d9c9ac8cdca84b4a8c9609411a8222bd45e385f1284950e60f88386a86716ec72054258c92390c5e7541d8bee2f32a08c649082a396c3248bc9281b2bc4a04c64f0e754dde2f6864b0f821e4c29a823f0aae4ddc51750ef944643bc52553f78bda4bfa9e3c23f275f0c0418d4f51872210dc238847d1f923d444ef53ad8c92396a9d2c39d283920f641e8670a73736f45b05393967232c491dc5ed1ea1451e3d68dbc9f93171c94085a50c4634ac8cf4fa384624a027adc49d03021402454c5e9115136f629b85f70bad36e62f685eb15d132ae032844c8c6b019457b442d819e0bf20a8cdb91b5a20246de8195038e028c050842d224614040e4914f045a18e408b81510c69176e9518db92726176c6558f5b1f4629dc8a38cba9f8b194c8a04fa3882a39d43258dad145222a40ca81c70ce207c491d4f5ba54636e49c989d71b7a10b41dd4cab8bb64a8c6dc93931f46192c7ad864b082a32aa7d1c415254636e49c985db1ced3d6e5a18c93198e29dc11f93a4995739d46478b3f11524e6a463c8c70ce129de53b85f10bde2cda53bcb5b0be632aa454c5ed0bd62cca2edd2a31b724e4c6d688091ebe105453b88a90c92176c5268b631f4632ca2edd2ed1cb64d1c2ed8a470a6214dc2fa81951f9233ca454ca77254636e49c98dad101210547ad93ad1f8a22a452253ad832a07248adc0f720353f1620a86491cb63f127adc6491ebe10547ad8af5174627847d1c5f3032a07243ef850101ee1dac24e84c09eb719247d18f5b1cb617d429889dd22b606547e4c5ab0c72140253bd2a314ee36e43249393082a3c0c7e48b6319664eb467a4fc9882a192472d8fc8a75b08fc9d5c5f3274b019487182c094ef4a8c6dc9393082a06a453b4db9803a007c6dc53a38be64e6e03287598fbe1d642265393872210dc891822f04424e0253bd2c114ed4e062b285cd07694dde2de89aea6eb17ac97f535ba4da19c299dc5af28114cb62f585e9173d4cae526864f0cd61f1c86a91f7146d4ca613d8380a60747dc51c52ff8c9e450297cc64f0cd61f1c86a92f7a3ee2762979c5ef25514bb62f585e919590e161758384a5cf1554971d0e724054b7e2f585e914394b6628791cea5a713747f452c18202193c47a866aa5730804980866b0f921f4436e878b036a111c29752a381024a8a954c6491c854a8e14d927f18f70e4463d52818a72171c2b252238402488a93fc4b9033a140292ec471086d48a603182cca2b72e7c5e390ef1789451e32c8ccf2283192c98050ef8bd63d427e4c64b020243bc2f58fc8a1df32641008fc38a1e4eac9ac48a99cea192c7e18101203632cc2f788a90985406e9ec901a9f87192c5268a371442194c7e15055893e345a7e2ca1d0bd63f127e1c5ef26013c16186936a94ef3c0c7e18a770c923c1253bcbc70b7a29da782cf051cb641264ee8bb5040240d628793f09f873c0c3248fc3178e2e8c2f78e409f873c147204fa39e0a176a7afc39708f210da7adcf05268d3d56320836e9e0b17ac73a8b9e9e072f2473a8bce9d3329d453b8e898bee4e5263dd123086d31e691d87f2983f06042784c1b8bd2474a5ecc65923a521b63589202903f14d42f48725a23e155a358c301294d19b629a85e9282109067c7824120921ac410884510cd91ac604a8097206919b61d6881f09ca09047c7905510da41247e18ea5226610543588f5b0cda1c9473a85a50b5616b432686630cce050c1ab87c90e1a2f6407b81750722015c04b843c97b347ec18e830117a921b6117839f1e051c9673a8f55228e291c0c1886c8cdb105473a8fc31d121964392866d1cea2f6456bc5c10b6a2b5a5ecc6670f921de4861915a8e4b3f0c8998c830e4a3d7c67946b1903e3e3c12090492646))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0c8778c7b1d9e451c5e650ef93c608045d2839115ee10dc032809700f2389467d4ccb882a192c6658c7b21de192c63d8ecf0db61b9486a86710bd63a246584ccb8c963d7c20a8391086e11c423e8fc9272617ac3ef83790dc61e9c9cd8ccb00ca06d29e6c1b323270ecc0405147a28e1b827bfc50f169d3b9e8a087c10c5a3b9a7a8c1b301020ecc0d98b730102361493f8f7f25fe02046c2927f1efe3d7c32284151ea13dfe2f585ed138231ec50f864f27993c0e7af854b082a1f7c1bc86e30f4e3b3c1c88437036a11c423e8f7f1f9201946de8af298f74a041228c7a9d9f06d40318dc1072211c423e91231d9e14fc1228ed28483446c2d241b3a54602040d982411e062d742f68d85148e192c100903519b93c0e20a8f02848306cc1208b730102361497f85e90bda27225b9c64f252109060d980811b0a176c12089dd0a6a1914440c415268d0e160518b72848306cc2ed80810962140412086450f821f2c258927f082a08041d690cd070a22045c88b7123260c344618bc48483176c3228181082a1f7c3718201036a0e145cf806515e106ce0d980811b0a09023b4c7d3264906ce0408d8503661da420a94391cea291aa1cd2ed0c964d6a665cdbd14951da60d980810ed2332a996c4db0995412623e86229d1702dc1294ccb810212c428081811b0a19b466592df25fd332e327864b04023bcc95c8bee8ed3193c32587690bd24c02461c66311851da6327864b096214040c0927f1b0a1da496f93008ed30c3425887690cc63c1432184370a8a448a3b4c64b0ed132668fb85eb19311da632784152572193c7458ca8836702046c283c7265a4a8c82440818ed202046678769010206cca1c945121f6501c665865119824bd697a945f8a1a1fb48c754518ed20204663945f175e333ca288b42918f192c4635439836647fa60dc2f121ed1a2e2f6868a9757192c3d7468b8a1a523221cc68b0ccd02060d990fb03661da421c8bab23fe1054a038c1b198633342868081291a17b45a25407a2663f2423e83a90879306e3b481b3082a02049fb8b41167a143497387eb0ef2430c59d4bab8ed210e40d98bab0bd2192c20a8c1b19861f7c3bf90c31979306e60d85e90a1a473a60dc5e918354e0e2f49383280d306e327864b0f821f2c33385bd15792eae0d9876908722eac66492ff0bda020459f4bff85d650e25d5c41508760e745d585e90c9619b4661850d291a0de466690d51e0a45f45ff4bab99924dd4647443983661da45d49133082a14345d5843901020e44575843d0bda124423e8c1a887344cc20a8439173211c423e85eb18373f24a468bac97571da40d98ba90a1a2ec43278edf18362eaaa46cdbd235a4b9aa44c5f10f5d520e67190c319dd51e624f8cd6a23f447ca0353f584e216aa9bbc5f121e1451607f84c08ed31da40d9945f082a402c5aa8bc115a608dc8a253218e2a4dda8a2ccef0c9e451291dc5ef25fd1cc63c987308ed306cc3b4945f22660e4421e847d087612447e484150c924c8491d86491a4214343bf87f125ce2d842f687dea4772d5c91d8ceca6431054990903127ee193c5a993cd8bee436686c866aa64319249908d210a1a40c43bf8bcd0fe24b9a990caef24762efa973c5f70cae19ca817c4a1277d3dbe18087bd26411da63b481b3082a40bc7b792e720624fd2973c4150c9251e45ab93cd047e4b9aa3cc66d27ee2d427b7d4790bb63dbaa3cc5db0c924eb67218bc2a6ef18b418d502f882a40bc45492ff27e940be81788a91edf19247b7502fa75a2ef23b4c1b30ed2020481752e78bd22b5440f83790b5a16fc3d39479092a31f2817c415205e4eb49bb502f8c9e40bc336937519411da60d98081082a4b9c5e48bc309421da2973c64f290614d48178b9d25ce16f453854838c9e40bc5de547d81fe406a3b4c4bf0ed21eb490e545f836602048ff53f58c92396c9e6c64916ba33a42f68f6ea6ef192465693cd19d14a8e20a8e74a3ff0e4421d4f7f973e36f47e48ba09e9b17d43114e778c964fd26adc50f0ce52dce04b847105fa188a3ccc7990f8d20660f883828bb717a42f68af088a719445b941b38bb649fc21392a30366517c2298f5b138628b44eb85ed145e206420a864f0cd61f2438687a91b7a28ac29c85c7250208c49d7831b004627a4318821f23fd114e0d984531453333c3278f4d19751eae74687c688a7105495181b328be176c73b8d5b0bda49fc2118a29032a1404404849d0c7218f4320836f05c20aac00c90a3014a500c1b981c7038a114c07b8f7f0e5e1f243f5838105d64ddc2fa85f70c4616b43d59203223616ac66653778cea43ac3278bfe9eff1c343d48f7f06391eae32585ad0b964ddc5ff87ab19994dde8ce92030bee1f2466287a9243928a69bb8a289ab72cfc5a18b450c9e356aa33c5370bee15eaa2fc1b32546517c325946728fa333c2f682010ce21cd490a8ac2a8fb4a8ca33864f28b2080433587d10f1614a42878cba901b20342b254798c9619c439a8715063618c42eb94778bea51ae8c58622a8cf2d1432782010cd61f443c585290a1e2ceaa2fc1b325462bac5d78bb128b317b4a29c64f27e551462f892fe8cdb17a497f43858cda17d43ef878b0ce21cd42978e41090e16b41c28622a553080c68c473b8ed644f20d9c73b2546176c7ad81b3255147fe33191ff0bad) (q (ReplayFast.packedGroup 6 0x45c10981cb08ae39b4468800f01fe201a135c87b0a3213c404083a92952007408b835d075e0c34a5c818d19d6072ca1b801d027a0ea425d88c307ba14641358889124e2032675c1bd0426125c22c492789ba072c22b920f0c4634542fa8d2d124e25d44bc85b72339222630d860f090a116403880a490f70c3428c84f101020ebc26e887b0032010445f9137111206fc22c84870c361854695800f117622d446085f728e522260c0803d007605dc0de800f08b222d445b84870f0921ee1d48889295244548da887b066a52bc0df8e350c36116243dc3a9295238d418683af0752186c2af84590c8650648e581bf10f605f2444c30d075e0ea4a54801d0a7e12ec461864307ba222419a833b295e525c0c682a11c6a029430d860f090922264448e34978305eca4b80569113186c22c941902fe05ec0de887b868e52ba438c13d069113c627884b11b0a0654282885788f64faa296c50d178113c61d583b30876215c1d885190a5a52fc278818122d61394a4d90a910f6222420b88708a5b215c1d883b30a3252fc2788181226e45ac89c8e3509ca4a042d6860f0a5a4aa4a0e90b689e352fc67590f10916437c5d98bb9082e13c2878cb9715ce2e545c786450be64cd286fc5270f0a1e1c5778bc30be623f2675cb9d1736129c5d18ba521be36e432290f08f0b48642858cea89e3149c3c284f0a987142c5dd54c188f6148279fcf3f0f1152fe287850d17654aa632292030f921ebc3e390d51b724aa2a5dc09b0555437e5d190df173952e6a4a836f2967077c0e250dfa432437c5cd4e418c8a3902a58c5f3174552bea4d836ea953526c01194a1832244daa4fcb5724322d3aa4ecf7d20f61494840549b86260c54011537389a203540309372a92f08240e580bd02ed458e3259162a92b07140e480bf042545ae08881c922d601eaa49c2d70555215e42b9491896236140ca948d8a0a11ec8a78520a7d70ecc6e053cd8c9e4faa99ac417266946d6189853f0c85232e8da844890af0ecc1d583b11196520c327948d0bd617b442b8b310a1a19ac3e390d525ce45f459a93cd15f95236327866b0f8e4354954d4510a1a463a465c3b107560ecc97f948d0c960de486a88cb194e31f4245844f00c64aa44ce81110396335c0f890349197143499a92e7082e32c446593cd22fa2fd2a46d2ff07620ecc3258cb319de3224286848b089e45bc03181f10406072c08889a2a907520c2f585ed1671520e5b185f3196551ce2878e7924d551465aa85f3194950cea398674a80f08dc18d4ed781ee3b5a9f0c5b51c814f3618685c70a72198c32190cb04da4e6e2d385a326ef1204895514f813e07b48a7533586f21ddc28693fd0c56474a97ac50f10454ae611e8a609b5b07240e28dad08464ba291dc64b0f821f0c8a586fd063e0b0403193e0a3ff03dc0f881c4a32b08dc9d751938caa4502899c7af22431cbc1c350e99eb60542803c50f23293e9615a83209f1f13543b9877a9d8b480c87487c90c625292715c62d27cd2c267629202904f14348e9468b904e1a2c8ff48278d1606cc04084152326209c5e08bc7078e2c247c78af4961317c41bc877721862ee2413c827232606cc345864b082a38ac32792ff161217c497a8b549d673e943e34e2b96c6520c9bb8cf49613193c97a8ce68d171a2c0d98b09179e06cc0408d8513c22e8c25885010302193c32292b89613192c0d980811b0a1a2c2588501030249fc5848eb319ea32cc52685ef0fbe1b8c75680f701f620944d184db1c56122c6444eb39b0a2dcc522923b1441396e325933496130e441d888bf00460a6c1d888bf0722008c29f84b10626190c326864b161232cc5268b6319123056245940096132dcc4e68a210be6450245cc61d05991a2e0d980810962361428083ad117e109c93f83b300460c4c80388b915ea2f1c5e783c70d162e5245cc4b116123d9445c8cf516c63054463c5f1118d2c2645c8cf516c6322467b85f1047e448245cd2ff16e629142f889cc8d1717c4a19426b84d60dc41a4466d8a1a22e20d9c1b323fe02047c7866d0d1606cc57b85ed01022f0c20a83b3078e0de43bb90c317751a2e34588279f1e0202345c8270102192c33681b31d66105458490cb1cb606cc04084b3087a11f4248866d22661a2ca038f5127991a2e04081b30cda10541d9868a9613192c9cd83b3279a17a429a87af0f821faca288ecf047e2c24a2fc50d22f951466068b57118f08fc46353cd99d22d74609850d0bda196c8e9539b8c96105418693cd07663d9434585e90a6a1f043e187ad273608fc767468b99d22d743458cf29ecb198c2a28642904f02043368f65104e192c2f487c10f2637bca1cc23f047a298a9fbc0c100ed3d9604088270102192c33681b3082a0ecc6748b5d0bda0de43bb90c319b919b60d991ff1eca0a6c3364f518c7a18e47a84f65810206cc759866d1eca0204413866ca79b3acc186913703223d7289bd13706dd3d2e0518f4a8cdb020433683b30bb6514a773c6451dcd19b60d9866d23fd4e4e24585268cdb19b49c94a5d847e29729c9c0811f1e06cc04083b327ee193c97a8b50a28f4c94877c7cb28bd3dae2a286631ea309b42d546698c8a19a2781c2011ed53b3e3c9855a99970e441db4c7b81ee4f8a0d9c081096214040c0927f1b0a10540d98f51279a332c4f18ba50bd6) (ReplayFast.packedGroup 6 0x17547b74dad97b236b4a488f4328a62f626d6cbd91b5a514c7a1c5ed0c9e1d447a14dad84d605440ca8dad0bda2cfc5a4935323fe2f2a6d6c195226e00648a7836f06e60dc4a46849d04d605445ec86450fbe53643b584c101ee07146d681f1235a36d28a7d14f29222f640a8826b2a09453e135815117b2453ca82d4530bda2c145a48b51270a4332a7ec30d26fe4b648c98c00a6ff4dfc5784bd982a209ac5ae8bc90c962f62715ce2b0aad21162a18844a9b7435428b8676a96306541b753858a2e4e128fed1fd09ad528618d818115df18cc277415195de451c0a8549f8c8e527aa09c5f1288d4c0605c86aa9c87193c7a14b4d8c8e390a577c15115de193c5a6949128262bbc2f892ff02a12d360a8864f15de2d34980941396aa17a48a053018be24c025a6c1510c9e0654a0992ff0bd22d3428794a10aa652b2a50d0c923fe3e0aa09c5f1032a193c32391d30a12536a577c1510c8e504ca488aeea8270544323941315df2bbca4fc5f11c85504e0a8819528262bb45758bcb23fe535aa09c1950be2191c3d787c3239e1fac3d685091dee504c90e514f832a4c3c8a794daa7cf4f9c6f754478c8e502611f923b9d9e1f028d6c50927e13b3e3c9914b063618c42ad415182a213a4a818647235a1f041bc87770a1a48ec0c0949f09de08fc3178ecea477191c3d787eb133619dc5a7862d247546b6a81864713362eea0a8c1512a06191ca48899b19ad3d462868ce882a305441358cc90c92502467a4bd98bda266c66e4151aa06191c5ec95030c8e19c438a87af0fd605447a88bcf19de1434a584f51a9fa540c0a8864706f21f0c3ca87771ea2060486f94471785428e8fb8cd69ea30544a8186470f5e1fac8fb8cd70a1a474c316923b28790546a818647054205445ecc7af0fd647dc5a742a18c8252320a8c6472a0619c437f8151179e539c5704151832a540c32394fd0f821d9c1508151283a142407b91d30c561302150d503294206541b791370032191c851950506e60a8421185051b6a142488b847f235a3d442fb8bd919c154160ca930f229e06cc28155038be217a45b152018a1a437c900917caa0314344ce54ff840648faa7ed4ef0c8e266c65e537f8c8a17b49bf8b711f8a3002a7dc0bb091d53e639b869ea9ef02ec16991a49edf19547b754f58bea1762a79c50b28e553c624c8622a9df17c42f48b42a603191c98054eda7aa13029bec659094e145c9be8676a9430074a5050198602406252ec23d14b953ae0c081c4a6af4d5c33b54e9862a44da8d6d4df235a19e2a73c23f05e20afaa72c7c122c61d9c800523b847e48ea3a8c50d0ea1538e8be94e1a2ce4eba4c8c50d0a1e2642a6fc5350bb1537632591d30c5a458aa6dc0810a0505460ca81510a0552360ca948d264d53664cd8cb6a9af4d4c57654d5847624829e7c7c30a6a4f3aa62c20901a1503e23e93a50879175ea0785d6a4f7010493d5473a98a51ca9e9c19527a51e16245878494ef22a453b54d387320f8240fc647103d53461739422a5f7194c97d54cf8142126a09fc0ef027d53362e38ccca9971ddc27754c984064fc28b9c48b22e60f02a62c77b0ece0f02a5ec23705e23eba9ebc0ff27ae4582a3cd19707695146a608504a61f24041b750f18cae31ca696c171261d0bce17982ed011d13c604b852084d709ac2788d2d21e143a63d787eb0ce534b60ca8d2d21d251443208505275b0e4499ac47b086d34b62e68d2d074a19041898315224610dc28250e9832a43a428150f184d613c48788edf15ea4eb427890f1266a2ec41358ba51dbe12845e794c321e94cd613590f109e23b7c57a8e42a1e309ac8789483266a13c46619479277d52c65b186770c5a0c6c11b8ae0a66b4cd4a41902ea66b13c43259483266943c613594b121e1524e1109492a1e343c497f54b184d652c4278864b292e52ee3278826a9531954a5454b18c9e52a699783c0a287450c3355497a92e17cc2f58b42a92f324c2f68b2c9b73105c6904af59b7252c457a5473894213baa28d3c5226d50760e281c9017e01ea99acccf266a32529e2c02107694da61a890f09a5b34b489c8564a55314e49b451b5882e40c2878d4510bd617b459850df89424f127cbcf970b6a16dc54f4f9798d2170455f4f5b8caa19445fd4e87860219541934d2d8c7e14fc89b4ceb8c9e43625e0c2f1070122265cb8bcd0b7229e2135c26b09e222240ca914f0a42108c28284b9013a0ea40118e350b5a18e423f84830c7a20242d583af093a14245e08edf295a2f3c57b8bbb0bda2f625e0d4ad178212fc3b187670f12435429481f1038a03dc9ec8676978313747438cce91133d6c6da487b9f764174834901d1b363fa405a82d329790d6624280a484d709ac1d4835884d713c41d784dd0752158c13585190102171c30d861d07ba1164a0c94bf206e370c84d90af1fa20f9c1438a6886b338d41ac4807a1623e5c29290b48543006415080a486b352eca54426b89e20ebc26e826b10f60d644448017007600f40488099001e045c1098d2d100d222627883a92952007425d88891c69249e89585a490f709ac27883af09ba21ec00c94ba90f70ebc1d4887b222a222471a94a891130ea42e38665236a52a243dd49b2952007429f84bb0c861994940913926ca0d5c5e0426b8a3213c41d784dd10f609ac00b80910132))) (q (ReplayFast.packedGroup 6 0x34d43e4920319c217dc6714d358e421d541b28d348e8b3a0485b87450f92480c6228c57184242fc61750b78eaa34d62878c17269e309214ac29505f242dc1d58d3509ca0d7430e85650a7e42ac04c837b208147fe2588505037e209283cc203230d0a563c2807511ea01bc14a8e3520f2188a14ac7851e5642dc1d58d3511ea47fc14a84e5215547fe30d8f2b277601bc1ee84e5242606fc263850523fd484e27283dd1e564eec41291ff86ba428e28c8485014a073480e905d20ae3fa47dd904d20d2419423080bb00c2428a8c3c48b0a5d42de69a878500ea0ed401082b105c2139c858c35d2081421e2878cd6a0fb3fa47dd827d1b3541e695b82b0a06f16dc45d500f804640dc8078484a06f008c052820703160712807c51903261412769c3b50a7a3b4a69ac78500ea23d469a80a30562008471a83b50b5a186c1ee84850a1214642588505276206043268f2fa95a3c646228c2118ae30bc7bd83c90916426278cc67724260d9269acd350222506403787851e560eac78c93bb058e01d447a849b0c4616b47e884ff1e5e04447e8849b07b652b481b9323201d40de04f8207038a3b8c807d08720ea41f46d483e7190d3f4628c90b10a413c6608890cb098a0a5405282072a6a05fa69ad3bb058e1e1403a88f500de50641da80210a7a0e3c1c982b10aca027c16785ad093634d478c4f7b98b217dc62b4f198a3e3c6274dd07920e641ec7778e9b26e6369a78ccf191e5f143428794bf19ae425c61e4f1989ba3bc685b8fd1206e42a484d900f1b8642bc234857704f602cc8ff478591ea506429d93390532159420a930511ee0e4416393bb053a16b430d9187013a028422d843108f6448c7bd93230f0a54741ae8fb5208e40ec81f90171fc2364c7b680b905a615dc13d91fe8f0b043c03a94190f0a3bc40de80eb02e93bc622d81c528623bc48238f1900be3cba78ccfb5207640fc80b8f191fc1428e2bb82528f0b34b40c090a3298a480c6108c4d188a1e1461754c58f921f3c3bc8749266230f460c8c27217e3122851c3650e461c9c39487cb0efe1fcc90193312145530e143827b1af5461e47b806f2856461c00791a3116a143ca565187896202947bd818f0992545428050b1831e081c0e248f591ea0b8c158860f1c6923d629d860f0ac920c630186010bc60a7414c829f0a76174415988f50b9a15949c582c91061229e2b7900e906342c42e68565046217d40d4883127f6530c1ae94c50bea17342b2823104e642c441893fb0762461ca61835d09c220d671b901d20ae3fa48268d9b015a15bc0128e1a906320c411588ad114e16dc41a54c5a1fe101ca7c905707160fd482654c3838602940288499298942c68c390b0a2e7367c81082811fd9070e0c5810b040e070a858c5cd035245cc858835d007601440b3910f27f602940c581c2a30f0e941f050b187c606a48b9835d028a42c40b894e0a2e7419c1ff9510a1630f8c0d4814529c20ffca88816b03953b0e2538517230d299e2868a8291eb180c30085e3053a0a642fa829f0a760acc47a860f0c2e18542b283ab04620b24a1a8273075606a42e88a671d8642ac01d8d15107222ec2db88c0a157432c011810f09953b0e84e90ab071642c2533c1a90a76174426484c503960724a8c81db03023b8c0d3801701e203ac0528643041219341ae83492a2253647408a9b14ce1ac453d48f58c0618042f1829f0a761744159860f0aca0b2426e83b5071e0e249c58231227606a485895390936024c06681a7038603dc47a8ec3174a2ec45e18b97298645ca761c22b1d8630ea47ac64f11e954e60d4953b29f20d74a9c921f02ce071c68a8181184247a45cb553b8352193ca9d94f8aa7b16d453454f99c6e407482b905d015a110c22e94f8aa770d7447a80f72a73072c0e48207034d42c67299039213a42ac056846529f2110c858849b01264c8c84148f58cd623d47cb55378a12208aa9ac35d06ae54ce09b8176a8e731342869472aa632ec48f48c3aaa5f081c0f7552d80ea1162a95cd9b0ffe38da740ce8106c94c36325930ca987530c5e1552992a2145c4a74d879fae516c6c35527831e1412a92cc310a2e30caa91c71b0fd9548607380e90c85547ea8e81c68543193c150551d812e0284109551b899605c40e55511a0b654441c59050aa33015c1048058a1b7082486d551783be0deaa6cd4d91fae0a146c3551583c20712a89c4dd209a3fa480e8e3720ae41741f2828308862a72a88d05b20a2408471d906108ca02b422194f9883a53e4036550f89ba3454a70cdc50faa394a115c22b23e92216a7090ea906320c444293950fda1f2c445950d8b6e480a33cd0d50cf1542e38791f4aa13199432155078a421402a82c3c9209d41be83791f4a9fb00f404c837b0691536e25c850090e30d7443854d985060a346bd4b6584b22d92a65c47d285152469938db5096e10da2eac4a10ba9523611f8ec490ab003c42a537f832a14128ffc3e70cf946b632b8ce0a29f19949d8503186ba0d227a1c09501260df26d6c65929b52f6620b8c9e808b0bc402248a98cc6168a42fc37301491f9e38a91308bab532c1bc42a18cb2196c603426ba8e219d20a8c26b02a20a843f38cf485432f640a8826b1b5a0a8418685d529fa17b4454885f074e526a2eac64528a64dfc2f68b3f160a2d245a8849f2062) (q (ReplayFast.packedGroup 6 0x884a9c4eef9fe640946d38f7d0f7e3bba9bac8bf102e003c8d193751161448e89180230936026c845550786ae05eaa12c4b9032646348ffd3350a09463627f8501086e064c891483986ae4102296c50f18490d66296850d0bee2efa14ac29506b20ecc41c85c72a9a0544920807b0c02509242bc63b28ae526a41cc35907560ecc14a883902a201ec049809710ae10d48584857832a12c4a83483986b20a5414f883910ae1a2a41cc2c910720a5414f806f06b20eac1d985650c7a18fc29f90f509360b1c14b908aa1eb02748918d2da15623de08790f490730a5414f806f06b20eac1d994190ac6183c30d861d27760a6c14b8d2d11ee20e485548f791ee506426484c521ea20e401150f5832203d40e28159297134b61ae811107ba34b426590ab23fe12748c688bf001e22d445888b70a1e43d2696c1111a5a13140c08195201e230600788c1116a4bec45b48f7a8320c34a4d83571073003c6c3883886b30a5447b835925020b240a8954f8c024ce2a2dd0b314a94d3e2db8b2686b30a541ac815111ee42c699c860f2a210d6603a83b506b214f4164856486b30a5414f85630c360d62851c57715bd081e0c68373040e04dc0f743598c1e187403a83b507260e3c00d802100de23dc14b93bb26fe42c491b84dd21460d5c19a94410a3206341ac52cf8a1a2b52858c30d06d20d5ca2d45999556122c55c4295852a171c2cc82b324824d3c858954f076a01c447b934f0b320acc9208295250214e42e385672832091c00c821f259e0bf43118607014a0734895939b0cc60d5c80e905720ce366c8268fe905a21f82aa8cc3b04562ec2aa7c59905660a548cb92808b330a542e3934f2a9e49042cc90b187660eac03d80910126025c060887b2156188c00e860127d647fc8584599aa9e490414a85390b8e4a041238021076a01c496782fd0b314b3e01080a30c1244ac7e44599848e008410f85991b6718e49cd4599a482188c2fa8247043e088c00e8019046250649678f650b3236ca9a7c2950b8e4a0426e83b30992553c920807b0126025c06086230c024faca0e8247003a069c9a7931aaa9f0a54aa6c2c92501552e331914fa426190a3c2c5c70c46126c05184730b4a34ac13842958f0a0a541599241229e0ecc03d80c10c465444a1655498a1e311260ec5c10b6e3072aa3c5f30585453e14a82b3229e030416b82fca29f1e1414a82b32482188ca8882b3285a01ec1d494350bea4904a0c84dd1a2a33ac6448c6d190e19248b247858c3a158c2af829505661e1420a930511ee0e4422a807b012a025ca1584b12a8e0acc8a782a8aa8f12c4159807b012e024c04885ad2482484c32185210c9a14040c0941900c6011490185e18bc22b3454d850f1e3117861789545184217845c35545978245fc1b240458f921d54390804506ca2a34aa0c5f30899011602287d28f0b0a54aa087852a870d5c1bb945b89ba41026c3cd871ade516c7d047478e8e1fb23c2c785052a550615983b300f6025415994c3055954ee11b82f105791e1614a82b31b8e1e128d4d3bf097e17b43b68bcf15c2316438a8fad846e47d2778c34f1d3703bc32147858f0a0a5415994c32351178611b85e090f70254049837a8f0b0a5426e87850752158ca61887a9c67463400788bb22ca22fa43dc32305664904a0c82af055a0b8c00e809f01460b3c1ed852110e23bc40a2887b293a14540b181571d351e1614a84dd056601ec05f809701264904290949c8bc33ebc7d683e71ad90a5614a92410bc20bac060807b05fa0ecc1d480a30f0a38ca859d53b0b8255027bfd0a1291642ca719c3db283238cc7bf502787ca0fac6ca4f7f964e295459586570b6e10e23c2c61d0bc30a549208f7f0c4617d43c288f708aa11f42f0942b0aca12c403d809501260dec123821f044a193481355418b6a297a813d41921b22cac5b08a630b72409aa9fcb2b2a772d842dc8a62aa7318141544785852a3dfc92086232a2250b403d83b30f0936ce1ab8db329b2293c52886b114c5544629d94c5a44a15923c2c5f5248250643c28565048e0084a1a84dd1a2a2c845958b1f8a1e09523c2d241283218f4298853d0a7650d43c284ff09ba34545908ae7163e2c8c5858659094e54427bfc2950abe531447b839108aa01ec04b942b096201ec049809701223dfca8384b10326453c0114f7f896201ec04980970122484c321864d096216b42908501030254ec7bf92030f921f3c390874906ca54e2a9dd4ad1e322c6aa9ccb0b162e2c44a9ad0bf1619484e1879212a9fb00fc04d94fcaa2b0cec1978642a163069c8b590b0aa230c0c32587baa9c304d40bb54c5a9860a54156809500f60ecc15680a3257e158c156809500f6115c17082e3059e028c04f88092832148426e8ef10ea2140c0de949c842b191410a54c38c1e4ce29b9c50d16ad361ea618d86852b0b2414a534f8a3212c447a52138622008a85bc4750935422e3068622a04f409c6d582811fed36ce6cf9051204241847f683e7050246745554d459a8a13446d94f2f801e20e2740c2e704e534d665a94bf01fe264247ac5190a0a063c290848308ea188a3c2c4830a42027c30642558c9e09523a2c03721150a5603a806311ea1e1414a8415260a23dc1c893eb0876027423d8471096214040c08193004614fc2b285ad2762193479787450a1e) (ReplayFast.packedGroup 6 0x1df4397872d0e424354952943c8efb40941c0864b254a0adc39486708e8f08ac53c8b97174a0bc42458fae8547308454d8b87185e122ca5e418f96562d84a9f8b3909162d3c8fb87472179011600c83b3008a2b9499c4045a64a1f4c39a8295003223dcaaf88350a76531442a8415264a158c30e93bb031e0114264811106ba55ca022c7d30e6a07240e5818103e2011415a8386831f063c264811106ba3eea0c7c431264a1f2439081c9039606040c7819303e20d949918f5d0efa0a8c86d887091ef1784858809d1dee50a40f88195038d2156a1480a301420aa400e81a722d6547a2f0c3ab0bc242c241ac53b298a4c942b183ab10aa42c4307861d260a4eec2f08835099204441ae805920d241347f48d8714bd20d63e8878b0f921c840e481cb030207c41b28b0d230e2c2a2f0c2a72936432c85588f71eb9147e28493328033178428f815115f2006494085390752559c123821f1b663d94aa140198bc2006428f8151052a1e6c0a88edf106a487c8858633235120d60a89551106a348420a8459092246a424e850509fe063c290479baa7e1e6a690cedf1a422f348b28bce9a4334842f683790f821e9c8a58dbd23ea315a690cae11fe631623cdcb1b15ee298c5b08b630cae14dc2fb86750fd61fb43f9870d0f361cd48fa93290af92be62e380190a3e05446908af8a43f2b0c11b8bb09a43348476f910b0c6646a466791652999442e8ec82372215476654d93b315c1348676f9551235218cc690831b22172e1c9d98bce9a431c5438686710e5e17b45e08ae095f33b7c58d8b4515ee2d845b183030cae14dc3dd849f169d20d6aa891a9094255822f0c5e128f2159429e83b48bc351e428f81510abe3504157451faa220a5441a8af90ac620d429d80190a3e171c14a85e08feb476415445e188564c14307861d277617840e481c72216487c02a8d8720d241348518fe88bc311443cf85e10396039408b9565034e024c02b87f502d652723facd87259e410a2f0c181082a076ca8c87f5034e03c4321864d0bc2348458d451f8b8e468c14a861b0c3a183c9ff84590e964afc2b1842b29364eec153851f004606440e481c701c6442c90f80551dd2361c826906509a22b3268cc5f30916346241ac53b0c1e4ce49128834a39b50b43114ef790aa48547974e33834e071a28fc51f0f3e22ce0f6836e906b0e449c04019a88a3b5414a88b3250214e4abb83a91d8e559c1238019043e38cc22c849121fe3bdc26e939b225651b441a4ef79b665602719d281048e087c572824091674c943e390d50c9e22cc284867691673bdc7cb9557264a1f243b288b3078a13fa459c8b3288a555ca6d8ef72166054471993250fa61cd43e390d50f921c341c8880d0462473277bce612aae4c943e390d50f921c34a2288b302a23b5414a956909fe137431e90b528b615949b982311ded55a64598151288a3b5414a956911660544aab94db1c6651141c8880d04624c943e390d50f921c34a5693731def47d477b8ceaaaaf51144599587264a1f243b28f9707821c340a89557046212fc319849f06362ecaaabd5570ac9561e76a88b3288a0a540a893952ad31374a2dd0391ca60ad4ab48fd2a69f027c05094cf211542ce859934f28b541262489048aaaf14fc15754d7986e17dc61c51cd97823a648fa91f715213bde8e68ef6a88b171c45985ad052a535c90187d30e6a1f243b2870d02a20e0c0f881cb01ee555c2619444a9af05442d694ad24061f4c39a9373070607c40e580f727da535c5755559a4061f4c39a87c721aa463c5e095570a1a2a4a9cad2030f8e4354a56850d16a655649ca5585a112140aaa9c1c7243e0722459c8b32a2155363118ae58bea33aa459c29515ca22cc57cd3390c221162459c5c715ca16b476a8295240610ac9dd84290fa61cd457c9585082a480c3e987350f921de4390818106ca22ccaa984dd2b0e485417881f1203a072caa6816706b9561e9988a92aa9b072c07281a72aca078caa64af9a4061f243b28af90fa61cd415380230322561640c81c694bf15dc52f4af991a2003c1e088b695cb2b941c890b095cb14eca3c93808efb1f4c39a87c90e1a1df457293af15f13b561758ed4ab0720340c981c6ab03230c1ab84dd20cd55fe8418171208955f63108458aaf7142472154db8326536aab5c0a32ad55116547944516f555e616b82a8aaef51e4940557586b64102a67c093299d55ce71b82b5203955c60f1813caadf46748d151b7813e46daab6c87b25a155ae04b82fcaad3088415755678446091aab2c1e5034d3b1e00e824697b3335c5ec8ce29cc31424a564d4180424e02697cd411ce234bc0a58e609ac703540954d419ac635040a68ec69ac7051c0a48d628b27119c2c9556385c20ac2ab0cbc304563132aafc85517823cbaaaec70f063522ee2fb88baaab7366c80e82811fd155665aa85f716a53b7e3258edea35b19648d65557a4061f4c39a87c721aa2f0484b8e98aaab0d2c0af8352aa8b0b9413953a185d21832719ce3310a94dce2878b10a693196c9a4508789a24e8278cc50d210d1df6779921514f51bf63be86fd0579348678c836526e61c9caa2877f1586348456a5553a4061f4c39a8bc114f62a4c9008a8e91672c4c4598b0eaa9b0c8c26e8eeea2cf459c8fa502595ee2f0453c4ff397824d7c8fa4f7da672)))) (q (q (ReplayFast.packedGroup 6 0x8240a282b303521e148cf8af88e8f0d741ab81110cc61d1c44b4889803220c4940824500360eac2e3829f10ae4dd445b48358bd64b62418c88900360a544188835002e0264a7e835d2aa604440d384b1112d20d600c801b052a0eac76988c11112432c011810f0392072c0c980eb112e22c405182f9238e10d4311883524a922c677182730691225ea8d835c9063006400d82951da622241ab83771062468c0078f2f206e4112418c019052a0eac76988c10046043c0e48193112e0b3474c8835106243ec311489780320eac14a8ed31182008c08781c901e2064c0e581db21960bec17c86210c2e1ba433283dd201e190c29d843a9113006444488c1112e0c3414f801b075622c445b80170122448a45bd0cb1a5a008a458c01b0756006444488c1112e0a7c14a82fb05f2188430b88bb116e026404e800f28de0d7410993eb11623dc470484431ee5230629f82450ac922ee1868c1d21960dcc87a9370916f04440e481cb07ba06040ca843b0a32121446090da912f006414f889700360a541d582970536348460e4897a346003c79790371175222600c82951da50206752885f0b45015671a82b08037006402a92810b8e091400d83a90102222442f862309221144493954f1d49217e30086090561020602a801b0752006494082450b8e0a5414f8889052e215c04084590922125c30a8927007e09c442f8c1c81030ea42e380812092114421e879f09ee188c1b792a91b95222600c801b00aa188444b911b2a59006e02a85c711da553c00c9281048a0a5474c9281076a0e3c00d85c70a7223b49a2913b048a3c144448897052e09c42d2861509ba544c83348978c42185c7e4488986ae198c461832d0b4d015600c829500aa222444b8dbd116e09141628b8f0ac6297c30a84512671225e00c82951da6225c45b82c514be125c109818d03be07241b780e7022d225e769829f059a18841d4952d010211ec88c879f290a560c70194ae9113015400c8295111236f412288b7112e2e3e15880951e81225e00c829500aa0d744448dbd116e547444b91c709ce0acc0d485d111da0ed41c494f891eb076c0d34897858a0062444c05500320a5414f8889058a0a5c45b8563112d22de0e581c701ca045a44bd51d238e422a444c2cd0c3a44ec2b281170c7e52e40e5818d0dd1015600c8295112e468c02a88b71b7a23d412282b105c208c41d485630046042c9ae81c90302064ca9894732afe47a444448f5848a0a649c583a90ac6008c52f81c3092248e202ac019052a2e3c166822100aa23d42b18e9891eb00642b188f480ab006414a8b8f2776225c0a282b309ba01540ca836b0a323c648404b8f80320b1400c82951a4d225e00c8d41112e0a5445b8dbd0ac6297c22883a907ba15849dd8245028a0acc26e80550302185499c8f2b0562008c17080f301e2064c321864d0cd6420c3e48f970e421d941b283c1183242e46244a5faa5a188c82485e324a9225e00c82951a8222dc6de8245028a158c1d483dd220a08c415981a909ba18846ac952d2a1e3454aa984151f2e06046b28a5f0326008c40b91e9112d297e60c91e9171d234624893fe916f051400c82b3052a0a7c26e8a5f048a3bdc9dd8055075222da02ac1a90392071caa980552ab654aa45bc181032a064401188d1001e22d4a7988b69def0acc0d486211ab23bdca964a5f852a006414f82b303520b349dd82fb0c42015ca968a5f1def02043cf95529da718748cd4d4180320a546a08dbd048a3b4c47a8e99a7160ac404a80a305c63a6247ad34511da4e2c41a88f509fd3b4e14a80191a82158c6de4e998936188a6dec8b90aca38d429d88549a83051400c82b3052a06a414f84dd1a4e35046ac901d27763fa42b19067050654ac02b942d0192188a6acc61d220a4ed48338d9b2a560a147f44d4180320a5426e8d272aa606541ab830d0ac64b1c32683350cd61f243b290831f2e12fc1e0849f19a616d46374d279da60b32690c37f06fa077c0e34af995f2411245fc53f1a8122ee007956f117622fa60ec023032252ba57cce311fc2364c14287fe94bf366c7dd952b04fa3fa247bc10b24ad232e7e98dc504fa404242ac2cd05f20ac241ac83126711e6e28791da8efb077c9874747a8ae432a224c33b0c850e16a3d8d5928fe349a1acc18106c90a8e11b8ff2803300640c7d225250101162f985ed1859006600c83b3008a054400c818f0f36520c1ac84b108921d1c151872f0e5a1c8486a83852636141428481810a3d0e169f5847d07091896ab58622854712c4151931b0a0a14240c087470e5e1cb439090d50a3f0d8c31686768547158c9f584712ad60a8a224cc21170e30bc245877d0c9610543d7851f26350d66a4184490e8e1cbc39687af21aa1894325867506b219da3a3d0251782192c18191d8889331646178c4d082e1df20c7c019008a4c943e390d5031e112499f931a88934c943e987350f8e43543e4872102a21124aac874717824a9474c4747983a191454c8a97151617b49f045e18a1a309a224d0b32729063e022815100324fac05182ac808b00641d98045234600642f084492a224ce47be86130c220a8c0c74449a346178420a818f0efa1124325822b046e2aac55c848b0e8d11265cb8ba5204a122c397875508911df66108b87185e122c32587478be6232a151c2a30e8e) (q (ReplayFast.packedGroup 6 0x75c7644f6989620c340ce8f68a353043407a51a38c9e17c4a46519b8a1a49aa8c8c65923fa19da8bbc1b1005602ac03385f310813c5625393dc9c1345dc78a8e08a2f7180496b5177836238228b5d03b0ade3f826dbc46d1b6d42b6054804ca1230b8c15850058cbe38ce12c8e32a00747e48634ff99f563efc810827b1fd93eae7d5828904fe3f5a7d5cfab05063e82738ce712006423c2bb90ac9ce339c47fc856b200939c62b7856d212139a66f18e69035a39c2704ce09035637e278ac1af1e29454656d8a79047e298a11dc23704762f22571cae316e208dc5824ae3847a08ec571514f8502389a859c02921654536146804ea24700a402551219b36052c774412b81ba04aa885c0dd030d43d69d882a8a17b07941b592cca17711eca144ea39d62134475150b9872a0eda859c287009142c6142856f0cf9422e1f783d8a1070e2c23283cca0eb0094025504988e2370281bc1e7033d409600f83b6a023118c15a94f6a01f051c6ec4ffd819249a27fac20312313fce0ee821285bf089c16f82709fa335fc04a91bc9ee352540ee81c49edf03acab84f55818a084a797c479072e0f82762c00d00261f8a741c5ed0bfd39ce28293ad0a010cae01a8037065512a636286810952358a715cec50c5238aa702c0b3245601326d6c50b0a511a9e17386a69b531f1c8694d838c963dba2a7c49f0c963dbc2a786b096672cbc59c8a570b7a17045998b1d076222d45964d4384da091a69ec6510bee19ca69cc63d0a0214141cf933491e34f0433b48e58a82168a3f7c79d0fdd237621984fe91b704447e848cf8c8e4f3a45ac68d264922b601e94af01d6008a445c5770ada414243cc2d11a85212e32d915122f920ae67a881b8bde32ca407c2a5052e0542405c1db033d1abe01986ae8ff7009c06b81ab0162061c444804a8f67032401d81ed0f651f6e16f80a48f9b11941c583ca89af035c0e78186845f0ab4154822f0bcd08160ec9286823f210496d87cc8207103406490b681f347ec9ea9358813302cc026400f81323d3c0074031a64a1f4c39a9178801f047c04c8879264a1f4c39a800f22f2202a007d3250fa61cd400788b50ff6010401f803d007600c40a284db119e406c07c81031c861454289838319d60e0410282d323aa1cf48ef8697009634e47028d3c813b17bc9f9409991ca1f6c26b809d0132148479781450132024401e82132176080c73981491d911f6e00b84d7028a045c08980f7013a0264290888b0fb622b48fd87fd9d1a1c2a3edcd8511e236b48bd44d7823e203c26b80f726a6206a26bc80f023e027404c8521001e026c04c804100763cbc3fe888b2346196426d88db1056135c0e8820511ba212c19194e328ea0df4696827b05a241d43ed8da89097468c26d88db093e19643fe884b23ee34b43f587ed0fe61d943b9873507020bbc7b884d508be1f9246ec03f00763fcc6c18e830646009c02580f9276d135e24f8659201e135a40dcff511b5047e7aa93250f8e43548fb8f55264a1f243b2864f023e027404c8521012200f401d88791c86237441288cf1ffa202c69780ff041a4fa426081a9093a206a7fed3250fa61cd401e803b103205da7aac11f013a026429088e5007a00ec28794811e123abc0a4880f02ee07c4790482b8a1e14a482a87868aeb06547aa411f81ee047c2ba850f1c864d4c46d4575823e03dc43c88cf2036239208fc57511ba390c04e80990a425204048803d023e203c784814b1055047e04e80990a424194088809d013214840b1811e9057084c7ca4575813a02642908ffd290212c4280803d1c8615d4415931503763c24407814b1f2915d60d490650aea047e08f8f949ffb12c404e80990a4214040c080f70a1e21e480888e50c9e3ff2808c4b10a1e206c18193cd1e5d403e82a87709feb136c8d14ff38136026401f837d1fe91f6e22f87da913f419c826856f1fd1206e40d9327113d12ae06a84ab09ad0226236821901113f3e20a85e69f5f178c21b4fa582024f8a7b9c11126593dc607080d509813d062f792d891bb143c28688dc9e5f143c4724f2b9fc63c162688fea9b2b35ec2bb8d949def4db40264ed389a21f12719c305064d37ce3d48df29c2f1674740448d805612326acc1471ab1164e28485929be717a4a6f4dbd815637ca1e3c64b078d137e32584de84bf00dc12f4d658c8a45da3f2c03523a102262bb87e5011135660e88d628f8b052c70b83e7224e1f14008800325a90ae615c8d5885773f3c8fd42b985720aec8904d598f5e1f04397914b1f4a0e1a6a0c647291134b629393550ced349e08091fa9a4346448a691fa98334c5c3334b8f85ba4e3a57cc2010a51297e7498d9b02923ba245dcdc70b5522de85a909b07d2370a458c3350c85224604982091c65222636886949063193c8d648178b36190a3c2c7c926d2525a3a3c1ed06f50a5633185a68037526c45b401980360ecc444801910624a04122823100360eac2e382950e8e1e1445884c92156205c8d1800f0d6253f444848b18392072ca8e81db0426471c17d885f0c451e1614a8019003620c42e39281048a1d1c44483ab0a721e14a7e88978cc6432c8a7478590624a041188785102e468c00786b111211e1600d82950222072c41887850c0e182486d4785803620c400c82950222072ca8c85c7250209143a3888906ee) (ReplayFast.packedGroup 6 0x7b46f281e91b9a543c68e8de7236237540e6846b09a21d14a7b4d1d9a3a02c4a6c4d1da3623754142947f1bba0fa46ed950f1a3a46cc027550f83be07a46e8814b1b9951fe050947e8e9b0a1416a874ca9fb4ec4158546d9bca11ac6ee84671bbe51b488d536f816e02cc9b3d3671ba134760e681e903ca07b46e6936f1a3a3792a7dc6191bc153e62c88272a9ef187c6eb5489a9123762097d129025d53ce20284e4a9bf11b423184691bba37846ef83f7223553666e894cd83be376a1e7c4d1079d5316a3f8ddca97b0c8c138537180824dc222ec2d5050a11fc23984791bca37846ef83eb016a145422e549d9b9a13446f2826d05ca07b41be549583d2050a8d8d1b11bb5448e191845f016a448c34991bf04ca52246ea426587d20a142b78264a2470f9c05a8145229a013c8918dd7050a374c6ea9489233d52360a281291bc607440b88dd0a9130cc46ed4d339a66378aa42c04d0516374c6ec8337233d12ee01f83410c8648dc07790cb09751b1e004800b0d8d52061a181431d3703b474d547f9e76378aa3dc5211bc951e60a2814b28e704ec6e653cf89a24f3aa37c739234a43748628ddd0ace162c1e783e91bcd51b61fb8de2a8d307b429054639bb2470c6e9545b8ade184c6f354578076031c052415782ae3762924c2d12492375aa22c4770a411c269bd845f08c237743848de4a87b48dc01154079bb20cdc6e654018c2637a29ffc5251bc91ece6f187b325414fae6f183e30f6601629f4c5251ba14f861e6856f1bcd4f76062937b1a064f24143802900994f3e0a18dcc8f4711ac3d18de4a79b077c374440f881e016a026c0b500994f261f393679c5e340a355c2e308fa178c30645c585ca376a288c3e708da1ee491e83cf0b8a377c28886ab1bc948460ae90fc873b11ec1ce51b185be46961988dd8a01f3a941af836b1b9e4dbc0c491c1030a37940a2900f0352082c6e8514986fe373a884c1cd03a641268448de49d07099c37691bf00024a1a717d10f1bb1382e14182811bce340c70591091bc1382e0fb8de70f62340c6ec92111bc51ece0b98dd88f6302ec16a828107ce36da3d3c45120911e963088de68f47117c3d98de08eb30b4401b87e30d66469410b8783056617fc9b191490ba20da489b474d8ada38bc395c001001646c222ec06108ba4912384c1e108fe1482380cddb08f6178c9d046ab8f3e373c0ea8ddb1b9a0b941a186be8b8b003416980bb08be00e435a86ab0e5617142ff85670aee4eec6ea45c5871633e42f5875883ef07dc14182891bb237546e985c3a386376a0fbc7010ad60f9416980bb08be00e467c82f703ee0f343a091df0f4a1e0c2e185c51c163a0c6a083790fd61e9c225873d0a2a463a0fbc2d301761c0417b856b07ca117c01c800d03ee0f3c3a091df0f4a1e0c39e85c51d0614548e741f7801a0b4c05d870105ee15ac22f803919f21c243d8873d1d0607da384c013001a0b4c05d870105ee0acc2b583e508be00e467c86ef0f46098c2e18dd50be220242e88e0b0e561ad40fbc1f70a224fc2380c56b07ca0b4c22f87050e021c248ef874d0ec24d9c1e78e0b29f60e241c5850f0ba210fc6ef93351bc94f0e6ec815f1bc54d7e99e9308a42305cc20845818b0e16022c4c3f30b1145ce03781caa29f2f049af94069f3f2504742c5f3130139962f7893a9c1338247324aeb9d0a2bac4e180ff13792bae07d80fd15d53a1649e8909020224da70bc4811c2e167401083e09cf711bc3c6475d81524f0a20ec48f0eba1d3c20e4e2f85aa0a149224e1d89020f826b7cce10b7a2b2268dc13301e93436908848e91cb1804472401180220f2a685cd0b1f7e3fb413e8d9e9a17342c142827f1add342e7d0828b1af5246648c8a2b01fe277a146cd1b051a34341418d0a851b0a141468e1c9a3738bc8a78d1a9c2753648b94d799c2651a46b34d6d840608044834d3382e63ff2691d4631a4634cc1408e849ad703c40cf4d239cf60a0c69145a98b5235e47cf8d6b0b5235e47cf8d6c9af316a4144828b04fe35e26b5c2831ad5458e2f982c0a1e3192ca0050958cb243c23fcc2030ff214a26dfcdbf07d24252800c1012002458a9e0c2310ed347d438a8768a76f08fc11553b38c8a43da3ecc6450fb14eb63278674a72b43348aa90c69cd334c473447d98c9e1f62899c64522654e061ae834c98f331e48be45d7882e17ac2eb84ec9cf70a141468e7aa6eb18ec31f85a09dc33db40a58ee09f3f0a14146828b1f3d4a5e94b91f49a9f18ec6a7537389920ee29b6c021003e0c5a9b4c5eb0f5d40de282903709fd3ea62de8fa8a6ab0a6c999c023033a52ba135c26b0705439e8738558a65b142499b53298f224c5ea5286310ab1444e27d91129c5717bc715412d81aa04b210dc21904360c6a96dc23d13754b562ac92cf8c620c6a3adc75b0f994a1e3498048a4d301cc16651d18826474491cc45700f148ae29993d0a43f08847ae51fd8d1613fa88fc5e9223d306632a8c18a3f317d493551db92b208fc4d051d9945e03fc4f151d1818602f420951ad847a41ba1cec39d09ee10f27efd52100453ece1a5834f03d23bc409e48ff8a0a23fc27f4fa9847a38aa5c7c483171d38ce2158db49aef19542db8e332792480a459c1e7116516a67d485a91aed3ea67d4828104fa3eca7d4cfa9050e3f7a764c1d5039e))) (q (ReplayFast.packedGroup 6 0x9a60938de92a3237540068de5002e099c6e88e2f171e340c1408dd684cf53640938de9087a00346f28205002649146ee93eb1b9a021406981d10f8a47543d18d02824f00346f294d9040a004c10e8dcf248a37749f58dcd010a034c00b8d1d024e375c92f8de104ce37440e887c51a06515c063847b237a377c0a2806123a9099e13394d9001a379400b81271bae54646ea8e2f271e340cab5827d058a374a133d4d9001a379400b821d1b9e049c6eb925f1bc249146ee95191baa15dc102801327d63734042829303a237447178db6824f49146ee95191baa15dc0068de529b2081400993eb1b9a021400b8e0b052607446e88e2f25c2340c3d88de0802700346f280131a664dbc6f092b51bad004e9228ddd27d63734a8c8dd5001a379410e8dcf01a6005c00981d1024e374471783cb1a0609e46f48ddf0aee0e2c13392e11bc21ec43dc8dd70e7e4e3c893951d291a3762133c0a324c5004e6ed82e100260c8ca008dda8027376c9228ddd1bc654646ea800d1bca005c68e82670a4637a421e8483288a0f2c88b801328b61ecc0684013a7d6373404280d30fca051401a873d0dde477ca8c8dd5248a3774376826927d2004c6f383cd008e1044681452384ce54646ea800d1bca08746e792451bba4fac6e68035010a034c00b85770a461cf43f286ed23be1bbc0a28e0b04d2375c009925f079a37841f391351a05148e0068de5043a373c00b8d1d00c2377c23d84fb225a0292133c00d1bca08746e78d1d0146099c0308d511bbd099e16b8dd72a3237549f58dcd006a021439e86ef2a1e49146ee80850aee382c13343cb8906498a13cc47b2225081600b8d1d014e34cc05284751bc1003600e83cb1baa376c17294bd079637546ed82e527d637340ec92451bba134410e8dcf01e603c404280d3003a081436587430a4647ac030800d1bbe0f441b585671d4a09e42f283450c85148e00e95310ace09ca1e5c3cb0f7e376a1e5c3cb1bae49146ee85231bd215dca7b93eb1b9a0764268808501a654c436391ea8f7f0f2c6eb94f71a3a52da37bc1450dd1148e1e58dd705ba148c21ec21d1b9e007c00e8061087a377a291c3cb1bae0b7489493eb1b9a07649228ddd09a2021406991eb064651fc6ed43cba7d637340ec92451bba134404280d326de0f2c68186f71bd2148c8ea87a3828a4a846f14523803a01846ef85230bc6424237bd36f27d637340ec92451bba134404286b58aee382c1494523843a373c1b58dda87974dbc9f58dcd03b249146ee84d1043a373c042801f003a0a0414985771bd20f2c0308ddf05c610f623e85e30562067421e43cba7d6373404281d91bb249146ee84d101a6475440191ea85274bbc76283d0843b0a4c10e8de927d637340ea805f248a377404280d3002e347416e912907960294a2b80cb019e340c6e88de10296117c84387e51bca0c8c6e543cb843a37a49f58dcd03aa017c9228ddd006a021422d847d090611dc35a8ddf1bca37843a1838b09a2148c1e542938dee376c191829328011bde6eb82932a3237549228ddd27d6373400b8d1d1bb61bdc22d845f0f4602949bd8d030f7e374237bcdd726de08746f493eb1b9a075402f92451bba02140698d1d23d613446f286b389061482149d50f043b53646ed9401248a377423695191baa15dc9f581811b9a075402f8035010a034c00b8d1d19f20c8c18880f5093a54c435986b50fca47ac37691af0e8613442698e0b04d237946eb80130432087492883cd0dee378402383e5052554c69228ddd27d6373406980171a3a029c69980a51bc211d42388de51c1a377aa8cc01d1bb60b948d28270a48b5464480cddb06463474480472b8e564912a95c5c504e1547e04b912a9b97372c6ed52b5802e4ad46ed551b82963742a8cc01f1bc654641f883dcaa33546423f8de527d6373422d81d908e6378469980d3010a11e46ef80611bc61f940a283d709c9546600f912b2a270fc46f140998502026400282608b3b1674311550f9bd20ba46ed54f785b6376a9f5d3eb29b30b846ed53719a3a4dc26dbd3c91b6e340a9f5cddb1a3a0df41998dd8a7d3347414182851bae515c68153e18a0210f2894c0171a3a029c69980a508ee378240bc36f0561167e2cb859f0c85021604282cf003a09c4a448084826304c489487cc8a470f9c9f58d02855738346e640878b2a205a042c2cf002e007468e8dd505a2375c042808724860aaa043cddb010a021ca348de4831312e429140879baa0b546f485e31bbe17446ed808706d6373c1af8085011a034c27581890db21bcc20f838b2989021e68e93231bb502166ea8ddb059e34741bd82d51bd211f46ef84811bba0e2c2418de5002e0b446eb8ddb011a021c04280d3003e0d7ca4d836b1b9e13ac0c486d30db2477c379841f0ba234a46e982190d0200a4681910327d64f82924c2d51bd2347423b924882af07640eb81d31b9a373c6e880eb1a3a055c09e43fb80420f8470e83dd1bd20fec1138dd487f711fc6f283fb1bce11746818e2f27d111762b6845c87f70fec6f1409985020262a66c1450425112618880ef089151fe17494019a3a0df28f8c2dd23e14ffe0ac91e4a6cf375ca008de69a6702d405c93669a3b34746f094cd1ba2376c0f693fe9a3b34746818d331bb1347668e8de7080251fc1ec8ddca8ff376c0f28dcf00be) (q (ReplayFast.packedGroup 6 0x29c019873d2842048c6f28d8f1bba0f9c944809a88bb0a4c00993eb1b9a1ecc68182d9029637449bd83df0d2611744748dd888bb1ecc68180130122003410b80050046026c1c78ddc87bf376c3d98d0327d637341498013014e00cc8df800b0f1a07546e7836b10f5002e02f800b1b9e15e413042d98526376c9f58dcd0026025468e845b05b207546e7836b06f50b6616c8dd705264fac6e68013014e025c3d98d0300661e3439e91c50e8a1a4c3778005009e098c1f183c90ace0f7c6ee445ba7d6373400980a70f66340c02f80831b9e15e436442d98526376c9f58dcd0026029c3d98d03019637440e886c90646099c02f914884cf4fac6e68013019637440e880cf1bc2029c04b87b31a0600cc3c6869304ce013a149c013012e02543d98d0305024fa413e8dd71bce34246e9426787ce5312132cf3b1bb9055e10f952a824f0254138408b825246cc8594017843e50f2009c08b1bba004c00b847f02ae379200bc08b1bba4dc46ed4013811637741c7808b1bba099489582650026022c6ee87b31a06005c0938dd505024dbc24084791bd2377c03083dd0ace1d646ed42658116544c6ee40139bc6022c6ee80411a3a537c6f480131bca11842338de11bbe0fdc8eb86092609022e0068d1d04ca022c13393c302790486191800d1a3a05140909472824705140068d1d02460a4a132c2651bc20b646f1800d1a3a44246e883fb1b9a07646f2843d88ea498a1fdc15902790b660938dd504ca378416c801705a21ecc681828126de003468e8267028604f419181451d050b662bb856f0f4a37a2133c2651bc2005c0938dd505a21ecc681828126de0b642b383fb1bd21e9413382ab88d60aaa1fdc017024e37546e682651bc20b449b78d1d08da1ad4268904885b3373400b81271baa0b443d98d0305024dbc01982d91bd215dc23686b5036e1f8c376878d000a049494342d984ca378400b81271baa1ecc68182810f4a15bc1f481b710f21f74155c0131bc909960938dd50f66340c00b828105a2117c9b783e70cfa15bc6f387b10c1e37a20fbc4691bc904ee01183a50495049e2e2803f002e1ecc6818d1d03ee37848eb8ddf0276377422d8126827707dc6f0803f1a3a11cc052412783ee378401f8d1d024e379423a87da824f07dc6f080170f66340c0068d1d024e0fa43d28de31bd2099429181d303b237446e6815902750996169838b08ca01849b787b31a0600cc0068d1d0e7a477c13287d705560f42132c2d326de1ecc681803325d61a4c0068d1d0ace4ea46e990b3028a47946e8843d28f1049e232806103ee378401f801726de1ecc68182651bce1e946f482d3024e1a0c357856700524ea46e941278f66340c0068d1d0a4607646ed8dcd024e04ec3498145009d099600b87b31a06347405284771bd215ac16981570fc107de01f8d1d04ca02949dc8de7002e121c17581f70b3a37720fbc5670f66340c1f5801726de34740fb8de9090611f46f28ddf247a1d0c34e8525229a53346e84265802e1ecc68182651bba4ee42b3858b1bd20b4c16c83fb08b70a1c6e985c31bb10fee9b787b31a06026c00380290f72374c3a08563043e1c1c927824885b31ecc68186930e721442132c59107f5005e00b8dd681370f9c0264017802e18746f3403d84fa0864014804d04861bac34d4017802e159c16c80171a3a15b42b78de91bba0b7493d40178f66340c00b803f1baa0a1442487b31a06005c01f8dd5050a026c132803d1b9a1ecc6818d1d0b1e2002132c663008200fc2d68d4f007a0d3c2d28ddd0f66340c89194fa8137005c6ed809b2801005e3d98d03001a005c142828b1baa374c6ec919f043e0ce4196943c802f005c6f48d1d2362375413294f701490b6616c8dd4845308a413942aba80e4f3a132c2d50f66340c22d826504ce11746ee426787d219f2132c7b304ce340a00bc7b31a06347400b82dd1bc20294699845b090211f46ee8ddf247a1d048d782ab0b364b940148dd3276a09946ea459b8f66340c142828b1baa4ed46e942ab9a3a005c6f087b31a0611f46ef84811bba48f43a1869d0e8246bc2418de508b60fac69982dd04ca37542cd82ab290a012c6e681450b1f1ba4a8d42ab8f66340c00680030052374c8cf821f287a0c8c1a082aa84cb1ecc6818d1d04ca52dc6ed45899a3a1494a3d458585a61cf2291c1d9280d0fee1fd94f888d3363c6f1443d8296501a16cd48905b10a4e09e8dcc84d30e3c2c44267816237441338de302e23762133cd1d016237440538212843b0ffc24d41278d9e1b0423485f5082a0b7c9dd832306620d0c96b81271b9a029c8074205859a4d8a093c2e5007e1ce40308d1d0ace16442c2858f1bba00e41c5878d079a52046e687d703a237946e893c925c2378204cc1d3273d0216009946c802f033c8f840139a3a116c290400da48a377410e8dcf001a11ac2328de50f3e377a006c21d1b9e4fac6e6808501a6005c68e800d1bca004ca6c81271bd210f424180a5013237849bd925f019237446eb8d03029619fa04cc09904ce374204cc26929b2049c6f4843d001a379410280132a3237549228ddd27d6373401a8085002e38bc5c793c91a06375c94582930e821d0c8d7869d013204840274293a48a3774a8c8dd52792005c0938de9001a37945c78dd704d238bc68188790ace004c3e687011bbd) (ReplayFast.packedGroup 6 0x49da1efc3df130e04044a8490f921e251a207c0c9081d03f66ed91d901fa03ec5d84ddb931e247408089589bb308049f849f98cae2776100826a92d308044ee490f92d227e407f890e92d3040407d89689baf375c3ee46af860a1abc8be4dd79406040461c4dd586ba1baa6e9c2031221374611891e8863f4f5418f452b8372111c2954dcf8c761904a7e4dc381da5252040c63f0c7619049d880808ebb42a48578e511b86110c3ae4041845a01026e6c7ab0ccd1356253850b09a9372e28686769b6f17a47204d8b894e3e3c78a404189b6446c895804107ba45ec6c54db3a3ee325a6c5c0a329360ac246ac5ef11a91d0632b87408cfb073c33e43cf88d60f3a6adc6591ab50afe2f682be9aaf16f48d64d5583c2084a6a9c01d284931be31e8c6e9aa30a049ce4d4988ca52aa5d7c3f7175d0a2e1f5828a9a7f07749ff43fb83ba0fea699c0a920e934b601290ac85b70b6ca8b44d78356135a3edc03f0fb534760f191a69a13030c91c4d0384423a623ddc6490f7533e61888ef099a717bca084c6f896e36ca5e7c5f11b152f1e0598e1a97730c3c7b241b38ba206ca56bc5bb15ad2ebe23991c69747143c63743d9a2360f6422c4b95817e01e25c7c6450c962f0a577c3ef2529122605f84888257075409549e1872211541db428b80520a2c02649b586d6024c04a95650fea03948b944fb89f644624c5c2e30bc64c1a350c0ad0d41246631c8d3e9203124c30383d71f9123a60878844919f19143e086690f2618a4a024789a7261e1c3c487910f9640b4a0247dd936a1f723f0c38324164c923eecbb9179e1fec3ee87e1179d1f765e78bb90ca61f745e388cf172a0eb404e8ba2919f143c3ee8bc7179e16eca5647dd840227843ee8baf10970ec400c47dd8fba2f3a424c50f1a59200e28787be9003143c8e947fba40a434a3f0cbaf0fbb22d45dc40d180a201bc06847d7a506104a3e2c4b11ee51efe1008c788cc30c1433047b38cb20e04a3886768f6303dca7547a5a3e606ac77947a3a3f2188a3acc10109851d167708d928e8314dc2fb857c8e13074ca5642c380ca438c1614707832a5072381c5410a8a0ac2380c0ed062d1bd62f987ae8de73b1c08c46efa6da0e62376c4631f351bae1a6834f05ca08a2374c37720811b667ac8ed1029635ea365c4a7088213b48ac913c8d9345d419346c78caa19a235ac23d0aaf192c3e186710f2a1c5496785568d5f212c3f587f30e1a1c8439a91fb07064a141b1469b8136168a341c45f0f8919f60a687fa8ce70c4418793fa8c0b463c3f585d58e421de45778362834b067c0d281e709fd17161e183b88b870e64895459d803a008440683b88b3724642cd80fd020225522cdc98b01f62eb22c8c5cd1a99163e2e685648b17329c2f98b568553008415482af05c61d2a2c4c5890b16355c13e8f568b170a1c13d8d548b133d246a982811e8d0e7e1cf843a8b0b0c0c38145798bde17a465245238bd2233a288c64b21ed11a68bd91012891117630292b288b7007c08943df87be289c07d8ba887bf03f407f89da879711ec9c643558a1e334a16cc6390c820d32155cf6f06990a4e99c90b90bcd09de01f801684cf44847ba4265820251842614263861a07da130cd4d1ce5097e16682311bdd08161d7801883ef4c9c9bf88b32981055e1538022824719242ea41219e3219ca04dc63f0c6e0d2a048c2e92721023601d84072155021605b858480273ad40d68dea801b1184057844309d6061c36c86d50de61a9420d800700d1002e0588ed28007109496b4001920202346ea93eb1b9a1ecc68180851ba2052c0008013014e00340018dd701a20b4c0058de91bb637743d2822707d24534048869324c2373a001cddb011a375400193eb1b9a1ecc68180851ba2052c00980a7001a089c0488dcf246200a46a48dd281234e5c8b99362811b02146e88013000202449248de1012e1622001c0010026025c04a80031baa0b4416a93e926cd000e6ed8001011a000a042c0010026032c6eb8ddb05a637a41688dd5011a4fac6e687b31a06002c6ee80850d2651bc26883cb1bc9021600980cb1bae002c6ee80011bb60b446ea93dd28c5002e0008ddb05a637a41688dd5234a4372000c01300021c2400087b30016004c04280d08017000400980cf1bc20aac6ee846103ed00066ed800b1baa0004001d1a527d6373400980a7012a1ecc681827104ee46846e982870516375c6f380cf019616446f08dd11bba52743e24001801637546ed8001028a376419883548003000c9f58dcd03aa373c6ed800b1baa0004133809b067a0d140908227040904860098091001a005a04dc00327d637340ea8dcf06fe376a001cddb0016375400093eb1b9a004c05387b31a0600cc8e2800300521f946e9832302ad00069f58dcd0026029c04a87b31a06347402f8083000200246e7804906d61a4c360929f0251002e3d98d030246374c10c8013014e376c149809b0d2646fc13083230016098c9f58dcd08b60dfc12f81d51b9d002e0918dd304320a4c04d8693237e09846ed8013014e1ecc68180330242002c3c6409b8246374c3d98d0300520a4c9f58dcd0026029c04b80491bc6052c6e8937b01360992091c2930026024400682d907be1a4c22e86f50dde46bc3a1812300c2487c6ef41238f66340c00993eb1b9a052c6e8937b1bc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x433e007943ca197003c9aa50b9801e552a859c00f266542be007931e983b003c60e50ad801e436a00dc00f00353d760078f5ca157003c85550a7801e484a852c00f2935423e00794ae901b003c40648c3801e230a71ec00f1c793f4600793fa9f83003ca014fb7801e491a701c00f1c053e7600792429f33003c9744f8d801e4b827c5c00f222d029600780a48047003c0114f77801e432a7b1c00f219d3c7e2f88f1e9e6f142c3fd4f1f847e42ca78ec503096e4972787c10101f13c2688d85aa9d4717bc2f48c629cc73a8c7314f01a59a140a4b9c20312e53bfe34686668cbf14cc181865f0f6a2246391836080e301c44484eeb8be217a459448bb8a8222ea71fc5bd0b5e2a9a46ac8d51c7d3b9600782a7002e003c1538ee507524cca772c36b26813b26007819527a610cca5745758aea4dfa46ec00f002e23740114157801e0edc9a0819d02ad3afe00790a498cf2f7c5c68a0b1f4a319a297d1810a5d3af600793270536005a47ac8f50395022e059808a9d770dac0d14eb7801e01d472a82f905f64d740e48edd092254b4212847b08463adc34588549d6f007414d88f4915309b44544e9b9d3604f275ac2310d613ac68268fe90aee41a2755cd7903620a32748c06100be3aea43cc46510f139a62fa902c9cab01d4166407f80fe012a727c49f277d045e26481169c9b3edc2bb8fc09c9317ac7204e0da02a18f499b4d81850e36022d9c2a7002d16c62d885b319e616fc64345b38b7216cc64145b195562b6c2d88ade9bfb143c7264df18c7e18ec32085a729a24dd26e7c5e705c643d26ddc2e11b9d225e29f821f0ac91ef6181870d23ea1ef411885310ac9164e22187b68017164c6dd90a7211e3e340058f008fef3e4c72792dd1d550c7e7878f991caa4b7475842e78fee0ee201dc3f500ae0e3c1fa951e8027004c02b8097252600ea093c75902020c7a01dc03b043e004c0938057012a4ea417385950496225c3318df1258e0c3442f4df18076087c009812700ae02549d482e70b2a092c44b80590cc60f3c6f083a92426008c7cd954b01e6438c26e8178912f0eac44b4deba13642bc1f290b4879f0d0401f84ba85cf004c02b80952752087c09382e70026015c04a93a9043e48d2097c1d909a204bc1e74d3180ba01846fe42718bce3a920c4cf771c7206b479b413b99ba4d4c664413183064df2048c4d1026101463238649199100fe3218017897212dc0114013843e00ec0288fd1237a02549d486630122005c698813b00a23f448de80952752198c204803b043e02441fa801701a648dc9039387221242e40c492590ac234ac86e803f215a44b475f8eb51dca37ac7758013039e00320c4c40900a246f404a93a92172442409d8fd10cc600ec10f809107ea005c04b8093240e4e1c2038df104e20b9c0c480869be310247b14271a386034c173808701e63adc7348ebd1be23bfc0068f08827701448de80952752087c138840900a246f404a93a907ea00ec10f8fd10122198c7069109023a005c0698323270e168432190ad01e612e4724834d225a04ec08e81d11d92076478f413ba37a44b487f8407240e159c8de809307ea180493c913905663a4409d904c9c9310240288fd1237a025401d821f01224ea433183f5002e168432180f31fa246f404a93a92386087c30094409c1b3f448de80952752198c10f803b002e34c6a9082718a72092a09dcd31027639247068e5082774b7478e8f8b001a3e52048c3110275014620490ff043e01443448e810c450146204827124b200ec0288f9d0cc60fd417383a52426435c887834d1202024286bc21f0076102413883f505ce49642ca90dd0076087c1389259074a484c9fd8f9d080e444c86b8178a227087c01d840924b209c41fa82e7074a484c871d1c306de217a173c21f1a56092a138c21f04e20b9c8cf840921c53e7620490ff043e00ec7ce824b026a4fea884c40721fe41ec20390ff2386417285ccfd10cc6087c01d8341002e03bc85c50e3a1fe188a7b1d0ad05be3d8c9dd50ad872200ec10f8f5d05ce35fc90990ad075e496286ec3a527f603ccaa550d781d242e6954824a9f3b467c13882e70c453d8e92c83f51a553c5e7ce8f870aee3d8a760c0e90231222626b88891e91372604b80930a4135166a28dc89d6f3adc0ea81d11e2d3ade75b81cf1d8142ce3258101107900fe01f802304e609c425c92a8a15b11f474094290972021a7d7c47d1f5d421e0ce9075897203d2824c3e710f138be299823d1c5d40b686690d721d5403e345931a9fbf3f7c4dd85af136d3f7e2d985bd1495049e09380569f3700ec7ef4f8f84762a6a445d06d11163fb27b2c37729364c3a458d21311613d5e31e85e69e93009c058814d00913d1e2e686049de318ec31f85a29dc301dc22c4cad9dc232b42f98b5c9dc317c42f78b389da7540c5ae85ed19e93b162f885ef16653a6611891f49d070a1c1c34e738b8616aa717c5b30ab1386e118955c9c17129c285944e9bd304346f3c31124ad372e32b8dca8d931b241c14de5a7aa45826f1c647223d1c7e38f91f29bc3031402b4ddb9bb62e4c2e08a74919f16ec2f788ce9bbf17243fb4ddd942216dc4d642e58a1a0b926edc5b72a79147e3c0877f0e521fc428f4987a22205da35ac5ef0d69181646093fa85cb060c30242d985b20b9448c49518ac6) (q (ReplayFast.packedGroup 6 0x124c24c872b090e07b45374703a0aa1faa1cfc7030c45047e08f8870840f181c1eb81ef073e16820f7c60707ae1212068d0ad014a3e74068411f8076047c327866b0fa21e2c249859504de126405281370cc6121c1038a6f0b5a3a942a0860122f616841fb9041065a190c27e8d0f03dd29be3278a6f158b143c8a14a6fa426450c33685bd1589081e01d84930b2a09bc24c80a5092a121c08f8663061a081c537819b06dd29be2d6846906de0604327866b0f921de48a194bf196a487c97f45958b2a21c62d68ed52a991c0e33587d30e6a462a2cfc75914dd165657285ad0cc600ec90584990b2a1cac2d182e10e05165601d84990b5a482c08f86630b2a16946a7860923ae0d4a2cac3ef0075047e01d86630b5a047c249860707ae482c2d084e10b29047e43884e1023e0cb4870411f89c221c408f803b1ad216b42ca94690cc6167a6b4c87104de047c01d8663093251a405281eb270121c608f94690a4207ac818412fa40e01cca0d411f8076198c2d684e1023e124c30383d7241616542d0411f825e138401d86630b5a0d74438811f11c921c6270835d025e00ec438811fa1c216b42ca826d0cc60c8c6b48e170826481c8de9237077600fc25d8e37018a3e6c21f8ee91eea047c7494d698b5a417483286232082380c2928f748b2b165c2ca8413226a188a438c4e106ba04bc82e90650cc616b46b485a319f218247d9830d0a4a3dd4a8b834903ba21c26b4cfe920ca198c31e863f0a86026c1a78f6f03d23cd49f0813d20ae141c6b480e309d652fc4c88fbb1d2603fc13f8abc9a5f445469789908e570dc491a412f8076198c2d6812f0a82180439543f986e60dba097c64f0cd61f243b284e106ba419401d8499092a198c0978e9b07f209bc0528f1d21c30cf48204f1d89c20d748328643093a438478e94bf1322451465a472b87de16821fcc499092a0f8c33185670b5a168c14a8fe90c1218641fc8f5f014a40746cd8e1320ae073405982d108ce1caa74dc63f1d4a198c1a5834f03d24c8a097c6631d3609bc097923586e6029274dc30d06960d3c1b892bc80772b9401d43998a8a48e201dc03b0b5a3a6c3208ef126ea0cf4196911b073211fc751c5190a42079c2824399a6360e648214e9baaf63a6a62fcc5f1d463202918c63d11d2132a74dc03b0cc616b4918923504da3a6c23c923d0b42150c1db84910c461214125956b13c2215291ed11b24793a6e2d693250fa61cd401d86630b8616842a08e9b0b5a4c6c3d3946aa47b4c6c74d5235a64a1f4c39a8663246948e631e8543247948c691c803b0b5a198c23c9230a47b3d4c26552398076198c2d685c30b421504918d00f1d370e64721497393f6145c4fe459f86ba0d340f58e9a80772b9401d4399974616ec33642ab802e13fa097c30d05560dba01dd57b09ba25cc0a286630ace0c8c2d693250fa61cd49188e43246a09bc19e834306623ba401d904d09a204bc2e085bb158d00ee88d83990b86167c01d8097014205ec0be837b222a36d410852358b4a168c2a1929b28d548c64b9923109ba41041968663255d48c633185ad1de2168c1a98135108925ce2d6835d09c60ef44b992310cc6410419e92aea463198c2d28ef122360e642e1929b0696025c311952d25a148b62dd8a94a43f406c08092df21be28fa4b9c20f1eea35b42de85c112e5176e2ed87dc98bf3a8c2f58c5e972329a42de8b90a43b29dc3d752138c9e14348a1520b8c0e0f5c2d2520588e6170a40cc8191cb90b0e2f982c283db3b8c1bd81ed2403005c28051f987463d4a8f8cf6f06a547ae1368294a0eb064c83a51d989622ee41d683a3004642e42a08d52a3af04dc05251b38a1e1fea8d8cf4f146533166628bc52582290a8d7d1f718e146b60c0937ca34f14346c28b2291b71edc729471f8f8e43543e487a90e1a06548be8509264e36d4320841529624c3c90e90d701ee16cc9f187dc8d5f1284a7691fa8cbf45245f4865f142a1efc2878c768cbf45246108be919062e5c32f8c6d0d5e17bc2f485f118ca322459591a518fa12c438f842b266e080ca96847511b625e28d2d45f100345643f546af8c8e200232fc647100217bc2f485f118ca32245958075234a31f4215917b190e197c24e849f0d5e4cda8d2d2010a1a06049168c789003196c4008c76a303143418086550c8a517c41394ad0fd6154ca5251758866179a8a4d149272a45d25d1c50d174545d67a78c16a2b31c8486346af8a121aba8a6c075038d45267a78bde8e3f31e438f85090302341247ac2df048112ce259807511e911e6305942f08f24b5a784cf0925ad0abe9d882aea273408c1a951298c8e4f42891d2d9171931fe2db8c7ea24313947ba511f9eee132a88bc0f50045441e04a91068fab06bc3ea48f5904a132c25a88f481130e2c04448f591ea0722871d0e314d112ce26584b3076d444e1188bfea21f4ebc9f18231221303dc5ff50e3847e295286ec203288619825ffd35d17fe39527b8cf6f1ee139ce31e86411ce5436e15a8a548123076406a8090a1af0794a5943cf8ca619a2007c00f079d16ce00785b29b2f003c6cb4edd801e3b7201fc00f007d005e00780169ea7003c7a94f47801e3d1a458c00f11613d960078f648c0b003c30248e9801e23a2339c00f0ce50f2e00783ca8b3b003c2ce4845801e211222ec00f08b9) (ReplayFast.packedGroup 6 0x2b1624c840307fe3894a7044c38c9e19ac3e487650b5a03dc0b5816709861f5c82a848715891bce66085eb1919068e2d6803b001e19cc1d7818f09763d1c0488135003e15946a68637086e4eec1a993a103461cac24c82fb0c45068e2d685650c7a3d1c37981a301e91bce2d68d4d1e8e007c1f088c102d6059c8e88854873f03048e64091801e00ec25d8f47026a16b446083af031e19cc1cf80910c9e163c31c823120620a7c88a80f701ea1bcc84381971d760d22818c64f0b5a00ec460903101ee19ac3e487c70eca43542619135a3ee4152899c29904e540c676686f3220e40c288ac66b0f921d9426194531f0643863ee85eb17314366a78872a834707940d1918509fd2ece1e084c3227a03dc8438bb3258228c225dc03b001e0ebc0c785ad2a22193c33587c90eca4fcc57a94970eb222d425d85b71361415665c85b715752bb65cd85f315d940c6766951706913e6e99784be873f16b41cf8135215d3d1608594e08eeb198c304826f0b45174e1fa801328a9063e01d800f12020ebc2d686730cc614e40c788c1007e50a41d8851908d23d141d290b9093a09542fa8d2b077e127499287c90eca0f1465a94532152174c3ba8cba831f063c01d4d17a64a514c3e48d17292d3d16007803b076214e433185ad0ce60fc4a2a8d2b04da17d401f92a9093a095699282550f92345c65a4f1d8bd61f72760c2011fe928461009186939717cc57344bb939617cc50f41db898a190a007c1db001e00ec00c864f0cd612ec3e8878b1d5e16dc639889714213abe4d68897154112ee32785c10b6a12ec5628ac89d3f4cd43454e3fa99e46226e9cd090c451bce1398013220e05d225dc5c10b6a122c55a439f8c7e1bca0edc1db073e003c01d801906ba00ec1d984ba98d3366c749814d1ee91bce31b80908dd70d7425dc20f02363a4c7ba859b0b6e35b21cfc4e503b700ec1d984dd001e00642d6839f0de6076c87f80571bc202f48828095012e12ec31185f50c1a116412a842b1745076e01d83a90b5a1bac0ed44bb8b8216d453a89b71d3e2afa0edc03b0032003c1d9839f18d21bcc1d490a709ba16b40bb91072752076c31c835303be33aca1381151e99076e1cf803b0032003c1d98c690de613740bb93250f8e43541d490a70b5a4894460802301ea12ec0ed8887053e068a379cec10de531a61cf803b0752429c1d984dd001e00642d68565101a353431e81350de603d425d817721fe015c06391cc897716b488381db1c4a509c25d46f3a64a1f243b2919909ba193c2d680f702ce3a3c3798d1509862a7c2db8c688de74c943e48765090e114428284c3196a450a1cfc03b0752003c1d984dd003216b41cf86eb826a38d4011439fa14e1bac1a783b30b5a1bcc4608dd302fa0e7c02b91050026188c04a8093069250b414f837a9ba716b488382730692077ca8b8211022a0a7c17d91cc8dd716b42b2880d0c7a18dc09a86ea869f05ec6f0817881230d3c048834c912f143c57c44bba39a045624b84910149024644b9544801f00ec2d686630a7234bc01d8019250212ec00784e50cc60c8c2d688ed076a4d1489d8059071e0454a2a8d2b255217d41968341209a415c6cd8e931dd209541f48090801f14e433185ad001e34be1d5939b04da385a007c5390cc616b49e283b5268a13741c7945500264aa4888800f065a05ea25dc03b250214e433180190b5a0ecc1d484dd2736429c1368013007e008c28c9521255212ec0798e3f041e34bc7ca8eaf1e8a35b40d585c11ba538fe331803b0766137494085ad0a720ea49cd801304da008ca90801929c238fc74dc0970142084271fc03b25020ea433185ad0a724e6c13690a707661374009803f225634ac2fa8e3f1a2a2e8c12a4e3f807616b41d4912b0c2a34aa6b7c721254932a607b8818823b127c287919126a64d5c07b811d291d31fe6e48ee0970b0e8c855409d8c9e027256bc5ef0f5d297600b8506948717c43e047fb8aa655722a1c5b7148608042a147a38c8a1ebc8b791330fd6121c17587a28a87150c3fd8a5c8b2b17ac9f9403b8c9e00ec2fa90d8807716b401d8594926316bc2de803112612a968a185438a86143c52e45438a1e150a124c021049100ee327803b08f212542438a6f154a2ace2d785bd0bde2ad2552cac514b929be53792d914b929be96c854294bb2b1c2db8cd88d37341423d81ee8b2f32a42db8ab28a8716bc6b7447995ae38fc56b8c7f15490e7e5c2817c868748b4545420782ea05e426d805683df12c447f413994ba29c208fc4b10c85014e0bb833302fd00ee01d811f00a62b9426d86630b5a0e6445485a107aa385a029cae52af600ec1ae811f0cc616b402980a30142124c1eb847903de4dd4345837b069a3dbc68283ad040d014e32785ad073e04e401d811f06ba150c1a1826f1ad2077c0f283ff1a0a014c133899120c9150e33185ad11ca168c2d28ef10a8a0d3c7b781e907de188c90b8f9d226d04e601d811f0c9e0d7433186450b5a1a6c1368a6f0c46165c9ba85a1069a15042a1866b075a1f2490e8f9d0272008a2cbc03b023e16b41ae869b04da0f542cb8e179eee42e2537c5ad06ba047c33184871c2e4dd41a68f6f1a0a29ba70bc03b06ba0fdc820469b8cc61a6a08fd57b023d35a624984990149047e08f88708b2b3b54311411f8076165408f826d04de))) (q (ReplayFast.packedGroup 6 0x1f72007c8350c9e27940074ac5833a44da2cac19d29d1003ea2985950b6e003c55b85f314c1279e4f385eb13e516562ca800f195d20d601d883507622794562483593ca20d4562ca7728a52ad6311919f0b49279600285ad00760ebc24a89e494ff16941f7862293cb26dc4d49452936f43343e9873528ee40b24d4c9a9160a17a458349a98bda17c46084939a9de2cfc2f68cc6906b4a041188ac48e0b17b455b4689840248522cac5f30bd62d7a1a1c191183a07240e280f500de50c47e0403b8686376c2ca8705068624e41d9803b106a17ac344483586862aa42db8c848d13464c34445958e0a0d0c23c83b30b6a17040028add150e2ad432a8594801f1914335800f0f911c164d4883506861c1241ac8351353006449cc34308f120d61a18ddb06863e5c1a180050b8216d454386550cd61f243868fa5136d1e8e590823715411c166ed8f9725823772344c00514fa16dc5f243438e0a24e43d18835068616b446083ab00350d0e1a180050f4624e45c889e5135208c4358868893cb0d0c62f9452935316b472a80750c2e188416f824108b120d61a1800522911e8e3d1800506861c1429c85ad0aca0ecc11889a917ce2f6c41a8bde93531ac43ee8b890bd6448a3d1c5ad000a1c141a187a30caa4fcc33587c721aa46bc2f485530d621f723d1d14917c62f9c4f285e904021e8c284850d201e2f8249cc3430e0a24e41d992810462006453f8a0f135129fe002864515f627949d58bda94cf07bc4124a0f941e2c742f58b28941f17b42f98c62935319143388715275e448a49cc343127200148a481510c8a26a42de935b135926a69ad8a0e8d1300145f185bd0d1124e67758b250bda3202350d3cb1d0d0d0e1a185c10e0a00142d686a100324a0446083ab06ae29fc42b89a9000a0a840118f7704623d4c49c930f033a19ac3e487c70e1a43545b385f524d652fc9d78a6696cf16b416282df0c464a6c2d24a7f8d4216b438283b31a064a024d4cd6d09ca083c7ba48478596374a350c5670d411bae8138d9907d2412a350c5bb0dd50d0e00283430e0a0a84940823107661a841a18705076600642e080050c8a211a49cc1971a35211e52889a9182a29fa350c84727e50d0e49c81510b7617041a186a0927316ec002893916ce3bd44e44b67800a16ec49c8b67176625a47794bb38caa1ac415b93f296cf00142dd89390caa235a49ccb0528b230421a1d0cd22aa0d0a382c705250208c45b3800517664c942e087c90e1a24e25b3c705250208c400c800517ba170432793251f361f24319870d06362d9c77a89d297bb001432793251f361f24319870d0636269c77a8a6493d327a444b8bf6976729b43588a80958b2b143198d16958b514c99294a715e924e65ee93af1715211e3588af48e3f005c0cc85048e0b001415087050e3e19ac3e390d5235d1c7e38285670dd71a842e086ea8e0b16f42dd8a9f000a16ec2de8a7d22920a8433587c90f8e1c3486a870522fa1c7c5d147058b76001445a8c668687431c1a146eba64a1f1c86a917d205a11bc3e987350e2e1f243868a73108e4ebc9a48e871de60e040e88e8a8d43001454285c117c51a4638691948d13001453e85bb1509130e29c85ad1a5d076e2b081da897701cc22c434d81de0d321a0d0ad03950bde29c9455071e4e6a056c3ab015909563488d5a834704d40859074831f2b7455a8ad1236a2afa07fc32d068205ea056c5391c2d024626e817a80772a742db8c60801f1ebc9b485ed1665003672881b11f290016007803b0762130c0d180910352063c01d85ad06460034270835d244a0acc460829f22664e2c9138fe9203a38dc14182d1015a1a8417b800525861c12006c18f0986068c1188091035200ec00783af0b5a13841ae80ff02a23d1c460801f01a6354c0c88c1d1d3e146479a82e106e6415c832922703ae35a471b800d20b903fe07f8f47003e354c12a40ff8976514c57a94970ed203fc02289388987003c01d83b10346024401d800f0b5a130c344829f2a211a262d692251e8e4e2c9138299038635a4311860301a1130e0d182310122063c01d800f075e130c7a3801f1aa6042c12a8191244e072212ac6890c9e0952344d4bf1c85095633587c90eca1c343b4831b0c6612fca6b82548987193c0a893f315ea1da40228a530b6e2c5a25dc64f28a63e0c57a41a38122063c01d800f075e16b433985651a9a0ec41d2863d0c6e12ec6a98519034637541ae84e101c63a4c69a9064834700ec007818f012216b41d8864f075e12ec2b2853f0c6e18f43398135021603d40c581910986068c051827306f60d4a0d1c5ad0d12188c7ce81a28d133a0493c8352898719ac3e8878b090e0ffc2018d0f1e890246007803b076202440c784e10dd512ee45f8fd08123003c01d83b10121068eab6868906a502460c780910c9e08c46468f4f20a9024604880a1014600ec00783af031e16b43398565117e18dc8578273026a0d4c1bd864f0cd61f243e3876521aa2ecc89a40918076003c0c785ad0ce612ec7a381350122068c9dd84c32062421c14f8ac5093a18e4079825506a634a42fa90d8958b04d42d680f5032e2b147ce92550c4540c60d18231031e16b4327866b0fa21e2c6469055163e143c2fa8527090e4e2c3114c8d8cd61f4c39a87c90eca1c347cd913d0c660c6c4ecd16d13b1) (q (ReplayFast.packedGroup 6 0x2b9643c912095bb083c1ad91210caa199c18087c70e2e457c7604ab3841e0d6c6b69120952b003c54a8124954b2bd43634a958b9a0d6c8338a7f8762138252bc5eb14ad29be2e684e491530494007884b06b600642e6818e8d9b4a0415985cd0d9a230413a46cd8a960f8c2e690671f7e3fb495083ff0cc3367c01e9060864b3d74a964125931204947b38ef2824b262400786550cce1f1c86a8125029f47dc5da41259312003c537800f0caa199c3e4870d275e1f4c39a87d10d9a1f1c38b872102a222a419281250cc2080c0a78e83152929be32a86670f921c343e987350f8e43548878c991c81267e0078db69313003c32a93829237461c59b44d99426246c83c8a20864b431c4b64215893e195429b8215079215fc19284d892c719143e048a9a18e30fa43cc2011d3921c62f687ae90af17ac4e0480d808a2c623f1ca45133e4f943ee45b18c964da223cc4790b61135632c84d48f1316ec3c4468381621a0a3a6c3a910191bb62a288a883cb079475d46a9819a355234dc01f1aa5182602f8d3080a3191402844a986d236ea19fc33f1b85038607084a88573192c15c45978c8e1f0228ec0332389118e0198ef6870b0b4c37642f987d242c216ac5f129cd0a2e4b18c05040646ca13fcf290bd23d9a0f7c1ef086e02849a8869a8433003c720418f89c2419a097d315246218e41fa85a6817739740f885290a123af2044c5f72059021e165936080db142c6c5405597f22dc496089ee8077194c32a8c00801f015401d83ad00aa00ec1d8800f031e29ba007c05500760ec4962805500da003c42b800506ae00ec2b3808706ee02ec002800f0b5a215c01d805500da021c1bb83571f6a40fc2b39047011216947f0827f287646fc34983f50516364a043c29b010d01b60078857000a0d5c01d856700da0ddc09782190177185c81f82b3202e0b7c84880bb1fc2085c16886a8843340fc2d683e30c462ad482382f905f6483c8cf83d708c602947188fe1039a02bc3a683f51b2504be0978005001e215c036837706ae3ed481f85670c2e0acc80b82df212202ec1448fe1042e165a097c00500da0ddc02a803b06ae3ed41d68005001e16b442b806d06ee0d5c01d903f208e118c31182fb0ace182404480791f3a3f8471881cd05aa09fc10c805d015e1f8a036c12f0c2e015401d83ad0b5a003c0028055025e0be443882fb06ae00ec30480891f3a16944598f5f058e0a6c807851d1eee20d40cb83f71c064af403691bd01ea1324133412f80aa00ec1d892c5001e215c2d6862300aa00ec1d882cd05360eb400283570b5a344403c851d1eee3d0c05f801f062a0e6c1fb90cb025e22b489683851322410a438c6410c76508c77846a9850644ba2cbc2d1225d14761d1802287ef136c8fc84ca810f0e8c00d406d9322062482c8913122a105c48d4055810e00ec02a800f092a0e84a968075087e00141fb800506ee06a415983e306ae40fc71880af00da1aa43b0848f08be40ec1f88adc87ef429434584fb1649063e55985970bd62b642db8cf0810f021c438418b89c24102099c18b026654ba044c00505bd021e30a85ad001e2624460800500763d1c00f8493086e0d5c0438275031e0b141f190ff0a3a0ffc685904d20ae41a47f480891f75063e2d6800f13122304002803b00aa3d1c00f8d53092610dc1ab808704ea126443c8a7f000a0ddc1ab803b0b5a1ba41fb840d1c2645ac0c74a7f803e20d40c88f6503be0b240e348798b5a003c460800504ea015401d8f47003e354c7d5851d07fe063c826856b20d1021e2d688c107c600142b3928107de43fc1ff8df11ec629fc30c80871c26413482b8d9b203a21e47f44a7f800a16b42d291a12081262642b84870c9e2a9242bcae5000a16b416f908b0b49015602a800f007612642d682fb2a990f5620983d50775015602a80050076124c74d80a301420df400283571c863db4292903e8c130b7c905440b83362972138c19b04e2140c32088b284e3066c2824055801e00ec002827108163d1c1ad91bd0236015441a831524de421c2708a5f1322390a02ac5ad001e102c01d8f47003e18241d7843700a9102e138800506b613841078f751ada16f408d89891d2509c600282a1001e00ec2058f4704e2182441a9469000a00ec007866b0f8e43541ab8f47003e0f842d688c104ea33ac33b927f06aa15b42b58fe2906b007c8478297032e0292304c005054216b401d800f0cd61f1c86a835706ee3d1c00f83e1118209d4675867722d617d42848355002e1824311849524ba13fa304cf470b5a230400b801f1f3a0ebc0cc84370a0d09c620592810076003c7a3801f075e10dc00285ad00aa215c13882df15ca29fa138cf9d032e34a202aced50a720154304827114fd102e00282a1106a003c2058b29052e0292594c005054219ac3e390d516524fbc2d68b1d2116188a594c40b028a185c594835f000a0d5c82081e503d2077c7a78f351dd23dd41008dfe9653001401d85ad07e22c7246bc68b0a05102e0028357007616b456e8ceb0bea235c175862305be102a46bc0050542235a592c8b3261d2c7616f85a4906b001433587c721aa1c5c58e85b70b5e20d45424b1d998a16f47ef8a7525822afa56ec0050dd1114e32a845286ab14341aa49e593ca2a542d78a9693cb16f42db8c4e906b43ac2fb856d1d0e) (ReplayFast.packedGroup 6 0x279e4f3856d0ade414a4f3cfe30ad63fba4d4ca63163e296a4c4d04d298e366a49dcfe307ce3f9a491c923290e35d41408fb092473f746c08fa6923735d47e683e71f8d1f8e00790668f4b0b14a4946eb804e009400046e78dd6367c83083e720a11b364cb81fb14711b1e3cc86668d433174a338ca2839712c44c683910a090226984902923f501560448055017627cc092c201001e505205dc05501123014329800f0cce1f4405d873b17f902ee02a8089180a02ec5f38653001e199c3e481250222072c5f986a1160e35044258c108d43194c007935d03e237f20e5c653001e037e33387d10f16251205dc08900aa02ec5fe83b1075a30447a08bf28177194c0078efe80ab072c02a80bb0112003c90187c90eca037c5b5913d16d9037e10280df17ee4b044f540df840a480c3e8878b0f921d9489e89e880ab072c05d8089001e191490187c90fa61c343d787350bd226a45b8805517f2037c80d863301ee444c18d41cb81760ecc05d8089024a003c72085e91352300490187d10f16072c44b89ee839701d408881cb03e24d3205dc00f011202ec72085eb17d652d45f640bb801e022405d884b1c82480c77e89e68177022405d800f0fc502ee2f485eb17dd022605d80890d421f7205dc08901761b1c3ee8655001e199c3e4870d275e05443e8878b0d9a1b9c8ca82b71e0626e2373c9cd258208045a183b30762246c50746c7811202ec3ee86a1001e195443681510dce29145ad8f03056e1b1a373c00f23463bd44e646a18caa003c33387c90e1a1c843e387171245165e33387cb0b2d02ee32a800f0cce1f4c39a916d011202ec35086e7076628b400786550cce1f243b2940c8dcf022405d87dd0dce19540078efd0ccd1b9e00786550cce1f243868a45121a26e2350c00f01121f7443682310caa199c3e4870d0d421b9c3d28fa51e0622fc94082eb06ae2b0413a8ff91b0e1734a0c82cc8f4b022405d8655001e199c3e486e70eca503451646e78d42022405d83b10caa003c33387c90e1a1f749f187d10f161c8449d8a21193a08043d286e715f124ee77a800f0fba21b411886550cce1f443c587c70e2e28dc50993932502142428589b9149228fc802900f14051b9e6d68509185a403c65246a1817602243508655001e199c3e9873522da288205dc0890caa003c33387c90fa61c3439a80bb221e1f7205dc0890dce195400786670f921c3449d87d10f161d9439090c7295244f462180bb19a91b9e32a800f0cce1f1c86a80890dce212c8fb8cba8dcf022432a800f0cce1f1c86a86a123ee3272350c0890caa003c33387c721aa39042f791f719b51986104917281a335a4068438d9e8e0062145c5eb185108562f58b0c811308544c4828b0dce195400786670f921d941c683af09ba0d5c83385c723324134330913d011119865d38b8b07922eb21c6c86d04624a041d784dd06ae4664826838d072b1954350438d8caa199c3e48765071a4b0489e8a3504b226c21c6cef50437289451583c91411085614586e7001e086c1ca838d09ba0d5c83385c71c9208521cac00f15490e3637385cd0436003c15988c106ae419c1c6839507fe0fc47348ab4872b0d5c13a86c70bd629ac7078ba0871b17341f1854b25023efc13a83ff080e19847f6421b93120a2c3738655001e199c3e4876510da450411885ed0bd64a0445f821b09ba0d5c13a8fe9071a4b0489e8a18871b324412c8aac8437003c4368231117e4a0432a86670f921c349f1802f0a9617342c78531072a360c06d821b24ba26da10ac6550cce1f1c3b787cf0f3a2e645cd8b89042a2e82121d41922060b3210dc23106ae09d4833905b1fda101c030838d04364e9c685824293131b9c00780190b9a0d5c83383ff136d0a2e37383b3051502260448bb6851729bc00789891dea0a2c4ea4a6f801e1b9c4c486550cce0ecc3e98735228217ac537916d143129be32a91410bd6003c43682310dce4a041d8898907660c043228a6f1dea281c50f8a1b0a6e382a537c655228217ac2f6800f0dce262433383b30fa21e2c1d5898d03022a548078a6f0a122be44e04a958caa199c3e4872123e645042f58ef513ed29be4c6837f2195262642586e691530a6c7a946e78caa003c33387c721aa26240a78655001e199c3e387170f921c3437388a9158d1b9e32a800f1b99090e3738242931b12c48ff8d04928b143c9c9493b98f61f723f1c2a10cd11b3600786c689b317b42f5893a851717ac3634125824a0a2c09284d912661f7400786550cce1f1c38b87c90e1a22a226cc6cd024a003c32a86670fa21e2c3e4870d0fba4f949d793e3137208f44c687e307660ec426c46cd801e195433387c70e2e1f24390870d024a1f743668923801e22a48638a988d9b054409287dd001e195433387d30e6a1f443c587c90e1a049488793af203208c4491835b0d9a212c63590791925248e092800f0caa199c3e4870d0fa61cd488787c70e2e22a456c809d156d243611e93ae824b003c092803106b62a54486892312c2083c1008a6e924725144914a95824a00c4491800f128a258472085eb040a25724a2ca95128929be7ba8a6f1ef1258e3e58962952b14d42f4823d07d922a632a93af087209ec7434125915204940078a9515652b7688c868a9567083c1ad8ab3046221b45724ab3a502083c1ad8ab315ba)))) (q (q (ReplayFast.packedGroup 6 0x345c327866707620a6c01189d91c821f443c585eb139a4e1451b8a1118e9273651f924b15f127165308a1901122e6a382c70518c525163e987350f921c843868a49011231523a0ca370112298218bcd1701be0a4c1d8864f0cce1f3c3ce87c90fa61cd43e8878b0c8a27347208317128a1d0459b8689144125164a289c493b306740e547418bda2cbca338b348e0b32bc6528ec31939037e14983b101be0d7459140df9a2e0a4c1d8803d0756429c382829f0c9e199c3e487210fa21e2c3a089d9053a3ddc0118f5324ae060498489f50cce1f443c580df0a1e2be44fb49f5912e27d24ecd2a513f630945088c168e83193c33387d30e6a1f1c86a91f713b11c161498d17144a39041d8864f0e0a17cc3a086670fa21e2c54b91e3151a299c4fb474195da425c61247058c9e199c3e7874915621c1484b8b0b2a6a2c5a382c7050e8242fc5744ab195da425c5884a25944a345c7204a25807a0a4c5128ab0938b17cc5908a1113892ac61d88ab11647139402c820f1ad92ac61d590a7154a007425a810d026a4eec07a936306912a961538022944b0d7401e82930756429c3278d170cce1f443c587c90ef20ec41538f7700463d4c7b4813501ea06045128aa524322cc45588a6714352a963e787490f921de42f99219164642fc5a94a25944a17cc5578a1914cf0bc47814a25938a1d4457c4915991617ac65d42938c9e345c33387d10f161f243228915052619a45128a670bd6225c50b4a67912e28b2512cc8b26d232ea149c9150c9e345c33387c721aa0a4c14f91f70fa61cd43e487210e1a289248ac64f1a2e199c3e487650e420a4c48a8669227a299a54bc89713a9299e53385eb17364b0450c4a678fba1d1451b49159a2e0a7c25f913d0c660d8448a4a61984a17ac6214a57987217ac6114a25974e28940448c30922b27ec3a28b7c87bf0f7c48a4a0fa7760d4a149cd1724061f243e987650e6a3904149916d198d1c76051871c8f431e846708d7083df299c412839103dd0abea908118855b198c40482ad21da0abc0518e72939b283c72043e78a324194826905d1b360f9c5d149cb854e42ca406c3a518390d0e2fb919a817742948558f77004613241a1403d807a203405d49b3854e006a42bca91151a2a2c85f8a96901b14ec69a803c8f3314ec69a475984b238523a2c10127b24024333474195e617cc5d0470593962e22374d2030f321d022c3c8571399100606382cc862f0c5c52b8a60862f1bd4382422d89064ce201ec0551a9a08b401e835707660a7c1bb8316807b0154116829f06ee353401e8357062f35d4820403d807a0154116829f1a9a14ec1d584b106ae4a04332811f0dd21324614831701da03c46828ab51b9207841034317853a008a01ec055045a0a7c01e8d4d0a7610049e2913b062e343c69885871eba4ce2200c055075608b46a6860f0c3a4ce41668435012e01e201ec2b31a9a152c1f18405080210241ab82df1f763fa482e803d1b35167e0f380a4845b4a0402a8d4d0a7608b42cf860f2029167e02a8d4d045a0ecc16f83571a2e480c3e487c70eca43542cf87451f763fa4406827b220640723a2cd4d0766173426e459f8b3e1d145408aa522f91d161e0875914e1167e4d983c1135d0a4e149913d0b3e26c2149ca590be62ab2116c22d00aa35342e6913b117e3d74a61414382fe05ec0ee8142845b01541d58d7d0962353403e82df06ae17346aa863b214a0ddc37484c90c3a43d41168095013e441c14980571ad6382407681751b0e1d144834d6d9eea20346b64d7d80aa0eac29d8d550c8218ec8528dcf086a028c87a4d5580aa14ec6aa82a71eee54226aac05506ae14ec6aa86e89aeb101426e4d55898a54226a9d13906dd34d62c780189a63199460a4d2fa2da284a68dc4510c224ce2406cd9b1f7609f49dd8fe8842b17bc2f88afc808b203402282149a2f16b46a6800e9a2318048bd82df2202169209ec13d23ca099a687c53b1829340e857803e99ff028421b4cf1933a105c4c24ce18f4235f413d8d8899b715047844cc79782456c4e14cc58b96188a415d2ed1055312612c8c489947328c51284a7144d328e250849f146132661008f3680cb2d3c0328c9e992705c40b98a08833f02840cf4c8f8a1643ca646c3c912f13216175922899033b8ca8b81c698f718e4170874698d732f466683c918d9319e323927498c308044ff4c5d8a8e0eda616c48b0a5d30a6a798824982b48dc67f47479dc61d1c2804c119d7e45d40114c058be227025fec4ed2182128465b4bf78bde19c25f9d2e70bee37cc3f5481ba5da206a5f5c50d0f7d2f9e323922a97c73224632841718f92f761c191590e5d2f6e28485f51c192ece982927d0bcd2e66100891c972317cc50e4b5ba60a2b640108b5a971706642804b67a11231fa5afc195096e10cc2824b5b8a8e2b02596cdbf07d6522c6d84b29965217bc2f88b2c968736ac83f83e720ed2ca659f85f3191d2c962f88e84960f143c6704ae5a0f6369c1f390728e4b191c3924ad987b650d498280a3045d2b06a9c85e685273d74a9c8292957b143c6714ab38a322aca55ad4510a012ace78c9064954b143455e4a9580ca551a537cf9307ce3e1a52dd28f1a2928267558d2293e7363481983e7205523d630088f522f522ee30088ba93d326444f4493b927635ea4f4c5192169) (q (ReplayFast.packedGroup 6 0x54b42128f9d06ee01d41d683250386062a09cd2c51ca901c602a854b00e2125409c85ad11ea11e209cc1ab00aa01c424a849712e6231c24387f50c42185416b835b00b6367c810835b0a96093c7df8287242604e216bc8c7092243ec16b497380e212548a485bb0fea0ddc498c35720891fd603884950a96015430885cf0a8245ec80a90fa85af179c40790ad137a3afa038c05512e616b40d5807105ae1804407874b0c4646dc1be86c885af16f42d785ad136d01c602a85ad0b7a16bc0d58071126215043008623202a46dc16b922122a61fd40e3407180aa16b403889b7936e2a1a038c5410c0245ec3119015084a46dc7db9579003a01c24b9c9730356015446389ed295925ce2a58a2b229201541ab8a0d055210ac22c917b2832173c4b94a0d86ae2832515c35706ee41141bb8405208128361bb8519208627b6a5f91a30ea1050e1ab814293a718f475f81932681231e9a1863d118d272ea6d88dc937f17d458f49bd8322042c0e2497395b21b9a463c42b202a38cc13886b290df422422c486b8042092a3fdd1fb0f624c22364c2a71839153e8d18b0e85cb060c86f4215a33a2f6ca5641fd9c4e15dc72241f3a0ee15dc7fb41ab85ca06ac2d68055042a1fec300854122f60a7c80a81f3092a188c17581fd0a9e52fca3a41fd83fa1b243ec8b0319322c023ecc6470be208fc87246c98fb217c44df41f380aa08542a09015035616bc2dd85ad0ba2090412888c70caa07cc435830104021b22435d181141907ce57389d310d621bc2f881f2918f191c57d8be10be252ea3fdc2e5035616f42d78055042a231c4b98a87137a1fec8c08a3c937b277c5f58bbe92e71254215829f07423b847a189ca918f06ac17285af0b7601545c98be5053e231c593454f9fb6154c9d942e58356153c4de82e50ff70c0410087fb25fd0b9617281aa8a9f26f40d582e50b76452402a82150b5e16b424a854f13da180431182eb200625cca3a49ed947a4694500454f8b5e10ac8bd83ad1456153c51a42e5842a16bc2dd914913da16b402a8495146610ac17286010c460a84175922285cb2f5c1728c0a946716f42d7805522f62a1a4f6c05513e218042a09015228e27b24dec215035607f497c80550b7645244de85af0b5a125451986010c4652fc175947494672efc1728b82937b16bc215917b075a2eb445a8bb6835706ac93994ad1e9e143451841ab80aa08540d58a45295a18f499641ab842a06ac32786670f92350451986670fa21e2c54b927313792a5e4df8b0314f7143457c4a3380aa12c47309336835728cc32786670fa61cd43e8878b0f921de43b2821514f62a5c0d5916d137b271c8c089bc952f125402a842b07423b840498f43139639847804a338c9e199c3e987350f921d9453d8a33152e45b44e14a97878249cc4e34a33842a01542a583b90a8e12dc5194a7b8be2390225dc11509752916519829d002d0c5e8cd831727f906ae4df8aff1606458486f81ab10c528ce80a93370bea54da470c8e1000a1d0454b803b24e62872470c03b0e822a5c50e8ef517dd00ee470803b25b123863a08a97007619149ad8a32807717cc2f5803b0e822a5c470829f024a2912470ca970e8229ec4708b4880771d0454b803b000a480c3e390d513fe2c8c5858c61236630fa4ffd1f7146500ee02a85f3152e1d0401d829f160a29ea01dc741152e00ec94889fe96473d3c5da4b119e9e30024ffc9ef272a27fa585c7c90fa61c34390873501112c1677a8b048baf145c2eb4a979616085458880050bd22a5c9398a20952f2c8c2f882151622001414f8a97040246cc5974b239622085400292031dfa2c8a54bca9713a92c8e4fb909713a92c5e2f78e4095db150485c49eb8bde24360028e40842b27ac58885bd00aa480c72087c9042a1c343908aed121a0a7c8638b7895db27ac02a8b691aae2bb2588c5ef161727ac2de8e4093d727ac7a78aae93d717bc4f5864526b527ae96c89b08fb34b644f541fd93a208048d98b6c83e7191491f90f703e607f43ec91cf05a611bc9ef45978c8a165c31493d095db0a7c5e84ab19e3a2e7a54bd1a3138129ee5c889c894c317c42f78ae89037152c40d42818502298208ec659023904be26d812e89870ec42614a67874e445a070c03501c1174e20485d294c3117c82448498cb221224dac9b503c902361d1808c944b143459849cd86020c0c53d4215939a289410a45d7894e175a524c5ef175528de45985209177446c45d4a258caa4ef24eccb051aee2c524e6c5f1042a17bc4868ae8938b10c434549459f3e2c9473248bf896242e23a0d28100791c16a5f918e81bf3d74155403d8e0a0ec406f87050b221d047a388bf0b9a163c01e8d17128a18dc31f93bb0f0a04d4ab18352928b345c2c7863f0c7a3d1c2e6819111ee1e161ae818e8e831c141d8870501be345c69a8591117e18fc31b87410d36340a3a0d2030f0a0862382c01901bd1a86175825a86870c348f8836e862f17d47e7429386ba419a06fc31701be345c32786670f8e43543e487d30e6a1c843868741052639048fb89c485270a4c1d58d170cce1f1c3b790d50f9e1e741d8829b004627643828343270a1a821a1cc970686326a3a0c0df1a2e193c33382930762273472087d30e6a1f3c3a487c90e421c342f587dd1a5e1d0485f8944939b0a4c1d5831701be) (ReplayFast.packedGroup 6 0x50c21d84351a9a028c04b847d28ca188a16cc3911f5d050e1c880b302863ebc31142ad963617cc6174285848a008a10fc6eb0095050e10f81430f3e0e44142927f05b10a1e5378d66850b4e2c10fc5650722353421b853f028613f43cf8d4d012e4634859807910aa55aa0a1c21f0286159210fc53b1a7107e66c98fe1050a41120a1c391211e4e2a059c7a708e250a40fc82ad0166050c10f8f5d0c7214046a681991ad20a64912421f8f4e054e1108d4c8287353429d8673027f088401f40b38f4e35341c8828707320ab41ff849908060fbc0fc813f2562038c0a9809f0046181410f82fd016504fe6a6853b027e4294111413f8c8603bc0a1813e8447088c3804399855a1e9c1ff8287080635341cc95072ae90e661c8853b2a420b661108022850f0ab424c87a71a9a11c4a1481f90c720b641f7828685b3087c7ae8b8b0fb50ab63d38d4d08e250a40fc853b11da1b348e3849b096234140648225055a087c7ae8e3d01ca03ac6bf83391b210ab615687a71a9a11c4a1488ed096207e46828391225634940c0849b019e032406184bd238e1b341188e351eba38f485980d301ca13949c4814505660b64146cd791412348c146802b255636f216cc2d9000a480c3e487cf0e421d241b2885685b329e48f48a9a855b1e9c1c884710a763534a1488ed096207e4682822522560a1e69286648167410c6c9903b202e3f84822846b01650896321822501e23d720fcc1f9211109b6058804e83f3024c0f081eb15de533c20183ff0c42185404f8e3520820d5c695827306463bba0d3cfb91b323f9c825906304fa428a09ec03900c2119439e412f83f200b2046c14503f63fd2040c54b010216b400780050b761504300808d11ca1684113812f00e211a2097c11f025e197c1b48ec8825f0fc45c2408d8102003c30080050c9a02340878071025e304414e8ec527e504be040800f0b5a00140388d10811b020400785ad000a45ec2dd8391011a26cc8a483ad1a21023631c84cb0c0245ec2188f3b1639020621480550cc610a402a82ad011a02042588263034e2092040c54b085201541568081027a04bc14d82871eee40943fa41a78d3612c45dc80df108a3d743598d8f1d4a16aa097c42900aa0204156808d027a152c09784db04da40940d381c503e21f82136c08108520ab404680550a32435c09b952f030239042f485ef0af24bec64e412f87ee12cc1cc85cb170a1bb43ba826d0c0e04bc05290ad2a6504f62a584968103131c1ae808d055a10a402a8f71027a2ee426584e50b960e8c05d8080827b190425884b5098a26f416c906704da09dca7c85cb048604f2263c4290a960ab424bca771c810236088810f0852015426387f506ba2ee404084c708520154088854b055a0d745dc808d0992172c30d83b7071e262462f8596810301540408496811b04440468058855b10a415684b100aa1984156842900aa24dc31f884511d2230c8ec84e4855b0ab429888e9183a3adc11890e7240530762148c1d0be2502a60ed2e31c0e156495c87dc855b0ab41d390b900e119861d390b8855b10a4320866100e23ddc1368c1d075a0ab260ed40f24990ab6a968151055919863208495240a3ddc0388f6b04da184414a442988520a9c2a08c290cc60c347bb8642885330a48bd83910852198c2a08661214e047c60646618cc6318433044298c0245ec2148c5518c2371c57685cb183931862a0829d1c2d31568bd84290a8218043768e16985330a430088f505be01c42d28d110f8a0d6c61cc3f120cd30a62e5854b00e2332c8bd4c1d8c72336a606c5cb08d2198c6884c0199da303412c8ad497df00641274beb8b8e23d25f2c63106c120f6118911c85f3192c41e42d18f921f1c3bc90d5062d02ce05982d105f10046360873909a211ac0088d1e93230fac1f28da28efb1df41b74401a40e100402d46cd812a4ada1f3cd29242d04f628c906507ce2644a67813c88b71394107845b1eea31a45cc445b89ca1b3422d83dd20991b36272820f1eea1b341018c8d1d8100f61d9803c97c3476c4a149bd8c7226f25edc0052339175e56f8ae10a6e175a5e8ca1516560b0e17882c29757198c2e48ddf0ba63d1430246b381be549c3594b9f9f320b325c9c8c100451fde3fb8f069723218c8b891608fdf143c3f7434d869a190a2ebcacd15722b542eb8ae0971317dc3ee4b698cc6171c9408d4305ed1fbe32c87ee966f045422c47efa5ce1fbca334b2d8be6122c3cd4b25965a3dfa587c3b30e812c1629d901496070ea48534afb847a2b7a515c5ad08f2198c515917a95af191c56b42e58a1a0b940c1851e95cf29340808cce952f33340808a4a948b04045614a3d968a04044e74a33aa5a10548054a2ba236512249bc4b1177226da40fc23d103d1096212891f047a24da506d3a5087527b64188676937b18f43208fb2936f0e9c85548358e5620d24b9d337202a4d046e481e71b2d24c62588ab4918704d483a4425847e5352117c425045d22ee46381508feb0c344614661917645ea306cf73053a3dda24bd5631d4a0d2a1fbc1110cc10b5e04f80a10c190a1e7bb83f68317064c09cc10b283901c602a8071053e0ddc09c8495229216ec30d8930827306ac02a80710a9604e430e82fb2a5a10a421283570316452402b912b0dcd062e1ab8071035601542a58139053a))) (q (ReplayFast.packedGroup 6 0x387c2b18fa11b0e0b3486d414d828a010c1078f58825f02bc6868068819303247684043808635ec08bc14500d646f2021c04303e23fa40a68e7d0db2038c0a28116819714947f340bd81da0fea053c1d11fc20cfc768406b9b9201ac7f180971e763fa2035c093012a025c0358fe71fd614947ac8f991c3e03146bd802501963f5c7f480bd04923f94053843f025e3fbc1c882d305b238146a88d870ac610141db42d99fae0acc15a8fa11d96341a053c2491fca024c04a809700d63f9c2928f591f32387c02e80c51af600cc0658fd7017a029c15982b51f42262c7f785150709029e0498095012e01ac7f385251eb23e6470f80c51af6118405e80a71a1a1eda124c06b1fce14947ac80cb1fae024c04a80971f32387c0628d7b08c202f41c584430492164c351869f23be1cdc3e6850b083509260358fe7088602f4053809505660ad47d093070ba21072097c43f05b1033e6a88d2c81933dbc79340bd9fd202f404b8f3a817b0f8c0358fe7014e24ec7f180c7017a031401c845f07ca3f5c70f8f591fda017406491e1019e3fbc16986ad039e07447938ded1da1033e0638fd700d63f9c0628f59017a387c064869f1fc21cdc06782491fd604bc7f28d4909d234ea097c12f1fc109260358fe7018a14947ac412f8bc612a41ce85812859033e0358fe7087e110c16c8fe48193033c21f84431fca0e4406483b5099239f2067c8411cfa05a420840c98e9212342b18fa080d701ac30a8fee80d73fa48458fe308da033c7eb82d3019235ec01980c31c3e009402e80cd1eb2029c04983ff0f463844356869723c204bc035851d1e92051436c91ab1cf901ae0128d510ac61d2412482b300d636f421f8e7d09921112097c05d1af600cc35691e1004a3f5c6c38fa1025e14723d1c0cd1eb2074c6e48fea8e930edc9b9843f108239f2399c5cd00311cc63988d728d9b1b3480a829d0c7e18dc867470f8e260722380d203282a1f240f886e38e420d648a646698606480c9f68fff0cd21f4a15dd1fb0e16479c1818e5505d60d9c15d818103e2453236fc00529591b360c984b9268116861228d028a6308c468b44c1853a005c44343879a4e4c2c38542b98572168462b829f0a621b345e68a97149608041c382310e1e0c821c3c5310d9a2f3454b8a4b04020ae466685a118ae0e1c3b6878f22c213042948ced093a14248fe438784021cd43728387190a3e4229bc5e926b514c62988cf30c8e14da298c3b30a6114de67985a118ae0ae436f85e90a6d1b7e366935b149514c63668a4b196214c436f8cf30bde4d6a36fc5310d9a292c1008cb10572168462b829f076233dc64385eb09162c1c8b7468982e2083a15ccbcd16c21b345258689152e1c040dcc2b903721b7c3718e5b22961ccc19082b7070d1c06366820114951a2656f8b610d9a292c3448b61179a08dc17886cd14961cbc37d8a95196235041d98cf28d9b2f343a486cd0e022d84912859119e61f641788ade8e930064679870116c2504c5e647018d9a168414f8c568d9b168462b815119ee1b3465885eb0e02333432483790eee1d2467980191e8e1a6c6dc8cec8e9333dc3668cb10e0233346698afb17991c0667b86cd1962212c6798e750b42315c20a841727a633b2366ccf70b42315c0a8820519e617a45e686b38c9648fc288867103e20bac38a935d1dae3952334c2310e6a4422330c64b0ce21ca495245a1979a4a9439485a08b7707c43fd45a18fe62c1c4f6459780ea165c397870d0e4247ec84f93088b2f0e0c1c081f105d6453472a81811ba115e632494e48a7f08c41154537853e33da298c64b179913f60c090de898f0ebc6e044458ac60ef2179c50f1cf2356a11ac6a5088a119c0308dbd046a0bcc8724287850e131c1f483e51ac1131e7c083eb1ab912ce27485188933139c7494497947a2bda21dd2251a6908ee8a8843b047650e457b446b94fe139221dcadb04762d72214c671264219a21f6c65b064e548c8be424184822e320fdc0fb03f6348215fc2f1057d09061f68c71048231cc2148c17087617dc63a829f164231dc00c8a0b154208dca8682f10f921f4c37d870d0e6a0af419081b1242910ee21d888517be2f6c63b443b8852305c1209095046219d4a1987eb0fe60bac3d4873507061e8c1208c73053e31d429b85d90bd6316c72a8201141510a61209095060610a433a87eb0e420d82214c3ed18e2090463985f718ea14ec11582310aca16b484b8c7687db09046398c770b5e425433387c90f2238bc5504241848217d43008c77001e4672173c663015a0c34963428f8cc614e41d483b32736350c1734241851e45ec88d83ed0b8e090469582de87db10a4147caa118ea2e341478c710a6a17a411e8c77001e0fb2147c43b0cc614e42e392810b42168c118908b04a2188c1758c77001e0a3a21dc05518ed0afe11b82bf24ce3eb2214caa118ee31c42148b21171a355c14f8c16885316f48d18b8c87ef134478543ef816617341f78741172e0fdc61080b30e8217342e38c870032285432b80890fe619dc2848429086b4a9476c8c6c885310a478940898e6a1c543948088885306040c18d0518f90fde05985cd07de1d045cb864b00322854632841507ee4e8c59543f787220a7c74f43ef8ac602ca1cccc7d172e285461082fd830647a20a1ca130bd6281a059c0b30722) (q (ReplayFast.packedGroup 6 0x546bd80270162012c3498011029900567f483ff03e202bc7f280151c3e115c081824081733fa402180af1fca001c73e802d01ae13ac33e84d71af61b4c87e86c502ba3b4468f814c810b001c0c28e7c80873fa47f58d8f0086021406780b91276506470f40cf9fd611d4021806b093602140578fe51b1e3f8c22b8e1f019e4a840ae8014819f35ec053c3e9019d02167f58043000e39f4016806b035e35ec01380b100961a548f0808508ea126c21f845702a9021601680071cfa3fac0d78d7b004e02c4025869d0ec21a5c6c78fe31fce02e470f80a71da2074404240a79fd602e470f8fe7008609046c78fe3015e3f94232838b005a001c73e81af1af6009c058804b0d261ce41e6865d0d3a1d8434b803900c201ac6808085039e029c7938fe101d64d947c583471fde48dc2b88023042e19ec06c80db24e212aa042c0af1fca119401c8061010a3f5c0b2848e835f010c0bcc06b00ad02e60038e7d036200a2021c3e3015e3f946c78fe3071611940038e7d005a01ac1ff8407080a3f9c6bd8fed0172009c02586930e720f3402189e682cb10fc9cc40c982de3ff2057cfe9000e39f401680c91c3e06fc7f181651fce00a405781b1035e3d64793910d1af624ec10f8693039a3b440088178839b03ac1fd416582ca3fa2064c3911fd2001c73e802d00d6115403c81a9008235ec01381d707c60ffc7f380b500961a5435c81cd077612f426d810701aa035c06441cd9fd2075c202806b08aa01ec4608f5d039a3fa40eb8405037e3fb4035845500f211ec23e8feb29b6279c2d28354839b3fa40eb840500d6115403d88c11eba01e41c8942b086e536c0c981cc83af01ac22a807907220ed442589e0808301ac0208fe8839b001c03581c505320f2a0bcc2791fd500a67f4802900d60106203805680533f9c0038e7d005600b46bd80411a6600a4349843f08861b3c7f281bf1fc607347f5879f21763c9c27484d702f23d620e6c02d0a4a00447ac81051da106fe1f8911a80833f9c6bd83e312760fac7f691990b1a160c1c784dd09ca1314020864282cb11440b24179800e39f40d780d70d261b3c0c3806b03ae3fac7f0847b1f81041608281591fd104160ee806b042500560038e7d036200ac0168ed101aa005435d8107097a3fa420684dc82073b4400390fd211605e47f181031e0900d60358034802b00540038e7d00d61a8c420843f080600d657790b71e5500560e880071cfa035401a81b100560184016806b1a023564361912723c21ae44208107020a10fc25e8403076a42dc1c48feb046a00520c2c1a90362342470f416588e201ac10e41559082387a06ec61f1fad021e0ea802d0d821b3c3c691c1030a0b3c191835f06ea3f82034cfef05a63f5a014cd3301524aea003c007039a0ffc7f440079fd2073400383f11fc5001e12481651eb2055476881d102d235ec0198fe7017207341f18d0108be1a0c26884cf1fd610140df8f2700be001c35186d3010a3f5c0148e1f004a06b4034844722164de4879408580d602147f780439f163f82014c24902d235ec01981651eb2055476881d11fce02e40e6868309a23fac20281bf1e4e017c22f83e3000e1cf416780dd1fda133c26983bf008600b4680804f04da1a4c39c86c10fd2021c7d0802903ce3f9422a8391217613dc130941a83cf0e2c84184630ad20c1c3dd86851b522b0a043c2cb010e0ebc683404fa41e342a003cfed077e35ec01691df0d2e34cc025804f1c3e001c7098d0b0f72279c16e920e837f35ec0e683e3005a1e7c0f38fe504d21a5c699804f1c3e384c68581bf241909a6035875f027a0b3c05284831fde48bc169843f08863f5c9cc8e1e8493010c270420d8402244202dc16900b5073602192d2838312043114141930226142d78982822f1d6c69940cf8c363fb2021c4c91fd100b67f480431eb20514016820e809b18447f7402d828206a40268e1f022e35ec01280a9006601740168fe700863d640a280cf0c22187c7f78fd705a60704033869f23ca1aa40e68e7b1fd5070615982b517de3e82067c02d1fce045c6bd8fed019e06ee1f4814da1163f8a067c1410352010c7ac802d1fce0134067814d07b22eba0a6cfed022e010c7ac81450b4a279c5538e13279a3f82067c04d1c3e045c6bd8025015200b47f380431eb2186423b8fd7238e033c21f92ba828300b41ff8fe6809b010c7ac804d038239f40a08d7b02923b447f4802d1a7e3f9a0a0c02d1fce0514a1b840d1fd101360218f59028a01ac10691c91af6010c7ac814503ba3b440a492cb1cf900b60218f59028a083c01680431eb2051403581c11cfa01346bd81491fe63b42026d1c9005b010c7ac802d03be3f82016c02d00861bdc7ac402d9fd201ac0a291bd1af6121c0218f5903763b440ee802d07c60fac49d8fed071e02f41ee8141137a4492016c14d0352387c0358145237a35ec0128fd704923e846c3802d24360132124c14d0352387c0358145237a35ec0128fd7015e0924067869523c209a403342498ac64b120ddc14d0352387c0358145237a35ec0128fd7015e010c7ac81491cfa06ec79381d504923fb470983eb009a1a548f0802d00ce3e84134c2b3244909262648e1f1af60094243840504d23f8c49d845f04920ef421f812e84d335ec0198fd700ba09a44a88fef1f42361c80842499fae) (ReplayFast.packedGroup 6 0x6be4a68959116a253a0c2c959014f06bc05394ad2a52061490194ad0bea1f242848e0d15ae252a0d7c959133e1f72053c5ad0b5e029c4aa4185a33a25620bccf150fb9059657b8b45092e15e20acc4b12689055e3958054829b04042bc413d99e2268a096c30d1aa5045e5fd8abf175a46545a041058f660902081ca0120de277a06cc5f30f81021e4dd80870f4103060c1838680e703041d3807309620ecc1d68157214a22ec807811711662d9a060c07311760304215810304e20a9408a8c7e818304b4082813d00420ee424a80c10a8a045c03988bb02990306096813d00420ee408280c101b1053622c839f1dc103061df8117092a01cc45d84591dc2030404b862324aa089c2d38dc9263104f6039813d1eba037c138807311762d9a09ec01d0b2904b608280731dca0ebc1d490a5025a1674562874c825b01cc912412b93ce222a082c13d0c3604ac22c8073117647b4307861d0b5a03641df810502060aac27f849d0c7218f46ba8227044216ac0ac83af00a204b40a682b882b3248c0aa864f0cce1f243b29081097e143c55d415585722b341e48aaa829b01447698379245643547448cf4827b01cc30d88bb02563b8404b82710a4201cc45d812b217a140a096c64f0cce1f243b287af097e24e2095c42b022f045c34540d98256040c345812b24fe037c18980d90c3601cc45d850309fe3b8431c80971aea04b41b59072825b0fcc2e1412b81b20416039811704e2186c45d84f11dc1036603988bb01b247b487f84590856041434540d980e60364082c8bb1b9201dc08281178856108c21384fb28d2423a082c27110dd0366039810310120362081c42b054e0aaa06cc0d900e622ec12781050c7218f40818495002e0a9c34584591dc21a1c04b86230b5217d492a89a90b4e3cec08b800f1c823f4c15b9038822f2b6c4dd8a791e3e2b0a081cc6f2332040a082d33723f9040e12784dd1f8e413484e823b000a0d5a06cd27f00e648943a640d795c62994528823f1509013e212804e819f0d14114407381b2033c081819d00ea035c27c827100e60a7c14d829700860db41638d97004604541d483a1074e137441c862326d6173a081c5050536005a06cc0d9084e037614d802281b3035c2138423003a51a485940d7853e1a2c6da850309fe12dc85e90ca819f09c422c82970229032e3758bc681932d0c4c8907107d2369205ec3af0e8102e61428740816b128416840a984b20042053c60122f6029c11080a91eba091c14f8299058a188c22890fb015f02cc25c87468153029c913835d1242254c12785bd053e0a64a0a887919024112053c35d1242193c30088052502254c2de866720da3efc3e487c70fa6109439090d50e6a0a7c14c894706ca463c1c0838306c20c2c8639045039e11bc17a82d306f61f940f48eec81331b2c424408794720f2450a408580ea1c3a03fc6510d8e15f2035cd951b4101a62fa931080cf003c1e7404f9282254c11b892e809b05449ad89ba809742e4a11404180aa0d5c014c029057100d62cd8e92805b40342b79098805345ac8224015921e0c82008cfe900220fc400a40119fd200541c7912b08fe3fac8458fe7233201046bd80111eb202bc7f2802d005202f40ac8f6f24ca26f479391250a0e13ac7f683eb12e100a67f080a1264638b47a5401580223d640828fe300223d640358ed1002a00d42688feb1fd205bc10581a9240e00447ac8e1f019200a2021c36b2ac500d60578fe51fc63b4401a87cd07c605e400a4035800e39f4016873f224e04b409583231e4e0dfc7f040159da23f8c0578fe5000e39f40168d7b004e005402180350f99010e6bd8fe3014e24ea00acd7b002a3b447f180111eb213447f581e10086422449d4043800e39f401380af1fca3f8c232802d00863f9c05a92330095010e008843d1eb100d639f8743224e1a7403f8d62802b3b440218fe7087e3f8c0088f59009e387c0268fe90152001c73e80d5015e3f942328061005a01ac1ff90b7006a3fac08b81d907d200548ea404f9da2010c7f3843f00223d646848fe907fe471c23b861b0b4a3fb400c8478808710fc0578fe500223d6403584431c3e2e5403d848903523c9c02180b5009b35ec8868fe8808707540038e7d01aa3f8c0088f59015e3f9402186c30d8a1b4409e8187059e13ac7f581e11f32120c7f782d3058e3f5a021c487000e39f406a80af1fca3f8c232803900223d64030802d1a3e3fac7f481e1221a35ec49d80270096021c34940118086004406540159fda187c30880688023010c0f880071cfa00b4042801107c6005476880d5009a356436186b91fd243fc6bd8175004e041c25e84e6809b13440a64015a1fe0054793804d09d234741b58fe0809b010c8458fe30a1e004487f8d7b03763fb400a8f27009e02bc7f2838b002243fc6bd81bb1fda02c4019804308ce074c030813d0d5a477c3a783d1083e17dc026404f83c601ac16780a508ee3fbc16980dc802b35ec05880071cfa009c0198085015e3f94021846703a60184275888909ae1b54352808f059e0bbc7eb861f085a013c15980671c3d00467f480b91e4e00440f18015242235ea00ac0af1fca010c23380071cfa00b40358033004e02c402586930e721cdc04c82cf014a11dc2398fef1fc60e2c3e690830a1617e420f40118086001c73e802d1da2))))) (q (q (q (ReplayFast.packedGroup 6 0x3afc2f385f5163e30949ca8bec830b2de414f8ae882833d3c0a0840f030a06ac02a949f01022d2c20285af0ea252b20c2c41b028305042f7818508224bfc5be4411830a103c02a81ab293e1044580860d0062257a208c1410bde19143388729218d06167a081418356103c0388055293e05042d784110f564cea0a0c40f00e201540d5949f02820614208cb2f0c1a505c4be41858282194c33387c721aa103c03880550356527c0408b3518562fc430690dd03090506207807100aa06aca4f854b16661834208808118562fc486e81408823020464d440f80e2103c2de8411155e434c3e4876500e216f489e8aac882316f432285ef22ba4bcc55d440f962e01c4901949f0f8e4354207841b082110768fb8b9a88370a7c02a441180aa06ac03894ad0a120a744e585e1212e52fa207d1f7165d10362a5824e880b12c45af90a503ed08be051822e88074bf44094401814e47ec1c443ff8402288a1fdca150f7e2fa21f9c5ad1bc5083611082cc83f731f41068b97184207ec50a43ed840226ea07ec0fd1cd50fa61018b9887bf0a6c0a843d196ca2e0a1e7c437206d0f365b8810113dd0d1e1ae8a5f068d0efe007864524061f24287850d0ea221c466a43b784060804484427b8602538ca3a827b07d90e7e38a92ce873b0ea4435438b835e2e121c4c96b1e9e25ba1c3d33906ee02ca1c2ce5f01ee3adc11892d486f718b4128c0050ccd027632a914b0f964ebc2988666806b06bc27240158ba2003c1c485eb07160dec00a88e1073a259a00ac38b071217a42e8800f24061f4c39a801522da245a00ac3b30ba20dec1c5800f070e1c341ae820f013a480c3e390d5023600541189281075e139c01a90671eea09449738525081e417200ac0a720de00521bdc39f00e60e2c1c485e9070e0e143b28645076e25041bd83b3127a2bac8b043b7873e01cc1c485e90ba2003c1db85d1073e0ecc039800f077e171c1d784e713d10efe2e8800f24061f1c86a809d07160e7c1d980a700e60e1c38683bf04620c842cd85f723360f7a1dfc3af0802139c1ae825182361744007907d006a0944374439f87160e242f585e9070e1c342e8800f09b223844c08913046209140539203258221b418d87c712f6257417f90d51eee4aa44c185f725ce466c284900f12fd0e2e1c485eb0bd21744007839f02a20efc4c080190716480c877897e877f0e7c2e883890bd2003c0398205076f3f644cc439f871217a41c383850ba2003c1cf83b7040a25021dbc2050e0225b21cfc5eb0bd21744007898112ce1d041cec0a7046241ba1c5c69b1e8d0e2647e83878c9e17440078e94870b17b447e437b90e224fa1bac731178108361ba897706f6085c4bc809d070a256c00c820d183216b42db88f512e90e164bc800506f6085c00c820d28290dee4bc8387070a0dec05343878b7a02721c2d2030f921e4438692d5014d0dee11e809c86eb25e41ba85d1133e085a1bac01912f224442e8812486db1e4411e9316868f361c04e4345896225ca04ec935068e0d14497809d12510d1e0538345125e24d403880052346247c1b68669124a0dd407b8ee70bd20d1a1bac935068a24bc038800524061f4c39a80a72346247c1b6935d17fe07c411890c886db24d41a2892f00e2001490187d30e6a45b44834345926a0d145878935264a1f2405382310ed224941a29453076624a42f985b1123e0d1e14f8932868b24d449593250fa21cec496433f8ca6199c3e8878b269a4bd428787090bfa17ec980852686271db43b587650dca1f7c3c3852a860f12c49e99327032a0c1c1c89335053e5072183d34b11750bd61018bca85df04047e141bb83763a7a16ec31111ed0b6623d89c4859f17cc65542cb8a8a47aa163c01d0e3d000e3058002855705ac64942438812090a150c53b18b909e61f18a5a84db198c261426993964632130c70323ed08d65348269046208d454e8261155217ac555800f049109a611a8a9d04c22aac02a874113d6085a130c235155609841188741042e438c11a8a9d155609841188741042e17bc322826924120872134caab046a09841188741053e197a130ca69155608d454e8261049217cc52a829f20de2a2a130caab000a1ac453e42498c8a10a210fc6551fb608c410f423594d22aac12483b3046a480c3e8878b1d5e085c8d18a550c9e19a4545829f27062aa2124caab046a2a7c960901b240626b407b87c90eca006410b91a314aa0f0403a8669154622f45454235800a29f403882171d6a345a113cf231429087e68b8438843b001490142179906082e7a78240815f0a6414e917b053e171c4768fd1015e30320fec5eb27b5079e32e85b90af5078e1d48b9283bb07f472b406580ca28e20ebcd69198905e65e181791775073e11e8ad482f305e45d2413d8ba2192c4ce813d094e323a0d7c4db035e0ec44d081cf0bde0eb44c241cf89b606bc1d889a1014e06fc0e6c23d126906fe325923a807710fc01d41af835e0ec400284db037e0a8433587c721aa07342d7808123ee26520e6d1f7132506fe0d783b1000a136c0d589171326200c4b041af835e136c90183b10f8e3a344c941bb80e62b720d7c3ad24061f1c86a84db0f922b5c0c2d1f712f9029e0d781bb129606144ac80a70762254a0ddc959014e0ecc4a94185830a254c00c89591292193c46f8a111215) (q (ReplayFast.packedGroup 6 0x4fc15383b31eee017c030800b08aa399c18c8f24801304fc153802306020024041805f00c203dc08780e501c60c8418e91cb23da4fdc22a8f1b1d22352c796814b01150c7609f82a7004603947a9805f00ba18246fc85e30bca0d6c7008e172a4206dc19c841e80ef094409f8077054e3dda03bc2510e1a0c7407b83b305820af436e813f09960a9c1b384550836002c533815f06b9002e09f82a70046115492083ad059e507c1b5819101d601dc8f68405012e001457683db001618dc507400b827e01842f38dc90c1e002c842441b80be0184799836b20790d9e02f805d06ce37e41b58e3086cf04fc15380230e1a0c7407b84cb05820d9c533860902be1794224835a86cf04fc15380230dba06441b38405859e01c497e882086cf0b3c386831b0ef21c84002845f234620ba160c3a721490af614f813e84a31c8409f8251057a0d9c3e390d504a20af41608405083608c409f829f084e04fc14f87210e1a1e44167831b086e01c431880050ab1106e390841a880b1c8409f8405085204fc14f842288531c8409f82cf00c20174215829f086e109c214807100ea3954a9680052591109e390805f08ad0b0615e87210582106e09f840590e636bc20242c180c2017c3bc92f10dba017410282c110fa4c4c40e42c1859e130409f42bd8836109c118844b088e018402f877925e208c439086fb00ba0af417888331076210c6d780730581112e37d805d10b60af4178883e88371bec02e841b0896216c9fc883e8897106c37d805d088e2f3c9fc8832888f2164427806100be1de4978885d0e421b7409f805d1b5e4c4c42988c71021109e36e82cf00be01743a084270df6017422388772a7620fa223c05f0e420d94030805f0ef24bc41678741027e14ec36e8d35088e01cc97e881c888f10a4434441b8ef21c8402f806111a6231497888eb00e60d9445242518fa61cd41678645087e094420d844708961d0437a88608897018402f877925e21c8438686fb0dba0174118826310ba213c6d793130642214c6548810888f10fc390844b0462111a225c13f059e1d0422544478e421c3409f844708c24ebc6d7829f111d1186390813f10ce431c14f8868888f111c390813f00be0a7c22bc36510d1111e167841b00be1c8438686dd027e01746d7947d26260c6c17f844708970a7c21b4447827e091414f8389084620540d18fd10031106e21f87210df604fc16788d30e8208c4131885b06cf21dc6d7829f1139098e02e916284a30b3c2f78962827f04fc1b3825111920b3c02a800f11aa236490187c90dba1c843bc92fd11c620a425882630835094609f82cf001e09421b3c13f059e003c1b382519cb2112a09fc251027e0d9e02f82cf00aa08743e4872106ca22ac3bc806100e64cc44774251859e015409f805f043a1f24390836511560c343bc86dd11f2003c030874126624bf447788290e660654a2e869b02a23ce419a85a0827f0b3c0078e59059e015422381b70c8a094409f88c5043a17ac904413f859e0154331800f00c2017429c92810b8e1dd48dd830d027e283472582c9260d04fe29c9281059e0154331830d027d09461678055088e06dc02f806108ae18a4317863104a21f2438687210ef2117c940823109e60d9c18d887d00e621a222fc05f00c20d8422f4457859e015422381b700c2177c2fa845708c21f2410e446180be0184390877906ca117e4528073266223aa22bc2cf00aa4a042e38d2b21161e94311444780c23cf221ec2cf0caa194c44a443980c201747d78e4a88531c8436e805f00ba36bc2144437910636bc45244238ef21c8402f8061084610e46d7843688731de4390889d1b5e108a160c8530ef21c3437d805f00c2017411882c1063617b42f986331156226c2798f7d0856228a21bd2f11145108e02f8061084510b644d83b3113910a69898814884f213c42d9313040a2042211c87725e221f220dc7dd1b5e22aa208c64717ed101614f889a859f1014416805f25fa1b6c3bb82cf082223ca167c405105a4bf436d91e7083622bc37087ad0dca018403988cd059e24142f58422859f233436d91e7083622bc3708757080a20b4030829f059e2192202c88d080a23cc21487810e52109c6d788ae884f10b44828427053e2192216c88d080a23cc32584290efe1f7c2f485eb11f60814466442980be104690c88e6880b2234325842710ca1044457840508521ebc3974429882222bc2138865080a223440c80f71d7a1424a6e4411911a109c432805f1b5e10448f4872101ee08c43978bff119a4c342f585ef120a1e6447d4427911a109c479805f00c20174426933105e208dc37e442780be223421388af23d208dc4264427911a192c15988bb119a17cc60d884c884b1a6c1c644238bba189c338441f9bee15dc7978dfa883736bc4464411a67a36ba207c1b700ba103c2088e210d5615ac714440f836e103c02e86ab03b9104602e856d0ade178c723440f80c2017494e8e22880b01cc46685eb053e2412101c20310c505068b68a1e8103152c02a8141080a020414f88cf0cbd0206202949f081e05040d584110f12020459385af2959104628481ab119e469c8a44405a93e06ac2078071080a2bf4208841b0a123614512441ba93e01c42028afd16661954759866688234e54586440580aa0a7c0a080710a96015494690251eba) (ReplayFast.packedGroup 6 0x6000833e82f7000474540e1800203820a4c00104a5032e000867e811f000404740a580021cf2026c0010de1012e2e4804d0596377c1238663009600146ef85d30b9201346958539052a09bc1d290a725520b2c7e880ef069a54841d7803f299605ec0a480f30ace02941b98d2923de0b2478c901f1b3a413c0659058814b0e9402590a70cc614e42e4804d059600146ef85d3052a09bc9548fd101de0d34a90817b076202920a4c3b1244a0a7c052c4e12a2e3b32026c6631bbe174c1d2804b214e4aa400285c90a720fc40bd8fd10dda18041eb804b0b92198c29c800507e2377c2e983a5214e4aa40bd8fd10dda09dc1a582e916ea07a4052801107623b7c60a828504620ebc6e094830a4221ec6da804d02ca0a0c872404b8a72163c29c85c903ea0a540259051059605240f9404b83ea17240258d4c82f703bca908a5f02f601da0a4c5c90026367c0a4905b08fa131a0a4c5c907c6159c841873f224e052419e90448293172429c866325523f4419180d301de03cca908eed1e723a5c0ea81490251012e2e48539052a004c6cf826f05960f8c33183a500963f4407780f32a423bb479c8e972a22489c0a482b30faa38ea0fac5c9187107ce2e48c391a55079e0638e12839b0edca4f8f668363099c03b800520cd029e05382b882d33d2ca34414b8be2155a089cb3d293e32fa084ca3f25823302055c08522fe2ffa03fc5bf103d00ae00081d3036202ac3ff802b00fe0bb4289851c80ff00ac0d88f490d2a1ae48f0917707021cd4288807f0211031e02c80c702d2419a063c05700b203147bc80c7283238ec74b8113208a052c77692dd06463d0a0a5c15d20cd044e8108e3b05660ad49128fbe821f288c64f8c951e1e30ba06cca4514f102a68cb8ec7079d029e60380a91599022e76f83b1078d020e23a859e80ef029c32580d91346043c04189a10bd2022c03b86710e6a1c5488789650b2e0e2418681cd03e5020e0418985040a0ecc0db40838106267406c89a3014e192c2f584170fbe1dfc8618996821f03644d18943014e043c0a881130711043e053864b01b2268c4a185ed0ce21cd40a540d9821e0e2404180d9130a029c32581e722f6180414f9101128617cc33886ff03ea268416a893483eb43ec7e441e7821e0e2406c89850572079c2f9829f1285079e32b80a70c96020c413899c821f03644c280a7021e26842f781cd2239043e041899d014e043c4c780c1123a079c118879883cf08ac05340d981b20e24041899d014e079c1d78019123a0ecc060898e83cf03641c48083133a079c48e818326fa265a0f3c0d907122684053859712862f842f8911c81b3020c4ce80d9040a268414f894317c217c40f3830d03e7020c4ce80a70c96540417c86710fbe03dc38a877f294252e20f3c0a70c96259432d882681b303644c780a70c960a7c4a183b313422f842f885570ce21c549e383ad1456259206cc91d014e0404041899d22c21db438a8321053e03644a141b786ba03f2089c2bf1269036611b89348107020c1c480a70c9601cc4c280d90226250c2f986710e6a04fc0a5c3e9242a24d209fc151027b14ec21d411381060e2403980d9053e10940398985053e268c2f580a70c964d6c48e40d981060e2406c894300e6029c14f807681b32684041838900e62614053823f0bde192c76780d8810724d40538303229e250c04189850b2e247404487f323ee265a041c0a706ba020c2f585ef1346268429d810f01fa14fc69a40fd8236083c1f480fc821f212c045c3e91796265a041c661014d01fe324867080f70d445198787263901de4c289a1134601ec03b898e80f7268432389a30bd219c438a89a3132e00d409e8825039603dc0728113032a100203bc1cd19a501865d2863513c5017e78c9013057101765d18519216a42a40078be28017480c3e390d50f921de43b2805f0016017202fc5130bf6208a01bc1f50a2a14a2019c03700660a4202ec0010e7a01745d48317095a12bc340405d800212fc25284a32371002e90187c721aa1f243b282570bfa01fc8cd862f097e2ea2000c2cf00021f2410e82cf00021f24005400180020b3c10e8001059e002e21e866a8003002c00082510dba213c167949f0806212c441400b857a109c000c00b00020944390805d076610da02ec2510002002c02f87211b5e017202fc43f0e4236bc16784bd0e1a1e4418d93af0c62223c21680050ab210da005c0010e4236bc16782510f9e1e743bc870d027e017c030889b0016214c03b831b275e18c417f888f000a38ac45084370a761d0412288371eee190c95481b7226613d44518c7b0762158c5d9889903e6079a03bc7211b5e000416782310e8210dc02ec23d106d002e39086fb059e01745e78263086e00261188b0e8003000415e82cf04a21d5437d806100ba00243a0800b179e21642f7844c80171d54030805d10c2550446240098e1a1bec09f823106420c6c9d780f705fe002c00483ab00ee020c03d807d017e1c1ca0e89b50d91020e16780050ac60ec41d5813f00c2017421c8e4b1ca638ec88d8d2b081e0ce40ed40779126098c428400b859e1c3418d8631275e1bec3c8805d179e156400288508013218413188c480030af412880010766093a000c251074e1c3412882c1057a1b7402f805d00ee00240058001063237d41b58e188017))) (q (ReplayFast.packedGroup 6 0x18f4345800709fe030c2fa861708ee120403c8019042207940158f1902d62c946f584dd00b605740b98206805717d40f2800503d213740158b0e83d3001c40341e589ca2f6c78c83e91f2901e6240863d09fe3d2c04b8539000e23041d78f4703ca0ae478c8561059a010c03c82dd07621384832909b216a0cc445341e58ac21d02061c63d0d1613fc02f8f4b0a72001c06184730c460bac0f2800504b5079678c83810e5a43544f640c3812e12143108493092200642b080790599017e31f85390c6e18f4345800724aa534c27f81a71f3a188c02f872b01861584166405f80aa017a0d3d25501260dcc0ab805fa18a017a0a0c6450fba1ebc2f581410bee2f6a0a1c4dd130d019e120822721a6019c3e8814302371e2c44b41199966327c3f78c6481d303a44fa824081d303a44fb8897184903a69c98a1101c7143c4fd40078ac6001a06cc9e3171227e2043cb7704b229e2035c07303761a2c21088b30a3500561f68ac315aa03645c84007810e07940f4829f00e608142e685c70abe0ea41d98243214a098c00a811b023203a474780e327760dbc00388b1034e05f2003c36f01ee01541ab930f1e960ae400382d7257e3004726806b04fa0fb45c88ac2802b079404383a9214a090c1d981e9053e08142e6826304d60d740db84e70932255c634801484d7021c10281e503d20ea48528263048601cc2e6826b2046069c0bb426b810e08140f281e90752429413182430b9a0dbc06e829704d60d5c35f817484d7069ca704263a20e3a6c76e821107f21df20f4c2fb24d1079645c80870766081468481e50b9a50642e3861d2776098cab1932303d2077c00e8119034e05dc1a34263834e4664572829083cb021c22a94c2834f0ecc26e416b942a3c8c12041678bd630b46444155957217ac57040878b9a171c30d860f0c3a006416693bb28321d048cc82b9010e059c0aa8d870d1208042c441558b320fb40aa81a70d123e020b3c92304c5014e1f6826a8057185c1d58245001a3ddc85382851ea64aa409a80f51d0207941a4400d848a0acc307802b061a003425e83ab1eee0a14954835d01a604d408688351d0238740a283b1076603d474d847700ae01e40f2828d019208d2006c02b0c1e0914143829f001a20d492a8f4705cd0036015860f06ba0a1c14f80790c2a091411882b30142181c74d8e8104ce00347a381a10232015c26e8053287d003624184810c0e17d409a913b05820c8c75c94bf001a05ac155831f000a175a006c41302ce0034160c8310241003675c94bf001a39b2090cca3097e1d8c3b590d50fa2087409042878c2a078c41a847d05921162015c60f048a08c4159835d028a0afc25e83b107563ddc1d9851926ee015c85382851ea601e4069813501ea185442f93bb1f1238941a9828d0c9a08d41438b2507da52fc1aa80050b0a00ac54842bf8bea2f6c2fa8231057e0b045208a0523ea143433c870a85830b04661826518990b0611882c105fa30ea160c2310202379419042bf97622e1c5e182e513c50926102842483eb08c40ea81f517ae1ff48fa41f583aa08c415c93af0e2a1f4c86941d58492336415f8bb705721d041188ac903aa300c6af835710da00441418fda83ab092466c82bf05721d041188bb70c96326c0fa821d03aa1f2438691f518820a7c66f85eb0f810afe5db824919b2081451a82bf19724b0415c42bf84920ecc66c424984920ae410e87c90e1a2edc0fa8ac91f52528c2f48c41053e337a0a4d0eb22fa11bc18087350e2a1a3c1c08383275e44fc05b81d30291092604082b883eb2edc1248cd916960ae42f881f484932d2c15c8bb704920ecc65c8249040a4b0451a424999361d042f9823104921ac46014249800a0922147c1910719099e13387c9043a1fac8fb8cbc84cf0c3414f828f04ce0a6c15f801703ed0afe73782c10bd61ebc31382be8583324450b86570bee277215fc7a90f5e176432585f71759099e14f82bf043a19143d7826712290afe5d8864b192a4da4667428f851e2ec4186829b0a72198c3d4870d007e4b1c6ef8231259e0a7c1478c95199e07f4661414b847e052a053c357014d0af600785b905710ad65278a53134a099452c4291924608d2015cd451cc60f240158e4484c705542cc909280db2b545708acd15720554036425383b614e4331830d0c86094c131829b1eed094e1298b69051f076c29c8663061a190c24e8253043a1f243b28005053600fc2e384dd0a3212fc65a90b484ef308c3a289f683b73e8c1319281048a14e4137825303b608743e4870d23ea198c3b28005063618cc17f803f0b8e137428c90b5097e5492137c25316d22c3c12280ac84c72da4129c53904a6076c05e8245076208743e4870d04620c6c17f8633075e198c3b286450f5e098c25f8915007e099e9c286f284c7094c1d883af015d094e91280bc83b7094c1d8853904a62c3c33180050b8e0eac17b88bf297e146485a906b065a076a129c253075e137400285c720ce094c1d7835d09ba14e4331821d0fa21e2c2b2828f073a0814122939b055e0cdc009832d02ee4aa40f88017297e14a2129c7410a72198c2e3825322f611a447280b30442095e19e803e84a708743e390d50fba47dc0028e49173509461ae804a848f0c348658021007d07d67d48ac883e730d42a78b7a83ab452c3e5837b0635) (q (ReplayFast.packedGroup 6 0x10d45cb405b800e2e4a021c0070566003c85a804103c602e2020cdc5213a051419180d3227604d421f8f0b07ee076409482410d8634548f08d0911b500b6014800711820ecc7a9802d004638fca70403f86ba1f8c1ae845a805b46640068035000e34541208029005600344608023214e0ed47bb802d1d36201c0078226806b001c4608095056100b60f7802d100e003c0fd810d29c100b6107910724b638948d44013805200ac0068007118214e49408663005a0d7400982950b460bdc1f88607076200d415f8673007d00d600385390eea42b45d54013800e2304006802b005200b41ae86630a721dd49408013065a0cc401a83e312020ec426380410492305409980d080830514006802903b600ac94080070a72198c46082b3007e3c6415f8d2b108e422c79d875c806b00b419b8331065a4a04009835d0a7208c433181db003200fc78c8399210a09b426e82af02ee22dc74d85c2805b14e433181db2502012c17b8019002600b48358f1904ae4112016c04b0cc614e413680fd09ba0abc07f803f156500a60068ea5008208c4006835700aa00ac00388c106ee410c78c8249002e00a4016803507c60ebc1f784fe806b001c1ab904502d600d402b8d9303f20fac1f6852e806b0d5c8228011012e0bec49390170bea00d2016c3ab07220e9488880fd0a0e1374868834e80530ddc01486650dde00b2020c00d06ae015400388c12502159413a853d005b004415c83770052411470e802c806b0a0c036402d8ada411a015c00d000e2304015809f056100ae015800d000e23048c285190a424224051847f09063f241248273005a18f431b8ab521a20d4c020402d800e422429084830c460bac460800d014611fc7e482730a32092423d80791b92461401585090566159401f920f002e199422c8ab511fe0c8c0c090d1006a0ec404586df057239c4021802d00b6043c5d2402d805a15b42b58ffa80b7110422187af0ce21fac37281b52605010e3fb8f1703ba110c1ff403580ae0324082402b801a4614015835d08d64102015c0790a323724003863f0aca0034015803500ae010c11181eb254e2c0c84482490dce019a021c17d1e6205d201acf4701ce03b4766402b805619cc1ab402b80ae09241ab832f214e0eac0a1400d8086001c006851900f2016c015805f012228dc241824906ba04ac15c800f1ef2063c833808d0069024600685190086001c460863f061a0c542b2805502d23d741428575075606da02dc05b0019010e00680790085016e048863f062a3d1c02d4091916628dc844847f09063f249dd407983c2372428c82490421010e006851900863d1c18a84b9033a22cc55a405f9a9e16942418a368087003428c80731b9242dc003815900860b64241937f0c461414882819d215e06740038565050a0eac888814309ba05fc9b2833b0666091a021c51902b23704751402b800e11fc51b863b062a3d1c17b9198801b001c0158565001a016c02182f70cc6017c1c7937725360b14311405f86ae004402a8567046216942fa82c500be01b470982831bc243fc7b0406d9512221453c405f8022031c81090511c26367c14082f31599010e015800d00b6001c8cc804300aa017c03683ab06ae137444f82b880db001c2b2908f214a0a14079950880bf010c003800d23321a2c460805f052e0df202fcf4b00bd010e006800700561a2c186806d00860eac1c99237255a0cd400c84dd22220d3c03c4043800e1594142837106e60c3446082c90086006459b913b1eee4ab445880f51152132403cc059041e06c2036c323000e00348cc802b00b6159434588c1056650fc00c8297058a0b2400a9023025a0d243268079050a03940cb8b3701a60d740a28015227612f488f868902e60a340368235001e199c83b831f0f9252fc1aa83c9155e16c45654079803e0e749a781a080b74eec16f80070aca004c460830d0cc6094c95480ad05ce433ca9080f301de08141b791c3012203f2006c0070056159446083a5001a016c8478f47214a03cc9dd92a905bd016eaa291a12386012a006c0071182003400ad27f01bd003602d80070056003448083b1075e0f8c34582b3002a024c84583f500f2198c129804b055e04b478c81b7066605dc0a28b950eb9024e14a807980aa0d5c55940159e76101c2d282950c2e01541ab8e13002a26ea02dc02b001a1a2c6da80070aca3d1c164829711822034480805b01260dcc0e1815706ae11ac559405b92020df40688250801b001c0158565118200347a3880d03220a5c16481c7039247740ef810b1ad2547423587d6801b001c01583a50d16230402d800d1e960f8414b837d00bf102c0d3400d800e1a2c4608f47001a067452e400d8056016c1b883731ad23d1c18680070aca017c67c864301e60f9c006862280bf001c015856507620ebc133837106e635a446083350c9a0c341188043058a0b2431185f5285a048413181891d7252fa02dc007074a1594460908f219622b47a390a5052e0b1407981970c8635a4332862306920036a16800c805718dc29e802b00b614e431e863f052e017c114807906de3d1c0ce812d1e320d5c821405f80b618fc01582970a7214f431b863d0452017c03cc055219604b202fc00711820ae41ee88ad21960d4c78c8357014e54141fd405b8c7e00ac147836e8057017c7a580a1012e) (ReplayFast.packedGroup 6 0x2f0456940e7988e42345de40d38082212c04780a8809b02a4069804d011f3d3c668404d80820134069808f0156039c03a83ad05322344076c09309ca0a744db40e78082312c06fc5970fb902ae1d6829f074e02aa047c0a9043a1f1c86a89eb1b650136020804d01a602a410e87c90eca1c343c8800501be023c073829f0fba0e1466040e7815208743e487650e1a1e44002804116fe0e1461940df809a034c054821d0f92023c06f829f194a29243ee40df96fe2924613408f99ce0a7c623404d81ce037a01cc36106ca18c41858309030e1b5c36a8783009a023c2ff80390afd039e0548041043a1f24390870d000a028a06fc0d3015208743e487210f2200140208bbd0e022f942aa8b9c81a702a410e87c721aa1f24020820500321d041d88231011a1c143b2870d23ea44c425f8c32810b02a4020800f19ce480c9f687c901ee1c8404285b1194102a65e180d319d2073c05440d98bde319c1cf841081532f0c0548ca701a633a42f7911d189a036467780d319d214d40548ca70bde319a06cc29f178602a465380d319d217bca238b5681a7034c0468bc301a602a46538c4d01b217ac67780070a7e353206ccc4d0cc22f0a069c041027e02a42c58c4d01a60ae49408231223a2f0a069cb570082212c661864922ca04f467740a98152313402080d316ae165c5e140d3978602a462682a315a902a6020820519d2191c054829f16ae17c4a048bc2815301040548151040a034c055c075214a02ac035957d0419034e0a88075052e008400f8325092204540c6914d039242b41d383c2815702ec1dc40a982a21254a9683a10375029e05582ba8123029c054404181b20104069821d0f8e435404891f71461036e668949f168d010606d804113fa080499287d10f164d3461e404180822e3c06f83b100be4c943e8878b053e0ecc073820114224d3464b40e79436271c5968a3081bf4c943e9873522da4c943e88a270e7628c2020c0df01b62e3c02a821d0f920104073800d0f5e03bc1d9810901da17b44e340ef80aa08743e48b8f01de03b45aa86f5194903be51f85eb143503b62a58055043a1f245c792c110e22cf41d980ca81cf015410e87c913fa312c96085b118660ecc613404180aa08743e48b8f0f5e003c07385e9147e0804925804081cf015410e87d10f1628ec100890281bf276c10080e716de52fc3df40db81b6276c5e1820101bd039e002941481bf50545ee800516dd036e8f180d9948208045e58cd681a7031c0d58c0881a3104c3eb83d30775032e2e8800f1c8217ac5988c27001a3282064cc051439031e1918ef5035646c2061ce871ade1c6205cc3cd17f102b625881f680f7143403d40ab81ee02aa054c7af0ce21fac0a440a78c8e19c438a87af0fd61c6432b853309be43ac9f1934922fa48fc87b80db0bfa17ec0a384cd0195017e105805e814716eca0a409788561b3430a952c812b00147ec409382220d02048c00524e501e6284826880cf06540e5405f972e192c02f8067142a01e40488217053e14dc644409180be023614f800c80f32cac0338a1504022e5c3259413042e08d411b921517a21cbc632870d064204041d98c6c80cf019c63e8b970c9601e45958019042e17c411f8e770c5a209a03cc05f053e019c63e8b970c96017c644800d042e17a428687df0efe01e43598be280f3019c63e90c1048101b614f802880bf30840338c7d172e017c50a81831e25017e00c8b97042e01b402f8c6480db01e40368b2a80f32e5c61082a30469019e5cb806700f20234048807302a22d7c153801b077902460338b2b011a085c11f8c2123ea1c343978bc10469023600c807980ce2cac11a8237142a192c17882c3252e31940398c2080cf2e5c03c8c6500ce023400c821700bf17bc02f408d80ce30841818a15011a02440038d4d0402386a048c06700f2319450a8c21042e0224208408d80ce01e46328a151842192c64485eb01170224338405f9842017c88e4067853e192c644808b032a235c284807918ca17ac3d787eb22fa2fa418680668117322403c8c650bd6192c50a87c10ece4004636900f0a12019c18683fa80f301cc036cc210482089c2cb8b9680cf019c0fb816a80cf090428c84b104c231b202fc23d0469017685681c480b705cc063405789c60a4a021c6550ca23d6c229874513e1010677d8528806b12c48cb8ec70152067c4c6402d8c8a015410e87cb0f82004c3a08231001a00a410e87d10f161f1c86a800f0c8a00fc137864f005a161401a81d5112e040a01ac0351886225c50140358bd614b469e402d843a1f4c39a81410f91004e0168155006a004c15c83b102d60af408c85eb1d4e059a016c00d0052001c4608013006a0ae47bb80d90c9619c439480410e22447407b82310aca0ec401690af09ca1c4c6f34041988a3dec12a4035801a004c01a403f801e08743a087c904621c343d7803f0fba17ac93989d4807f003c8fa83211bae17ac13b40359dbe0ae432b80d9021e00d462c8f7b2a9217ac87440358cc217ac6718a4d1a26333a016c00d005a00d402b402d800e004c8cc80290056003401f802d003e14f41d583a907220e4c0208e3f10163454283805c808344440a1951502fd00b60038013007e4664014802b001a0acc016804300b6017c45b8041057a2b3453c89bb1a262b0a02fcc21142a)))) (q (q (ReplayFast.packedGroup 6 0x46c3e840f58bd2243403840f387ba446c8bd40f19cfe47ec077c23d153103ae06d80710fba17a448640e189fe00e204acd05007100de04a854b0102087401b949f169a17a42ed908d163100de06d949f006e02540708ad71619038606d8081043a4234530945281b70204065c005228e032610a80388187423410e40958a96030c040949f169a025406580390bde08743e8878b00e603244a29007165d032e0e6821d0fa21e2c4314095969a032c04a80388197020400280c30a9622eca0b89448187030c20688e100e6527c07a81aa8187032c061854b0102527c002821d1c822ca445d8039270a2cea065c11102a20c1c06580d3874e26ca065c081043a1f2c01c949f0c8a1f042f79385165d030e06181ab000a527c46a80cb035602de10e87c90eca01cc05b40cb93824b0457440c382a2030c04a803903162d7c5524095812a0202061c081043a1f243b288c7016f0f0401c40a989d2005a052c0a9076206bc1d686450f8202944a240a9853a0e2a052c0390fda1dec98a849d0c7a0c5a04ec1df1c062e7a036d2db13c5010e0528043007233747a886590cee1fcc39a838303e202748bc80768087029466e8bc900da47dc2878c130fd60c0463c870d0e4207c49f180f71cba314c0218362814b291c7918cdc80db33748fb87f30e6a01b48bc89a080db33748fb87f30e6a1fac3908bc9070607c40368c5300864c22036ccdd23ee1fcc39a838303e201b401c809d99ba129c9be818122d233748fb87eb0eca12fc664406d99ba01b41b991f70fe61cd40ca8819126203dc09d406d861a51741b791ad0071014e3258378809701cc01c404398a61c343d891fa807b087400540378f9208740404033a5ce2802005c055011e002c003806d17d60d5c1bb80532089002e047803d003214ec05285ad0b8e010c33387cf0df21f443c580b70f921d9401c83c10e1a045c32287cb0f821de43e390d5018600cc005804b015217d499c8455082a158c16f933105a2218c3198fff13ae02740d687588067517c57f400b80720adc11b8233047200cc4eb8863006e07fc00540c380720f04a2f8a80816f023c05285c70a762ecc0258d1b0ac60b7c2d6803d0032017c039842b202a11646ba86132832248c48d89f3056a0adc72040a9a33600e2052d511011d012e047803d0e8211141da88ed267245ec2fa86a70c9e465c00c829f058a0d5c025403d811e00f45f58054807b023c05292250079029604780290032001c1ab8d4d17d601b41d9864f05be0e1c2fa82c50097012c02981e6813b2daca5a8b6c811f0204017cb11011e0c049928ef310ea0ca43e387d3028e435438b802e8123031c588408fa19a1f1c86a814e805f21d4358802f0602195419587351de640b4721832902920e0489f846f05a6074c2b9825d016e02940708d8280a716b46a6823100be006402985b50b7229e41f6950b1535014e2d68d4d0462017c15c80050b822a1c3588a74809733ac02940178072012c047853b013a179c0598091074a353429d809d0442179c21882e1002b005c3a38015214a28da04ed3bb013a0ba4301946901520dac77140a98a0216cc1bb9279137a04dc48c409d8122023c6a686030166088400b8fd10a0a13fc0cc85208123054c047815901223d7446e809d1d45024604781590a76024427f8d4d0a020894332808f003a056404884ff0a7600546a68501044a4eec0758c7b069102466a680911d8d0276218822c8123023c0ac8091003a44cc14f853b016631ec67c837681234ce428281991b921172047c53b1a9a0ea42158b0505c6088400b802326824cdc163819d1b2e12ec560404b8072012ca8888c1002e023c00f8aed11e9023e7ae917a8097012c1d283af0072353416f8d2507ae088400b8023011e4b5c7788091240228dc1c3409186fe02ca047c5e3073603c4282408586b2071a020c64b012100e60428041015200e402a809d056604f4047409d810a02a4047809d018602a401c805500820814425829f06ae02bc5e98a9327763124008409d8152030c042809d011e02a401c8055008208144258a71015e2dbc6bb8bbe81870214054803900aa010409e8b50813b02a484b803906be0ddc06180cb015216dc541803906be0ddc06180cb015216dc0428acf0606027444840cb810a02a401c8b5319ca302c003821f06ae2b441ca82832089030e1818085015200e42b38361212e08ac394872104621fcc3978d17231e4eb41c08383181211bc0e9817b018502160548081007300e404285ed01e5021601c80a9008203bc06d8085188e0814065408581b6010406980390ba202a410e87c90e1a03f48fa91fb046203dc75b8741010903f606d8039015201045de8205173a17aca2940ef81a6010401c85d101520d7c18680f30bd2032c03580e780ea0a5c186957d166e08340c68373102d036e01c85d1133e02a2069c0f5015101363e390d50ea2463a01cc0a9043a1f4c39a87c721aa1f3c3ce87c90e420014191864f008206a402680d301b62c4ca0a838117b6463c0e982d3016e11bc01c40db8152087402680d30082036c09e949f01cd036e02680a9043a1f4c39a80ee81a7013402081510082034c02680a9043a1f4409e811301b6527c39d8cd081b7010409e8b510a9602a445a80da81a7013405480d3293e03d63a886de81e7243405440ef96aa) (q (ReplayFast.packedGroup 6 0x8c4004802f00960f8c1d88fd1053e007c02a85b72a1a41bc3e4870d0eca0c6c00a8633267212fc2fa8b1f18610156004803d07620114000829f11c200b4118802f03ea0014081906f0e8a30da022c03d075e00f400080070096017c2e08009007a0ecc01692030fa61cd43e487650a762ecc02a84dd213a45b410d403d807a011410e802f0f8e435401b89ff0fa21e2c01b8b0b04024d3461f404580120a7c000403d806e024201ac02d009600dca868c0e805f00dc0178bb5005e00d410e87d10f1600dc4b4934c805f0024000829f001200040038d4d118200d45ed85f505324ce41c882c50c46114487c81ed016500561f7871d005e0054a144035806a0114016845300020024025829f007a01e44ef8007070e17d44ee4079aa1a35dc3e9926d13a100f60008009053e00b402288e11abe012c1e8803c808b00040168009009600dc06d8bc516e20a7c6bb8b80807b0d5c008403b805a012c5b58b7b1aee2eb201ac0370075000601b803d006a000401dc0c716e1000601a824f007600f401b802d178a21fc0228bb500f20f8c0004079806e00d401e8bb5043a1f1c3b7802d178a093c47080450012017c76180c880ab0f0425f8039093a25ca026c5f517b5011601e802d009600dc32280050b6e002c5e28af313be02f406d823127562e8201ec02d009600dc01a85430096011411b803d006a093c4708037001221b458480cb0171011601e8035005a012c01b8b5913922cfc2db8744807b00d412788e1005a00dc1d6805f08f2173c01e87c90e1a01145ac89c9009a2c541548ad923f647d407d804f16920f24828909d02e208047c3404d849e238403988e1075a013401e4045806a093c47083ad007a1f24386802d0b9e11e401b804b046e3eb402280730cda14647ea4045874e0eb402f8ad9189e3f2c1e48c3e806b00d406d80cb001100d691288e0805f027c991402d805a00dc01a802e807f105421580390cda2ff201ac00922f600d4188830f1eb900d6004802d006a1b7c00485410cc6190c24e821d0f921d9401680370a1e12fc65b40358a82198c321849d043a1f243bc8037023e00e48bd84150cda13b2019d067080e384a016c00925024894007c5c722f60e4494082210c020a64162862308e2114487d80150165002602a80b5043a00243e390d5024a4bda004c079043202d401a8009076601e405a803500aa08743e390d5001e00b4501825301c600ca016c035001e015410e87d10f164b04100934d1861003e00790968013015410e87c90e1a1914016804515ea002401f4035816a086403c800d006a02dc57a901b0202161c2f685f3144102de05b8054806b01e400680b50432015410e87d10f1600d403983b3007229ec4e185ed145900d602a8079001a02d410c821d292e0ec402f80350fa21e2c1df803927262be49c28a18816b01e405a800d02a102d603c821900aa08743e4870d016a0814425874114ae08c48fa90e0816b01e400c821900aa08743e4870d016a0ebc3a080451d322bd205ac079097a1ccc00c8055043a1f243bc8765001e09247a38039078a1e1427e82dc806b00d41d98078806b01e43a08035005a1a6c1d58284806b01e442580790e8200d48cb8563131a066c2588e9f201e3a8c84484830c4901e6092800f00f2480c3e390d5006e27fa03cc05500f208743e390d521de00e40ca933f11ad01e6047821d0f9201e405a8231018600dc047821d0f921c34007870117020c8407b935d03e24322061c64501861eba05ac08f043a1f2401b864501ce1ebc06e80b481cf01e400786a11ca9037610e87c90c8a1ebc10e87c90e421c34007803701462ac2061c00f006e2ac483780b58516314203cc05502a2087401b89630bb6030c62885ed1629012e05a804b011a01e2025c07901ba451c02540dd816a48943a040b5806e02d203cc03700f202d605a87c721aa47dc56340b5806e0874017407980f202d406e80e7001608743e4870d001226ac3e8878b00be0ecc5088a8c801300248fa40e7816a4c943e880e7135e1cec4d840e780f202d40738b0b2649037603c80b50762039c06e93c11a2d037690187c90e1a03748fa40e780f226ac9608a8e81bb08c405e40b5840a1d04118884b00f202d490187c90e1a1d948fa8d47151d02d63a0823100f200144e6864f289501e603c80b510962dcc4d340b5806e29ca03cc03714e6037499287c90eca1f2c5b989a714da191400c83c50f8229ac3a093250f8e43542f985eb149e1f741228f470a7602d400f803900f2463a06ecb73040a269a06dc3af0015020609e805480e34dac5764037810200147208071043a1f1c86a85ef006e030c20e4037806e01c42f485ef0566037406d81850fb9037655b829f1519036e10e87c9000a0db2038c0370c8a01c410e87c90fa21d943c580db01de0c3406e807300d600e407383c10f5e17a453d8a2c81bb03bc01b8071000a08743e480eb074e037414b829b01e20db43c88e07061a036c2a580730072243407a881703024bec56540f5896a08743e9873506d60e0c6f4827e81e30a6c05dc3a7017503be07580f501de036c0388005212e310a077c0eb01de17a47e240ef81b603ac038821d0f921c340788071043a1f2406d80eb0e1a001407e91f501dd03f607b80fd01b603ac01b8231047a3adc4dc40ef81de4ca207ec071043a) (ReplayFast.packedGroup 6 0xf1c02185e900aa01e43e187950ce21b9405d800100b102eea6481ae8003002c41280f7039637bc0c08ead000101663ef877f01ba042402c935b003d02163ef878b27e24e4c0854079809e0f1c00580430bd2015403987c30f5a1e5428c868b00f234246f185ad0d0e14d42f494f50c4501e6abe825e80ab015403a807900e61464345957d041a02ea03cc05500ea013c00580430bd2021403c40a7832600e203cc0bd00f247dc3f687f30e6a0e0476d8ece810b01d405380b9179647dc0f887eb0e420212053c5e9107a029a02ac00b009e010c2f483c700aa266c05c80ad8cc202f2055d1f715ae1faa033c0a5009a3c34051405580aa002c02780430bd2019c052809b808202d2033c0550016013c02185e9078e019c04d80b90082030a04dc00b007203749294055809e0f1c00580430bd214d44cd805480b33a3402940558016028c05c87c30f5a198405e830d015a07f401c404f8766212c009400b80164cac1008bcb00b1002e005884b01d1002e02a809b009e01cc7f8800b2656080479080588017015404d804f001602ac074404f809e037c99587dd01121fcc8fb805881bf013c06f800a80ab010c02c86590bde191c07591d2801704ac995805501d2002c08c80c904021f7432581b927e203dc4128ff0823303a43ee864b0766016406d899a801704ac99580e90402002c3ee864b0766036c81a80588017080402a80e90136046402f81af01d6002c3fc41199a32192c3ee40e9824a03a408c80da81d303a4092812100720924073807301be013a005c2f1001504ae02a8151009e1f74151800a824b28a47278058824328a48178a290242036c073807b01d328a4995820101d23f0c02c40e981d21f72090c7dd023213a47f88a29001a013c172932b0b2e026c04c8058823f195c6e587bd0fd5046602a80c90fba081499580e9022f08040dc406d8fd619da000c00100d9010e0008042810f0004043411380023e3a009c001002501860008060821f0004aa44077800201da085c00107fd0426000817880cb0004032410580020592081c001092d03fe00082ac81fb000415c40fb800208ea07ac0010b3103c600085d681df000463540eb80022af2074c00115cd039e000882a81c7000440d40dd80023c6206dc0011da5035e0008cac819700045ec40c98002520a063c0011979030e0008c06817b000462240b980022eea05bc001192902d60008bf48167000459c40a580022e92051c001193d026e0008cb2812300044dd408f8002288a040c001139d01e60008b8680b700045d840598002338a02bc001168901560008b62809f000462c404d800230ba025c0011635011e0008c3a808b0004502403f80022a6a01ec001157100ee0008b4e806f0004566403580022bda019c00114c500c600089e2805f000453c402d80022a2200fc0011471006e0008ac2802b0004517400b80022b82004d4db0071001625880388003002c0168005000200ec10e87c721aa47dc5d34001803e212c0004005803e00044258005003e000400d82050e8208c4837802d048a0024005801907c60e9400a8c31137e4ce2002c005005d00b6017821d0f921d94002801b003e00b400082050e824eec02580190e6619cc7a382c5078200cc01c81a306b900be00d801f005a0004102874127760d5c00882c500160ddc025901705061ccc822401f801600dc00f802f0a1e30fa017c00b005a2794a56401f806e2c8c0258303003e1c6439787c9043a359401a401f800200b402580370e1a1c848fa80a3051200142db9003181d006e017801f001600b402580370036313c1518bc48037006c017801f0016012c01b950d1aee1f243488b808037007c00d800b005a012c01b8b7117aa035c60785b720dd00be00f801b001600b4025803713b22d6200fc01b0102000200dc001001204f400f80370036001400581f3187e1a3410e401f843a1f4c39a8005009600dc5e0909715e1006e004800110960014005802d00360eb45ad801f005e274c1a2402f806e00b432785cf00be19b428c802e80370004425821d0fa21e2c3e58645003600e401887c1007a080c4a2403d801200040a280a48063006c004800110960014005802d006e017c2e78b5b003e1464327866d005f42d4850914300b6522a00dc0090002212c005801b054240949468f5d1581007e01685cf00be093c025835d00b23efc6cf8047009d006e000884b043a1f2432287c50f5e00c44a2400b8012002c000829f0279002e00f801b001600b4025802f049e0d5c9dd8d8708123fe2017c0090036007c8db82a52ad6515c91282df00960d5c30e8d0a803f0a7c004401b80020024153801b0dbe14244e5401b806e19b436f400b80120a7c005808f061a00b42e7804b00be1704127801f0c6e4eec00d809b06a60d0caaa815b1195006e005808f005a0004004801f0a92151c31e85cf0096017c2e093631d7e006c16e8056803f0004004800b011e08743e48779061a00b42e7804b00be170401b801f0bce1054153802f26c600f44d9802300ae00fc09c403d8016023c186802d0b9e012c02f85c10002002401b8b5f085e4e9469b866d066a41aa017d4b106de00e43368c1e803f002c026808e80170064000c00900020a7c017804511c208c400f800b043a1f2438691f50fa21e2c074401f807a000402288e1048a))) (q (ReplayFast.packedGroup 6 0x1ec03a80c308b218543a583b880a7014c046c023008617c402b82610075021601d80430be2008404640538046010c2f4800b001a014c0428025808a003405e804704020092042c047092a54b451980c280a700340298085013601ba042c59700dd014e1308bcb23ee07c410087eb0dc60052011c2050122008c00585ed00de014c04d80070109026e05e801f04ca031a042c0851e460052042c49f1a26011432c91f7010a1faa04bc787112d014e03780570076014c04040918042008c00585ed001a015c01d808d810200b4012c2ef00dd008e1d784dd040a008c1d480f3011a018c0128b6917d5009603780fd01de0334012408daa22030ca6140638a1a12cc84d4053820203e408b804a804b00ec00f8101022d008e29d8205000e0ebc007808d2332159426e80fd046201bc01180d1213a03bc06680248047081401f80910036349c060870b0186479c14e93090302014c0628097004500e600284db01d20e8c031803880ff0694062407984020112036c0970c0a4d1201cc0c5266a00e2006c08d053e00040068043001617a4036801500e3393c00f406d8086002c2f4864726b501ae008879a80030a7c0004069816e0404047406381ca069467f935080b703d407540518a1a018c2ea862b00d900be8bd800a8043003409f801d801a0544017801d004218ec18690a50a8245ec300880f072e4fd2010c00d00a2010c2f88151005e01ac00e824d09661434021864701f645ec7de841506ae43cc24e8070803b00740108aa4805f03f4021805106ea016c01740598be2191c11f807e80a300340a8813d008601e4006815101a6003402c805100d201aa03cc035001a152c06b80fb037d016e02d94130085016e006813e80a3003402b801b02a204f4028804306ea03f2028c00d00ae01ac0a8813d22f6010c02884150a1a17c402d823f0ce21f9c879406b815200340a8806b017e01e406284831ead01ae006815100a60a9c8528023146e0022029c09d01760312006c06b011a010c14f800b0a6a014c054864701c600341b7864111020312029c29f00d6014c04680430016038c006943f00e6028420b809a814314d4323934680a70604046804300d6014c286829f01c6015409180b680a7014c14f800a80a7023402185ef01421ddc02980728143105c99840798152032a035c29f07be01e414b80a100d61a2c18a879f064a3e348a640a180ea0a5c1028b3708b202840c684950392453485685c480f30a7c03c40f1808608f403940eb807a00cc01790f1012100c6325803100c2080467d40e9800a132a06fc0a5029602ca06ec0c30195017e1f2805e81a316e402f40cf8b7e017a066c3c900bd00e628080388197140c01c40c58a0a00e2061c42b007102fe2188038817710cc01c40a9832a00e204ec4b70071025e25c8038810b192c3de407380e60f1c042407380e6021e76f808580de01fe4cd80b880e7212c039803080df01bc039c201179602e2037c03100e601bc00540738bd617a40528205008501be018806f008617c42f78035014a0a6403a809711a200e403d805b012601dc17a80b880df00c400c884b0e6608142c8805b014a17cc01a80af1e8e489c07e806f007202a40c9955280df372c034c3510fd5018e28f84ee80b347dc01d4041814a023c08581b8805b08040404025817202f418180b9024e007a008c48b00bd0036012829f001a039c00882eb078e43da008c29f00160dac012800d0086039c29a80110072148c73a91290bea10542d6862304e25612008c29f004a0034008805f0536010c005824b059a018c01680590149009614f836b004a453403980390016003403c8043078e17a43e08767078e0f049ad8014805b14d42f484170ea607f2008c011053e002c00680430a6a17a41e3829b05c2092c01683731ad201a4311402d85be0d5c7fc802d005d004614f800d0536092c2e593bb01fa0a7c005800d008617a414d836b05c201bc1b982d706ae0044043802d047a361c1fe8e4c805b0104016406f801a010c065800a804b00940f8808d053e010c1e3800b0bd248fa012c2db00fe00941ae802500de0dac04e8163039101be05d8371004a0274042804303be01bc14f81bd00ea084c005805502da05c414d80c3018a02fc065c60f019e142490080dc818b010c02f83f304f1030e6b483bc81770d5c012409d83be441c1088e9b019a0272042c08d00fd00960ef9323010a00948838e9b013b027414f8231017502fe1ea80d08177002c00680430a6a17a41e38725262216b47a6402585c202140ef80bb018a084ca8e80bf053e0da404680550186372400581a90d16524401c83bd07c6037482c905f1b3a38e420c8417004a04ba062c29f010a077c104808d215a3d2c18680c30176002c02a80c501be36d401c80dd20b2105c065811d016d037e02185091f160ef4067c1d717e603f2062c3cb036502ee04281df1eaa42b47a5830d0176030e14f806b2a5902ee0ef80c51eaa42b47a5808d02de058404280bb077a030c06785cb01fa183c9dd8eb0819f188c1dd83930bea3e2c22e860710d6033c9938ff901e1030e1fe81c08177015414e911e810b0b840ef80cd042201fc0468d69022a0ef414f805480ff077c991405980fe00f2000c04f078e002c02185e900aa01e402c8001010a017a02cc509201e0372000c00b009e) (q (ReplayFast.packedGroup 6 0x4c021803b017a02e402c911c8017001402186470026002c1bc876f00061352005c0010086191c00986710dfe002c01d806527f200da000c073001a000400980168003004c000800900aa18340144013800a00040058043001217bc07380d7014600340268131008e023a002c0010016010c0048005002617bc051801b1ee6005200dc013008617bc00580d7001a013400d8072802700ac013800d00120014000800b002601dc0d7803901d2043403f829d1eb900ae004800500560002013c009000a0004013802b9ee600a60098076804f002c01740138086191ca7f40018016000400980a302162f2a009c0010026010c32385ef004e0034338806b18ce1ca45f280bc8003010c00080cf001600f402185ef0051004e0008043019e002c009803c80530074021864700e601ac0564013808600042a980cf0c8e01ac01b40018016010c00480130002007406f80278086002c06b864700220092009c073004e004c01f402780e6002c02186610bde00f407880528037002c021805700be023a009c00b00861ad4026400b8036004c005801f00520202005c01b001614340018043004e225ca2684d4805301cc005850d0006010c32385f10f82452c6a08771047e4a6418d40278c8e00ec2f88dd88043196479f889680370034009800b0a1a006c01080510179008609880268037006c006801300e6002c28680430c8e007c02284a70cb20c0c8fb88f10fd615342a89328803700340098073002f010c32380211336007a005c0290012002c00080050026036c061801b018a372400b80831dc100a6004800b000201cc0218647005240d4a09803a8053010c00480130016000403994130059002e03980130016043c05e802780f23c82005c0130086191c004800b0cb220c400f802900564d6a005c647001201040c093090e521fcc33886770bd2142400d800a804348fc0458078802701cc01a8013003a002401380210c0608ba013c009075a004c00e8035055203cc00184b30a1a413c03181a9001212f4272814502223a840b9817102be36c47c28ef9004e02c40e880d5020e1adc35e86c10d3204a413d8048806b004c00483ad000601d41ec829911a2008404984b30a1a139484d40138012002c02a80430bd214d400e8003002602f40258113021e4f9c2ad9499253100663e0877309a9004e2f48647276e266c01d4003803201cc01a80030b2e004c00c801d00cd004e00980ab0085011e306801585ea01da009c043014617bc001801900e6010c32380148007006400e80430006002405e80fd019a0eb402685ef0c8e09542b58be68007006400e80730086004c0218019003a01cc023804d037e00d400c807500120eb402185e900160a6400180ec808f01cc06c8042806b010c039941300320074039804b1e1a00ea00cc03500e6003400c8043008e023c022805f8bde1982023c0730032011c021805781121fcc20891f70145011e01a8073001a00640218647009a17bc3e0803f01e23b3a01ac019005f00bc06b80430c8e306c01b80430c8e266a017c0d70086191c9ad808080330064021802f008e015c0198787006a03ec9944057808617c407d855c808f00643cb878b0f26010c3238a43006700ec44b8080805f006400483ad00be010c00483ad019e191c01980370be21e6a00cc00d00120eb401780bd008a033400c80fc805f01cc9528f0d0e423c4400f4019801a02f432c80190a2e19dc08d87f08033002405e865900860104017801b00324a8c005402f817a196402186470a121e7c8e985e9005d010600480050c8e025406285090186474c015c5e9001500a60018020804b1e6c032844e80471e6c0514021800a030c751801b8186006600280e0802f027c8c140158ce248fc38a87290b750026043801700120054010801b008d00560118edf001204140128019002900960a68070804700240118017001a006a011c00d002e011a00dce4f017900663d7872f0402485400d401780121982009c23d007d0026011800901ae004c2f98057019219bc09e8081020600ec9ac850f005a0c4a009c0230012032406b853b00de004c0108d350a7e03fa009c06f004600240598069008100260118029002e039c015801300120e3200bc023001a00a400c804d002e009202ec30306361c3478840198046006402e80430bde01ec05b40198462014a00bc0230bde010c003801900da005c302835d06ae029c16e4053845601ba014c00d0052008c026850d008e026405e40298046021425080530646023401480e6811b196c182866f100245f433a8517218e1c8c38d87b5064e15cc07e800f008617bc0514085804602dc2f785eb0086002c0378007015e353407e823122ce372a029c02300a601ba02ec0071a99014e250805300ba010c2f7807b84c2028a02ec30327ae01dc250866f000e047c07e800f250214e43ba8013046200648f486af1202060407b805c80a719bc05a85ef0bd6010c0058007001e047c07e405183060142011c05300de0c0c01180430bd2002c03d80fd22f6105406183610a1a1c9c394877f0fe63aa203dc65700de014c01180430bd2002c03d91570302142428680dc80f7014c0378303011a0d7c1b191e926be1ca411880f70fe63adc8fb809a80a7008c02185f100a6015c042804a80a7014c01180430bd2002c0068047004a) (ReplayFast.packedGroup 3 0x400483b1000600140008009000e212c0278d4d001e08c407e800b003e023c00888488017000c039800d0016017405e400b80e6033404b870d0636143c319802080070014001800b00fa004c03780b9014a0184008806b006238fc67e4013800a000c3258013002e0054424803a802f00940114013800a002c00b80150025005e00880b2802b0014001800b0be6028c085808f112e1e3c39a921500b5004e32580030f5e1e1c01980050006192c33887350016016c90a80110215002e00483b10001001600083b30011000e000884b0011000600280010026000c021864700310006000800b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41492 : (runProg 6 (evenMask 217) (s41492,get4 s41492 0) p41492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h32 h44 h46 h48 h63 h64 h66 h84 h85 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u96 := (R u32 Z1606 32)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41492 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3978 u84 84),Z7618,(R u1 Z4 1)⟩,⟨(R u48 (R u32 Z774 32) 48),Z4974,(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨(R u98 Z1856 98),(R Z5475 u107 107),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u120 Z2852 120),Z6931,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4290 u90 90),(R (R Z7791 u31 31) u44 44),(R u7 Z305 7)⟩,⟨Z976,(R Z5092 u84 84),Z976,Z976⟩,⟨(R u71 Z2022 71),Z5694,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7102,Z3321,Z3321⟩⟩,⟨⟨Z459,(R Z4703 u124 124),Z459,Z459⟩,⟨(R u57 Z1239 57),(R Z5213 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6409 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3545,Z7281,Z3545,Z3545⟩⟩,⟨⟨Z599,Z4853,Z599,Z599⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R Z5334 u90 90),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨Z2640,(R Z6814 u44 44),Z2640,Z2640⟩,⟨Z3741,Z7469,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4099,(R Z7695 u28 28),(R u65 Z33 65)⟩,⟨(R u85 (R u65 Z843 65) 85),Z5008,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1898,(R Z5530 u124 124),Z1898,Z1898⟩,⟨(R u128 (R u120 Z2924 120) 128),Z6964,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4387 u107 107),Z7830,(R u71 Z331 71)⟩,⟨(R u85 Z1060 85),(R (R Z5129 u84 84) u107 107),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u57 Z2089 57),Z5726,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z7155,Z3373,Z3373⟩⟩,⟨⟨Z499,(R (R Z4752 u84 84) u90 90),Z499,Z499⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5249 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6733,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3591,Z7305,Z3591,Z3591⟩⟩,⟨⟨(R Z647 u69 69),(R Z4892 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u98 Z1739 98),(R Z5368 u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2660,(R Z6847 u28 28),Z2660,Z2660⟩,⟨Z3794,(R Z7491 u28 28),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4154 u84 84) u107 107),(R (R (R Z7737 u28 28) u31 31) u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,(R Z5034 u124 124),Z884,Z884⟩,⟨Z1927,(R Z5554 u107 107),Z1927,Z1927⟩,⟨(R u121 Z2963 121),(R Z7018 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4506 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z5153 u84 84),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5764,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3422,(R Z7193 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R Z544 u107 107),Z4778,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1381,Z5272,Z1381,Z1381⟩,⟨(R u121 Z2544 121),(R Z6760 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3649,Z7380,Z3649,Z3649⟩⟩,⟨⟨Z689,Z4926,Z689,Z689⟩,⟨Z1767,(R Z5393 u90 90),Z1767,Z1767⟩,⟨Z2686,Z6876,Z2686,Z2686⟩,⟨Z3840,(R Z7530 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,(R Z7761 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z938,(R Z5069 u84 84),Z938,Z938⟩,⟨(R u7 Z1986 7),Z5658,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),(R Z7049 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4606 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z5188 u84 84) u124 124),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R Z5809 u107 107) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3455,(R (R Z7248 u28 28) u31 31),Z3455,Z3455⟩⟩,⟨⟨Z583,Z4807,Z583,Z583⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u31 31) u61 61),(R Z5305 u124 124),(R (R (R (R Z1469 u21 21) u30 30) u31 31) u61 61),(R (R (R (R Z1469 u21 21) u30 30) u31 31) u61 61)⟩,⟨(R u98 Z2596 98),Z6788,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3696,(R Z7419 u44 44),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z740 71),(R Z4948 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1817 u107 107),Z5446,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2757,Z6896,Z2757,Z2757⟩,⟨Z3877,(R (R Z7588 u28 28) u31 31),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4010,Z7624,(R u1 Z12 1)⟩,⟨Z795,Z4992,Z795,Z795⟩,⟨(R u98 Z1860 98),Z5482,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u120 Z2858 120),(R Z6936 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4298 u90 90),Z7818,(R u7 Z314 7)⟩,⟨Z983,(R (R Z5100 u84 84) u124 124),Z983,Z983⟩,⟨(R u48 Z2035 48),(R Z5703 u124 124),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3326,Z7121,Z3326,Z3326⟩⟩,⟨⟨Z466,Z4734,Z466,Z466⟩,⟨(R u57 Z1253 57),(R Z5220 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,Z6716,Z2401,Z2401⟩,⟨Z3551,(R Z7287 u44 44),Z3551,Z3551⟩⟩,⟨⟨Z625,Z4862,Z625,Z625⟩,⟨Z1659,(R Z5352 u90 90),Z1659,Z1659⟩,⟨Z2645,Z6832,Z2645,Z2645⟩,⟨Z3760,Z7474,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4107,Z7713,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z5015,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,Z5536,Z1903,Z1903⟩,⟨(R u57 Z2939 57),Z6970,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4403,(R Z7837 u44 44),(R u7 Z335 7)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5134 u84 84),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u57 Z2097 57),Z5738,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3380,(R Z7163 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z514,(R Z4757 u84 84),Z514,Z514⟩,⟨(R (R Z1364 u28 28) u31 31),Z5254,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z6741,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3596,Z7325,Z3596,Z3596⟩⟩,⟨⟨Z652,(R Z4906 u84 84),Z652,Z652⟩,⟨(R u98 Z1744 98),(R Z5374 u90 90),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2664,(R Z6853 u31 31),Z2664,Z2664⟩,⟨Z3803,Z7499,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z162,(R Z4170 u84 84),(R Z7748 u28 28),Z162⟩,⟨(R (R Z913 u66 66) u84 84),Z5047,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R (R Z1945 u34 34) u46 46),Z5561,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7023 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4539,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u85 Z1108 85),(R (R Z5160 u84 84) u107 107),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u98 Z2177 98),(R Z5777 u124 124),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3428,Z7199,Z3428,Z3428⟩⟩,⟨⟨Z548,(R Z4787 u90 90),Z548,Z548⟩,⟨Z1388,(R Z5279 u107 107),Z1388,Z1388⟩,⟨(R u121 Z2551 121),(R Z6769 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3656,Z7400,Z3656,Z3656⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4931,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1773,(R (R Z5406 u90 90) u124 124),Z1773,Z1773⟩,⟨Z2695,Z6881,Z2695,Z2695⟩,⟨Z3859,Z7549,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z269,(R Z4259 u90 90),(R (R Z7765 u28 28) u44 44),Z269⟩,⟨Z943,(R (R Z5076 u84 84) u90 90),Z943,Z943⟩,⟨(R u7 Z1993 7),Z5667,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7064 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4626,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R Z5197 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R Z5826 u124 124),Z2295,Z2295⟩,⟨Z3489,(R (R Z7253 u28 28) u44 44),Z3489,Z3489⟩⟩,⟨⟨Z587,Z4816,Z587,Z587⟩,⟨(R u85 Z1484 85),(R Z5316 u90 90),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2616,Z6792,Z2616,Z2616⟩,⟨Z3712,Z7439,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z748 71),Z4956,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,(R Z5452 u124 124),Z1828,Z1828⟩,⟨(R u62 Z2777 62),Z6900,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3881,(R (R Z7593 u28 28) u44 44),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4055,(R Z7628 u44 44),(R u1 Z16 1)⟩,⟨(R (R Z808 u96 96) u112 112),Z4997,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1864,Z5495,Z1864,Z1864⟩,⟨(R u120 Z2910 120),(R Z6942 u44 44),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4322,Z7822,(R u71 Z319 71)⟩,⟨(R Z995 u28 28),(R (R Z5106 u84 84) u107 107),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u120 Z2059 120),Z5712,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3341,(R Z7132 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z479,Z4739,Z479,Z479⟩,⟨(R u121 Z1277 121),(R Z5226 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2408 48),Z6724,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3568,Z7292,Z3568,Z3568⟩⟩,⟨⟨Z631,(R Z4868 u107 107),Z631,Z631⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5357 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2649,Z6837,Z2649,Z2649⟩,⟨Z3776,Z7480,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4126 u84 84) u90 90),Z7718,Z88⟩,⟨Z864,(R Z5021 u107 107),Z864,Z864⟩,⟨Z1911,(R Z5542 u107 107),Z1911,Z1911⟩,⟨(R u57 Z2946 57),(R (R Z6992 u28 28) u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4470,(R Z7844 u44 44),(R u7 Z339 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5140 u84 84),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u121 Z2115 121),(R Z5745 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3386,Z7170,Z3386,Z3386⟩⟩,⟨⟨Z519,(R Z4763 u84 84),Z519,Z519⟩,⟨Z1372,Z5260,Z1372,Z1372⟩,⟨Z2507,Z6745,Z2507,Z2507⟩,⟨Z3616,(R Z7355 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z663,(R (R Z4912 u84 84) u107 107),Z663,Z663⟩,⟨(R u98 Z1752 98),(R (R Z5380 u90 90) u124 124),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2669,Z6866,Z2669,Z2669⟩,⟨Z3821,(R Z7518 u44 44),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z185,Z4195,(R Z7752 u28 28),Z185⟩,⟨Z917,(R Z5058 u84 84),Z917,Z917⟩,⟨(R u98 Z1951 98),Z5573,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z3020 57),(R Z7031 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z386,Z4566,Z386,Z386⟩,⟨(R u7 Z1135 7),(R Z5167 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z5790 u107 107),Z2207,Z2207⟩,⟨Z3443,(R Z7217 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z573,(R Z4791 u90 90),Z573,Z573⟩,⟨Z1392,Z5286,Z1392,Z1392⟩,⟨Z2567,Z6776,Z2567,Z2567⟩,⟨Z3670,(R Z7407 u44 44),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z710 7),(R Z4937 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,Z5420,Z1791,Z1791⟩,⟨Z2719,Z6886,Z2719,Z2719⟩,⟨Z3863,(R Z7561 u44 44),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z288,(R Z4270 u90 90),(R Z7777 u31 31),Z288⟩,⟨(R Z964 u84 84),(R (R Z5080 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2007 71),(R Z5674 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7078 u44 44),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4642 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1193 32),(R Z5202 u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5853,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3503,(R Z7262 u31 31),Z3503,Z3503⟩⟩,⟨⟨Z591,Z4841,Z591,Z591⟩,⟨Z1590,(R Z5321 u90 90),Z1590,Z1590⟩,⟨Z2625,Z6799,Z2625,Z2625⟩,⟨Z3718,(R Z7447 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z758,Z4961,Z758,Z758⟩,⟨(R u98 Z1846 98),Z5459,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u62 Z2790 62),(R Z6913 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3885,(R Z7598 u31 31),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R Z7690 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z5003 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z5524,Z1885,Z1885⟩,⟨(R u120 Z2914 120),(R Z6950 u31 31),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4375,Z7826,(R u71 Z327 71)⟩,⟨(R u85 Z1053 85),(R Z5111 u84 84),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u120 Z2075 120),(R Z5719 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3355,(R Z7140 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4746,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1296,Z5231,Z1296,Z1296⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6728,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3574,Z7300,Z3574,Z3574⟩⟩,⟨⟨Z638,Z4877,Z638,Z638⟩,⟨(R u65 Z1700 65),(R Z5363 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,(R Z6843 u28 28),Z2656,Z2656⟩,⟨Z3784,Z7486,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4142 u84 84),(R Z7728 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,(R (R Z5027 u107 107) u124 124),Z876,Z876⟩,⟨(R Z1921 u69 69),Z5547,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2956 121),(R Z6998 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4490,(R Z7851 u44 44),(R u7 Z343 7)⟩,⟨Z1092,(R (R Z5146 u84 84) u124 124),Z1092,Z1092⟩,⟨(R u121 Z2128 121),(R Z5756 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,Z7181,Z3413,Z3413⟩⟩,⟨⟨Z531,Z4770,Z531,Z531⟩,⟨Z1376,(R Z5266 u124 124),Z1376,Z1376⟩,⟨(R u121 Z2535 121),Z6751,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R Z7360 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4917 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R Z5386 u90 90) u107 107),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2676,Z6871,Z2676,Z2676⟩,⟨Z3830,(R Z7526 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4211,(R Z7756 u28 28),(R (R Z191 u66 66) u84 84)⟩,⟨Z926,(R Z5063 u84 84),Z926,Z926⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5582 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7040,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z395 1),Z4575,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1161 71),(R Z5179 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u44 44),(R Z5802 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3449,Z7225,Z3449,Z3449⟩⟩,⟨⟨Z579,(R (R Z4797 u90 90) u124 124),Z579,Z579⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z5298,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R Z2584 u34 34),(R Z6783 u28 28),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3677,(R Z7413 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4943 u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u107 107),Z5427,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2741 u21 21) u61 61),(R Z6891 u28 28),(R (R Z2741 u21 21) u61 61),(R (R Z2741 u21 21) u61 61)⟩,⟨Z3873,Z7581,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4278 u90 90) u107 107),(R (R Z7783 u31 31) u44 44),(R (R Z295 u66 66) u69 69)⟩,⟨Z969,(R (R (R Z5086 u84 84) u90 90) u124 124),Z969,Z969⟩,⟨(R u71 Z2016 71),Z5681,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7090,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z450,Z4679,Z450,Z450⟩,⟨(R u120 Z1212 120),Z5208,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2334,Z6029,Z2334,Z2334⟩,⟨Z3512,Z7275,Z3512,Z3512⟩⟩,⟨⟨Z595,(R Z4847 u124 124),Z595,Z595⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5329 u90 90),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2633,Z6807,Z2633,Z2633⟩,⟨Z3735,(R Z7451 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u32 Z770 32),Z4969,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1851,Z5467,Z1851,Z1851⟩,⟨Z2838,(R Z6922 u28 28),Z2838,Z2838⟩,⟨Z3931,Z7612,Z3931,Z3931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3986 u90 90),Z7621,(R u1 Z5 1)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4975,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u98 Z1857 98),(R Z5476 u107 107),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u120 Z2854 120),Z6932,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4291 u90 90),(R (R Z7792 u31 31) u44 44),(R u7 Z308 7)⟩,⟨Z977,(R Z5094 u84 84),Z977,Z977⟩,⟨(R u71 Z2023 71),(R Z5696 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,Z7104,Z3322,Z3322⟩⟩,⟨⟨Z460,(R Z4713 u124 124),Z460,Z460⟩,⟨(R u57 Z1242 57),Z5214,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6713,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3546,(R Z7283 u44 44),Z3546,Z3546⟩⟩,⟨⟨Z609,Z4854,Z609,Z609⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R Z5335 u90 90),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨Z2642,Z6815,Z2642,Z2642⟩,⟨Z3756,(R Z7470 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4102,(R Z7698 u31 31),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u65 Z845 65),(R Z5010 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z5532,Z1899,Z1899⟩,⟨(R u120 (R Z2927 u118 118) 120),Z6965,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4391,Z7831,(R u71 Z332 71)⟩,⟨(R u85 Z1062 85),(R Z5130 u84 84),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u57 Z2091 57),Z5727,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3375,Z7156,Z3375,Z3375⟩⟩,⟨⟨Z500,(R Z4753 u84 84),Z500,Z500⟩,⟨Z1341,Z5250,Z1341,Z1341⟩,⟨(R (R Z2453 u107 107) u127 127),Z6735,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3593,Z7313,Z3593,Z3593⟩⟩,⟨⟨(R Z649 u69 69),(R Z4899 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u98 Z1740 98),(R Z5369 u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2661,(R Z6849 u31 31),Z2661,Z2661⟩,⟨Z3795,Z7494,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,(R Z4159 u84 84),(R (R Z7738 u28 28) u31 31),Z141⟩,⟨Z887,Z5042,Z887,Z887⟩,⟨Z1928,(R Z5555 u107 107),Z1928,Z1928⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7019,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4518 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1102 u30 30),(R (R Z5155 u84 84) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),(R Z5766 u124 124),(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,⟨Z3424,Z7195,Z3424,Z3424⟩⟩,⟨⟨(R Z545 u107 107),(R Z4782 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1384,Z5273,Z1384,Z1384⟩,⟨(R u121 Z2547 121),Z6761,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z7381,Z3651,Z3651⟩⟩,⟨⟨(R Z700 u110 110),Z4927,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1768,(R (R Z5395 u90 90) u124 124),Z1768,Z1768⟩,⟨(R Z2689 u56 56),(R Z6878 u44 44),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3841,(R Z7532 u31 31),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z247,Z4235,(R Z7762 u28 28),Z247⟩,⟨Z940,(R (R Z5071 u84 84) u124 124),Z940,Z940⟩,⟨(R u7 Z1987 7),Z5659,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),Z7051,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4607 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5193 u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z5812 u107 107) u124 124),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3456,(R Z7250 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z584,Z4809,Z584,Z584⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5308 u124 124),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u98 Z2602 98),(R Z6789 u44 44),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3707,Z7421,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4950 u90 90) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,Z5448,Z1818,Z1818⟩,⟨(R u85 Z2761 85),(R Z6897 u44 44),(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3878,(R Z7590 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4014 u107 107),Z7625,(R u1 Z13 1)⟩,⟨(R Z805 u96 96),(R Z4993 u107 107),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1861,Z5483,Z1861,Z1861⟩,⟨Z2863,Z6939,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4306 u90 90) u124 124),(R Z7819 u44 44),(R u7 Z315 7)⟩,⟨Z986,(R Z5103 u84 84),Z986,Z986⟩,⟨(R u48 Z2041 48),(R Z5708 u107 107),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3333,Z7123,Z3333,Z3333⟩⟩,⟨⟨Z467,(R Z4735 u90 90),Z467,Z467⟩,⟨(R u57 Z1254 57),Z5223,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2402 48),Z6718,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3563,(R Z7288 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z626,Z4863,Z626,Z626⟩,⟨(R u1 Z1672 1),(R Z5353 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,Z6834,Z2646,Z2646⟩,⟨Z3762,(R Z7475 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4114 u124 124),(R Z7714 u44 44),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z5016,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,Z5537,Z1905,Z1905⟩,⟨(R u57 Z2940 57),Z6985,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4407,(R Z7838 u44 44),(R u7 Z336 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5136 u84 84) u124 124),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u57 Z2099 57),Z5739,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3382,Z7165,Z3382,Z3382⟩⟩,⟨⟨Z515,(R Z4758 u84 84),Z515,Z515⟩,⟨(R Z1365 u28 28),(R Z5256 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6742,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3613,Z7346,Z3613,Z3613⟩⟩,⟨⟨Z653,(R Z4907 u84 84),Z653,Z653⟩,⟨(R u98 Z1746 98),(R Z5376 u90 90),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2665,(R Z6854 u31 31),Z2665,Z2665⟩,⟨Z3805,(R Z7512 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4182 u84 84) u124 124),(R Z7749 u28 28),Z163⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5049 u124 124),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1946 u34 34) u46 46),Z5562,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7025,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4546 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R (R Z5161 u84 84) u107 107),Z1114,Z1114⟩,⟨(R (R Z2185 u110 110) u122 122),Z5779,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3430,Z7200,Z3430,Z3430⟩⟩,⟨⟨Z551,(R Z4788 u90 90),Z551,Z551⟩,⟨Z1389,(R Z5280 u107 107),Z1389,Z1389⟩,⟨Z2560,Z6773,Z2560,Z2560⟩,⟨Z3658,(R Z7402 u31 31),Z3658,Z3658⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4932,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1787,(R Z5408 u90 90),Z1787,Z1787⟩,⟨(R u120 Z2698 120),Z6882,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3860,Z7550,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z270,(R Z4265 u90 90),(R Z7766 u28 28),Z270⟩,⟨Z954,(R (R Z5077 u84 84) u90 90),Z954,Z954⟩,⟨(R u7 Z1995 7),Z5668,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7072 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4627,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z5198 u90 90),Z1182,Z1182⟩,⟨Z2310,Z5828,Z2310,Z2310⟩,⟨Z3495,(R Z7254 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z588,(R Z4817 u107 107),Z588,Z588⟩,⟨(R u85 Z1487 85),(R Z5317 u90 90),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2619,Z6793,Z2619,Z2619⟩,⟨Z3713,Z7442,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z749 71),(R Z4957 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1837,Z5454,Z1837,Z1837⟩,⟨(R u62 Z2780 62),(R Z6907 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3882,(R Z7594 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4059 u90 90),Z7630,(R u1 Z17 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z4998,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1869,(R Z5497 u124 124),Z1869,Z1869⟩,⟨(R u120 Z2911 120),Z6944,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4327,(R Z7823 u44 44),(R u71 Z320 71)⟩,⟨(R Z996 u28 28),(R Z5107 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u120 Z2062 120),Z5713,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3351,(R (R Z7133 u28 28) u44 44),Z3351,Z3351⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z4740,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u121 Z1279 121),Z5227,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6725,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3569,Z7293,Z3569,Z3569⟩⟩,⟨⟨Z632,(R Z4870 u107 107),Z632,Z632⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5358 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2651,(R (R Z6839 u28 28) u31 31),Z2651,Z2651⟩,⟨Z3778,Z7481,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4127 u84 84) u90 90),(R Z7723 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z865,(R Z5023 u107 107),Z865,Z865⟩,⟨Z1914,Z5543,Z1914,Z1914⟩,⟨(R u57 Z2947 57),(R Z6994 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4474,Z7846,(R u7 Z340 7)⟩,⟨Z1076,(R Z5142 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z5748 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,Z7172,Z3388,Z3388⟩⟩,⟨⟨Z520,(R Z4764 u84 84),Z520,Z520⟩,⟨Z1373,Z5262,Z1373,Z1373⟩,⟨(R u57 Z2509 57),Z6746,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,(R Z7356 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4913 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 Z1755 98),(R (R Z5382 u90 90) u107 107),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2670,Z6867,Z2670,Z2670⟩,⟨Z3823,Z7520,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4199,(R Z7753 u28 28),(R (R Z188 u66 66) u84 84)⟩,⟨Z919,(R Z5059 u84 84),Z919,Z919⟩,⟨Z1954,(R Z5575 u124 124),Z1954,Z1954⟩,⟨(R u57 Z3021 57),(R Z7032 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,Z4567,Z387,Z387⟩,⟨(R u7 Z1139 7),(R Z5168 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2209,(R Z5791 u107 107),Z2209,Z2209⟩,⟨Z3445,Z7220,Z3445,Z3445⟩⟩,⟨⟨Z575,(R Z4793 u90 90),Z575,Z575⟩,⟨Z1393,Z5287,Z1393,Z1393⟩,⟨Z2573,Z6779,Z2573,Z2573⟩,⟨Z3671,Z7408,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z714 7),(R Z4940 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1792,Z5423,Z1792,Z1792⟩,⟨Z2722,Z6887,Z2722,Z2722⟩,⟨Z3864,(R Z7562 u44 44),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z289,(R Z4271 u90 90),(R (R Z7778 u31 31) u44 44),Z289⟩,⟨(R Z966 u84 84),(R (R Z5082 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2010 71),(R Z5675 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7079,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4643 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1196 32),(R Z5203 u90 90),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5855 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,Z7272,Z3505,Z3505⟩⟩,⟨⟨Z592,Z4843,Z592,Z592⟩,⟨Z1591,(R Z5322 u90 90),Z1591,Z1591⟩,⟨Z2626,Z6801,Z2626,Z2626⟩,⟨Z3719,(R Z7448 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u32 Z761 32),Z4962,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u98 Z1847 98),Z5460,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u62 Z2792 62),Z6915,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3886,(R (R Z7601 u31 31) u44 44),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4086 u107 107),(R Z7692 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z5004,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,Z5526,Z1893,Z1893⟩,⟨(R u128 (R u120 Z2921 120) 128),Z6954,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4379,(R Z7827 u44 44),(R u71 Z328 71)⟩,⟨(R u85 Z1054 85),(R (R Z5113 u84 84) u124 124),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z2078 u112 112),(R Z5720 u107 107),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3357,(R (R Z7141 u31 31) u44 44),Z3357,Z3357⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4747,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5233 u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6729,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3575,Z7301,Z3575,Z3575⟩⟩,⟨⟨Z641,Z4879,Z641,Z641⟩,⟨(R u65 Z1701 65),(R (R Z5364 u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,(R (R Z6844 u28 28) u44 44),Z2657,Z2657⟩,⟨Z3787,Z7487,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4147 u84 84),(R (R Z7734 u28 28) u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨Z877,Z5030,Z877,Z877⟩,⟨(R Z1922 u69 69),(R Z5549 u124 124),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2957 121),(R Z6999 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4494,Z7852,(R u7 Z344 7)⟩,⟨Z1095,(R (R Z5148 u84 84) u107 107),Z1095,Z1095⟩,⟨(R Z2131 u107 107),(R Z5757 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3415,Z7182,Z3415,Z3415⟩⟩,⟨⟨Z540,Z4773,Z540,Z540⟩,⟨Z1377,(R Z5268 u107 107),Z1377,Z1377⟩,⟨(R u121 Z2538 121),(R Z6754 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3644,(R Z7367 u31 31),Z3644,Z3644⟩⟩,⟨⟨Z679,(R (R Z4919 u84 84) u124 124),Z679,Z679⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2680,Z6872,Z2680,Z2680⟩,⟨Z3833,(R (R Z7527 u28 28) u44 44),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4215,(R Z7757 u28 28),(R Z192 u84 84)⟩,⟨Z928,(R (R Z5064 u84 84) u107 107),Z928,Z928⟩,⟨Z1977,(R Z5654 u107 107),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7043 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4582 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),(R (R Z5181 u84 84) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2283,(R Z5803 u107 107),Z2283,Z2283⟩,⟨Z3451,Z7241,Z3451,Z3451⟩⟩,⟨⟨Z580,Z4801,Z580,Z580⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5299,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R Z2585 u34 34),(R Z6784 u31 31),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3689,(R Z7414 u31 31),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z733 71),(R Z4944 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1814,Z5443,Z1814,Z1814⟩,⟨(R (R Z2743 u21 21) u61 61),(R Z6892 u31 31),(R (R Z2743 u21 21) u61 61),(R (R Z2743 u21 21) u61 61)⟩,⟨Z3874,Z7583,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4282 u90 90),(R (R Z7787 u31 31) u44 44),(R (R Z296 u66 66) u69 69)⟩,⟨Z971,(R Z5088 u84 84),Z971,Z971⟩,⟨(R u71 Z2018 71),Z5683,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,Z7096,Z3317,Z3317⟩⟩,⟨⟨Z452,(R Z4687 u124 124),Z452,Z452⟩,⟨(R u120 Z1224 120),Z5210,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2336,Z6041,Z2336,Z2336⟩,⟨Z3528,Z7276,Z3528,Z3528⟩⟩,⟨⟨Z596,Z4849,Z596,Z596⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5330 u90 90),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2634,(R Z6808 u28 28),Z2634,Z2634⟩,⟨Z3737,(R Z7454 u31 31),Z3737,Z3737⟩⟩,⟨⟨(R u48 Z771 48),(R Z4970 u107 107),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1852,Z5468,Z1852,Z1852⟩,⟨(R u63 Z2842 63),Z6925,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z3939 u107 107),Z7613,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3987 u90 90),Z7622,(R u1 Z6 1)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z4977 u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u98 Z1858 98),(R Z5477 u107 107),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u120 Z2855 120),Z6933,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4294 u90 90),(R Z7794 u31 31),(R u7 Z309 7)⟩,⟨Z980,(R Z5096 u84 84),Z980,Z980⟩,⟨Z2024,Z5698,Z2024,Z2024⟩,⟨Z3323,Z7105,Z3323,Z3323⟩⟩,⟨⟨Z461,(R Z4715 u124 124),Z461,Z461⟩,⟨(R u57 Z1248 57),Z5216,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6714,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3547,Z7284,Z3547,Z3547⟩⟩,⟨⟨Z620,(R Z4857 u124 124),Z620,Z620⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5336 u90 90),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2643,Z6816,Z2643,Z2643⟩,⟨Z3758,Z7471,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4103,(R (R Z7701 u31 31) u44 44),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5012 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,(R Z5533 u107 107),Z1900,Z1900⟩,⟨(R u57 Z2933 57),Z6966,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4399,Z7834,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u85 Z1064 85),(R Z5132 u84 84),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u57 Z2093 57),Z5728,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3376,Z7158,Z3376,Z3376⟩⟩,⟨⟨Z503,(R Z4754 u84 84),Z503,Z503⟩,⟨Z1355,Z5252,Z1355,Z1355⟩,⟨(R u48 Z2463 48),Z6737,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3594,Z7314,Z3594,Z3594⟩⟩,⟨⟨(R Z650 u69 69),(R Z4904 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u98 Z1741 98),(R (R Z5371 u90 90) u124 124),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2662,(R Z6851 u31 31),Z2662,Z2662⟩,⟨Z3799,Z7496,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z156,(R Z4166 u84 84),(R (R Z7739 u28 28) u31 31),Z156⟩,⟨Z897,Z5043,Z897,Z897⟩,⟨Z1934,(R (R Z5557 u107 107) u124 124),Z1934,Z1934⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7020,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4531,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u85 Z1103 85),(R (R Z5157 u84 84) u107 107),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u98 Z2164 98),Z5774,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3425,Z7197,Z3425,Z3425⟩⟩,⟨⟨Z546,(R Z4784 u90 90),Z546,Z546⟩,⟨Z1385,(R Z5275 u124 124),Z1385,Z1385⟩,⟨(R u121 Z2548 121),Z6762,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3653,(R Z7392 u44 44),Z3653,Z3653⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4928 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1770,(R Z5403 u90 90),Z1770,Z1770⟩,⟨(R Z2691 u56 56),(R Z6879 u44 44),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3854,Z7547,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z267,(R Z4247 u124 124),(R (R Z7763 u28 28) u44 44),Z267⟩,⟨Z941,(R (R Z5073 u84 84) u90 90),Z941,Z941⟩,⟨(R u7 Z1990 7),(R Z5661 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7058 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4614 u107 107) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z5194 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z5823,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3458,(R Z7251 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z585,(R Z4811 u124 124),Z585,Z585⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u31 31) u61 61),(R Z5313 u90 90),(R (R (R (R Z1471 u21 21) u30 30) u31 31) u61 61),(R (R (R (R Z1471 u21 21) u30 30) u31 31) u61 61)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6790,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3708,(R Z7434 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z745 71),Z4954,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,Z5449,Z1824,Z1824⟩,⟨(R u85 Z2764 85),Z6898,(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3879,(R Z7591 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4031,Z7626,(R u1 Z14 1)⟩,⟨(R Z806 u112 112),Z4994,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1862,(R Z5486 u124 124),Z1862,Z1862⟩,⟨(R Z2877 u127 127),Z6940,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4307 u90 90) u124 124),Z7820,(R u7 Z316 7)⟩,⟨Z989,(R Z5104 u84 84),Z989,Z989⟩,⟨(R u48 Z2048 48),Z5709,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3337,Z7126,Z3337,Z3337⟩⟩,⟨⟨Z470,Z4736,Z470,Z470⟩,⟨(R u121 Z1274 121),Z5224,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6720,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3564,(R Z7289 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z628,Z4864,Z628,Z628⟩,⟨(R u1 Z1677 1),(R (R Z5354 u90 90) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2647,(R Z6835 u44 44),Z2647,Z2647⟩,⟨Z3763,Z7477,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4115 u124 124),Z7715,(R u1 Z41 1)⟩,⟨(R u85 (R u65 Z854 65) 85),Z5017,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1908,Z5538,Z1908,Z1908⟩,⟨(R u57 Z2941 57),Z6989,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4414 u124 124),Z7842,(R u7 Z337 7)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5138 u84 84),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u57 Z2100 57),(R Z5741 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3384,Z7166,Z3384,Z3384⟩⟩,⟨⟨Z517,(R (R Z4759 u84 84) u107 107),Z517,Z517⟩,⟨Z1369,Z5258,Z1369,Z1369⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6743,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3614,Z7347,Z3614,Z3614⟩⟩,⟨⟨Z654,(R Z4909 u84 84),Z654,Z654⟩,⟨(R u98 Z1749 98),(R Z5377 u90 90),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2666,Z6864,Z2666,Z2666⟩,⟨Z3806,Z7515,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4183 u84 84) u124 124),(R (R Z7750 u28 28) u44 44),Z164⟩,⟨(R (R Z915 u66 66) u90 90),(R Z5052 u124 124),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R (R Z1949 u34 34) u46 46),(R Z5564 u124 124),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨Z3018,Z7028,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),(R Z4547 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5163 u84 84) u107 107) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2202,(R Z5781 u124 124),Z2202,Z2202⟩,⟨Z3437,Z7210,Z3437,Z3437⟩⟩,⟨⟨Z557,(R Z4789 u90 90),Z557,Z557⟩,⟨Z1390,(R Z5281 u107 107),Z1390,Z1390⟩,⟨Z2561,Z6774,Z2561,Z2561⟩,⟨Z3661,Z7404,Z3661,Z3661⟩⟩,⟨⟨Z705,Z4933,Z705,Z705⟩,⟨Z1788,(R (R Z5410 u90 90) u124 124),Z1788,Z1788⟩,⟨(R u120 Z2704 120),Z6884,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3861,(R Z7557 u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z271,(R Z4266 u90 90),(R Z7768 u28 28),Z271⟩,⟨Z958,(R (R Z5078 u84 84) u90 90),Z958,Z958⟩,⟨(R u7 Z1996 7),(R Z5670 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7075,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4631,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1184 32),(R (R Z5199 u90 90) u107 107),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5830 u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,(R Z7255 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z589,Z4820,Z589,Z589⟩,⟨(R u85 Z1490 85),(R (R Z5318 u90 90) u107 107),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2620,Z6795,Z2620,Z2620⟩,⟨Z3715,(R (R Z7444 u28 28) u31 31),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z751 71),Z4958,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z5455 u107 107),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u62 Z2781 62),Z6910,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3883,(R Z7595 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4067,Z7631,(R u1 Z18 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5000 u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1871,(R Z5504 u124 124),Z1871,Z1871⟩,⟨(R u128 (R u120 Z2912 120) 128),Z6946,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4335 u107 107),Z7824,(R u71 Z321 71)⟩,⟨(R u85 Z1050 85),(R Z5109 u84 84),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u120 Z2068 120),(R Z5715 u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3352,(R Z7134 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z488 u66 66),Z4743,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u121 Z1280 121),Z5229,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6726,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3570,(R Z7297 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z635,(R Z4871 u107 107),Z635,Z635⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5359 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2652,(R Z6841 u28 28),Z2652,Z2652⟩,⟨Z3780,(R Z7483 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4134 u84 84),Z7725,(R u7 (R u1 Z99 1) 7)⟩,⟨Z869,(R Z5024 u107 107),Z869,Z869⟩,⟨(R Z1919 u69 69),Z5545,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6996 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4478 u107 107),(R Z7849 u44 44),(R u7 Z341 7)⟩,⟨Z1088,(R Z5143 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R Z5753 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3390,(R Z7178 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z522,(R (R Z4766 u84 84) u124 124),Z522,Z522⟩,⟨Z1374,Z5263,Z1374,Z1374⟩,⟨(R u57 Z2512 57),Z6747,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R (R Z7358 u28 28) u44 44),Z3619,Z3619⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4915 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R Z5384 u90 90) u107 107),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2674,Z6869,Z2674,Z2674⟩,⟨Z3824,(R (R Z7522 u28 28) u31 31),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4206,(R Z7754 u28 28),(R Z189 u66 66)⟩,⟨Z922,(R Z5061 u84 84),Z922,Z922⟩,⟨(R u98 Z1957 98),Z5577,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3022 57),Z7034,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4571,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R (R Z5170 u84 84) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2210 u44 44),(R Z5792 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3446,Z7222,Z3446,Z3446⟩⟩,⟨⟨Z576,(R Z4794 u90 90),Z576,Z576⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5288,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R Z2581 u34 34),Z6780,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3672,Z7409,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z716 7),(R Z4941 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,Z5425,Z1794,Z1794⟩,⟨Z2725,Z6888,Z2725,Z2725⟩,⟨Z3866,Z7564,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z293,(R Z4274 u90 90),(R Z7779 u31 31),Z293⟩,⟨(R Z967 u84 84),(R (R Z5083 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2012 71),(R Z5676 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7080,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,Z4674,Z436,Z436⟩,⟨(R u32 Z1199 32),(R Z5204 u90 90),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R Z2321 u61 61),(R Z5858 u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3506,Z7273,Z3506,Z3506⟩⟩,⟨⟨Z593,Z4844,Z593,Z593⟩,⟨(R Z1600 u96 96),(R Z5323 u90 90),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2629,(R Z6802 u44 44),Z2629,Z2629⟩,⟨Z3722,(R (R Z7449 u28 28) u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u48 Z762 48),Z4967,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u98 Z1848 98),(R Z5462 u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2825,Z6918,Z2825,Z2825⟩,⟨Z3895,(R Z7602 u31 31),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R (R Z7693 u28 28) u44 44),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),Z5006,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1894,Z5527,Z1894,Z1894⟩,⟨(R u128 (R u120 Z2922 120) 128),Z6960,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4383,(R Z7828 u44 44),(R u71 Z329 71)⟩,⟨(R u85 Z1056 85),(R Z5127 u84 84),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z2083,(R Z5721 u107 107),Z2083,Z2083⟩,⟨Z3359,Z7153,Z3359,Z3359⟩⟩,⟨⟨Z493,(R Z4749 u124 124),Z493,Z493⟩,⟨(R (R Z1311 u28 28) u30 30),Z5247,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6731,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3579,(R Z7303 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z644,(R Z4881 u124 124),Z644,Z644⟩,⟨(R u65 Z1703 65),(R Z5365 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z6845 u28 28),Z2658,Z2658⟩,⟨Z3789,Z7488,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4150 u84 84),(R (R Z7735 u28 28) u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨Z879,Z5031,Z879,Z879⟩,⟨(R Z1923 u69 69),(R Z5551 u107 107),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u121 Z2961 121),(R Z7002 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4495,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1097 u21 21) u30 30),(R Z5149 u84 84),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨Z2136,(R (R Z5759 u107 107) u124 124),Z2136,Z2136⟩,⟨Z3417,(R Z7184 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R Z541 u107 107),Z4774,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1378,Z5269,Z1378,Z1378⟩,⟨(R u121 Z2541 121),Z6757,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z7377,Z3645,Z3645⟩⟩,⟨⟨Z680,(R Z4921 u90 90),Z680,Z680⟩,⟨(R u98 (R Z1764 u66 66) 98),(R Z5391 u90 90),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2681,(R Z6874 u44 44),Z2681,Z2681⟩,⟨Z3835,(R Z7528 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4223,(R (R Z7759 u28 28) u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨Z932,(R Z5065 u84 84),Z932,Z932⟩,⟨(R u7 Z1981 7),Z5655,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z7046,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4590 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5183 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z5805 u107 107) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3452,Z7243,Z3452,Z3452⟩⟩,⟨⟨Z581,Z4802,Z581,Z581⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5301 u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R Z2586 u34 34),Z6786,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3690,Z7416,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z736 71),(R Z4946 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1815 u107 107),Z5444,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2744 u21 21) u61 61),Z6894,(R (R Z2744 u21 21) u61 61),(R (R Z2744 u21 21) u61 61)⟩,⟨Z3875,(R Z7584 u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4283 u90 90),(R Z7788 u31 31),(R (R Z298 u66 66) u69 69)⟩,⟨Z973,(R Z5090 u84 84),Z973,Z973⟩,⟨(R u71 Z2019 71),(R Z5685 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R Z7097 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z453,Z4695,Z453,Z453⟩,⟨(R (R Z1229 u84 84) u96 96),Z5211,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2339,Z6081,Z2339,Z2339⟩,⟨Z3531,Z7278,Z3531,Z3531⟩⟩,⟨⟨Z597,(R Z4850 u107 107),Z597,Z597⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5331 u90 90) u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2635,Z6811,Z2635,Z2635⟩,⟨Z3738,(R (R Z7457 u31 31) u44 44),Z3738,Z3738⟩⟩,⟨⟨(R u32 Z772 32),Z4971,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1854,Z5469,Z1854,Z1854⟩,⟨(R u63 Z2843 63),Z6926,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R Z3967 u124 124),(R Z7614 u44 44),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4002,(R Z7623 u44 44),(R u1 Z7 1)⟩,⟨Z785,Z4991,Z785,Z785⟩,⟨(R u98 Z1859 98),(R (R Z5479 u107 107) u124 124),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u120 Z2857 120),Z6935,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4295 u90 90),(R Z7795 u31 31),(R u7 Z312 7)⟩,⟨Z982,(R Z5097 u84 84),Z982,Z982⟩,⟨Z2030,(R Z5700 u124 124),Z2030,Z2030⟩,⟨Z3325,(R Z7118 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z462,(R Z4733 u84 84),Z462,Z462⟩,⟨(R u57 Z1250 57),Z5218,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2347 u125 125),Z6715,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3550,Z7285,Z3550,Z3550⟩⟩,⟨⟨Z621,Z4860,Z621,Z621⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z5338 u90 90) u124 124),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2644,(R Z6829 u28 28),Z2644,Z2644⟩,⟨Z3759,Z7472,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4106,(R Z7703 u31 31),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z849 65) 85),Z5013,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1902,Z5534,Z1902,Z1902⟩,⟨(R u57 Z2935 57),Z6969,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z334,Z4402,Z7835,Z334⟩,⟨(R u85 Z1067 85),(R Z5133 u84 84),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u57 Z2095 57),(R Z5730 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3378,Z7161,Z3378,Z3378⟩⟩,⟨⟨Z512,(R Z4756 u84 84),Z512,Z512⟩,⟨(R (R Z1363 u28 28) u31 31),Z5253,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z6738 u28 28),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3595,(R Z7322 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4905 u84 84) u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u98 Z1743 98),(R (R Z5373 u90 90) u107 107),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2663,(R (R Z6852 u31 31) u44 44),Z2663,Z2663⟩,⟨Z3801,(R Z7497 u44 44),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z161,(R Z4167 u84 84),(R (R Z7740 u28 28) u31 31),Z161⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5045 u124 124),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1940,Z5560,Z1940,Z1940⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7021,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4535,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u85 Z1105 85),(R (R Z5159 u84 84) u107 107),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u98 Z2171 98),Z5775,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3427,(R Z7198 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z547,(R Z4785 u90 90),Z547,Z547⟩,⟨Z1386,(R Z5277 u107 107),Z1386,Z1386⟩,⟨(R u121 Z2550 121),Z6764,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3654,Z7398,Z3654,Z3654⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4929,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1771,(R Z5404 u90 90),Z1771,Z1771⟩,⟨(R u120 Z2693 120),(R Z6880 u44 44),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3858,(R Z7548 u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z268,(R Z4255 u90 90),(R (R Z7764 u28 28) u44 44),Z268⟩,⟨Z942,(R (R Z5074 u84 84) u90 90),Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z5663 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7062,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4615 u107 107) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5196 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2294 u112 112) u124 124),Z5824,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3488,(R Z7252 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z586,Z4815,Z586,Z586⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z5315 u90 90),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2613,Z6791,Z2613,Z2613⟩,⟨Z3710,Z7437,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z746 71),Z4955,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,Z5450,Z1825,Z1825⟩,⟨(R (R Z2766 u118 118) u125 125),Z6899,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3880,(R Z7592 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4042 u124 124),(R Z7627 u44 44),(R u1 Z15 1)⟩,⟨(R (R Z807 u96 96) u112 112),Z4996,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1863,Z5494,Z1863,Z1863⟩,⟨(R u128 (R u120 Z2909 120) 128),Z6941,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4315,Z7821,(R u7 Z317 7)⟩,⟨(R Z992 u28 28),(R Z5105 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2053 u56 56),Z5711,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3339,(R Z7130 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z473,Z4737,Z473,Z473⟩,⟨(R u121 Z1276 121),Z5225,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6721 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3566,Z7290,Z3566,Z3566⟩⟩,⟨⟨Z629,(R Z4866 u124 124),Z629,Z629⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5355 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2648,Z6836,Z2648,Z2648⟩,⟨Z3764,(R Z7479 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4123 u84 84),Z7716,(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z5019 u124 124),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1909,(R Z5540 u124 124),Z1909,Z1909⟩,⟨(R u57 Z2945 57),Z6990,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4415 u124 124),(R Z7843 u44 44),(R u7 Z338 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5139 u84 84) u107 107),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u57 Z2102 57),Z5743,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3385,(R Z7167 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z518,(R Z4762 u84 84),Z518,Z518⟩,⟨Z1370,(R Z5259 u107 107),Z1370,Z1370⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z6744 u44 44),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3615,(R (R Z7353 u28 28) u31 31),Z3615,Z3615⟩⟩,⟨⟨Z657,(R Z4911 u84 84),Z657,Z657⟩,⟨(R u98 Z1750 98),(R Z5378 u90 90),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2668,(R Z6865 u44 44),Z2668,Z2668⟩,⟨Z3818,Z7517,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z166,(R Z4191 u90 90),(R Z7751 u28 28),Z166⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5057 u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1950 u34 34) u46 46),Z5572,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7029,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4554 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,(R Z5166 u84 84),Z1129,Z1129⟩,⟨Z2204,(R Z5784 u124 124),Z2204,Z2204⟩,⟨Z3441,(R Z7211 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4790 u90 90) u107 107),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1391,(R (R Z5283 u107 107) u124 124),Z1391,Z1391⟩,⟨Z2564,(R Z6775 u44 44),Z2564,Z2564⟩,⟨Z3663,Z7406,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z707 7),(R Z4935 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1790,(R (R Z5413 u90 90) u124 124),Z1790,Z1790⟩,⟨(R (R Z2716 u84 84) u124 124),Z6885,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3862,Z7559,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z287,(R Z4267 u90 90),(R Z7776 u31 31),Z287⟩,⟨Z961,(R (R (R Z5079 u84 84) u90 90) u107 107),Z961,Z961⟩,⟨(R u7 Z1997 7),(R Z5672 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3188 62),Z7077,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4635,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1187 32),(R Z5200 u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5833 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,(R (R Z7261 u31 31) u44 44),Z3501,Z3501⟩⟩,⟨⟨Z590,(R Z4824 u124 124),Z590,Z590⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5319 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2623,(R Z6796 u28 28),Z2623,Z2623⟩,⟨Z3716,(R Z7446 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z754,Z4960,Z754,Z754⟩,⟨(R u98 Z1845 98),Z5458,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u62 Z2789 62),Z6912,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3884,(R Z7596 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R (R Z7688 u28 28) u31 31),(R u65 Z25 65)⟩,⟨Z811,Z5002,Z811,Z811⟩,⟨Z1879,(R Z5523 u107 107),Z1879,Z1879⟩,⟨(R u128 (R u120 Z2913 120) 128),Z6948,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4374,Z7825,(R u71 Z322 71)⟩,⟨(R u85 Z1051 85),(R Z5110 u84 84),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u120 Z2072 120),(R Z5717 u107 107),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3353,(R Z7135 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4745,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R Z1282 u90 90),Z5230,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 Z2413 63),(R Z6727 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3572,(R Z7298 u31 31),Z3572,Z3572⟩⟩,⟨⟨Z637,(R (R Z4874 u107 107) u124 124),Z637,Z637⟩,⟨(R u65 Z1698 65),(R (R Z5361 u90 90) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,(R Z6842 u28 28),Z2655,Z2655⟩,⟨Z3782,(R Z7484 u44 44),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4135 u84 84),(R Z7727 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,(R Z5025 u107 107),Z875,Z875⟩,⟨(R Z1920 u69 69),Z5546,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u121 Z2955 121),(R (R Z6997 u28 28) u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4482,(R Z7850 u44 44),(R u7 Z342 7)⟩,⟨Z1089,(R Z5144 u84 84),Z1089,Z1089⟩,⟨(R u121 Z2126 121),(R Z5755 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3412,(R Z7179 u31 31),Z3412,Z3412⟩⟩,⟨⟨Z525,(R Z4768 u90 90),Z525,Z525⟩,⟨Z1375,Z5264,Z1375,Z1375⟩,⟨(R u57 Z2518 57),Z6749,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z7359 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4916 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R Z5385 u90 90) u107 107),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2675,(R Z6870 u44 44),Z2675,Z2675⟩,⟨Z3825,(R Z7524 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4210,(R (R Z7755 u28 28) u44 44),(R (R Z190 u66 66) u84 84)⟩,⟨Z924,(R Z5062 u84 84),Z924,Z924⟩,⟨(R u98 Z1963 98),(R Z5579 u124 124),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7036,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4574,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5178 u84 84),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R Z2212 u44 44),(R (R Z5794 u107 107) u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3447,(R Z7223 u44 44),Z3447,Z3447⟩⟩,⟨⟨Z578,(R Z4795 u90 90),Z578,Z578⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5290 u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2582,Z6782,Z2582,Z2582⟩,⟨Z3675,Z7412,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z720 7),(R Z4942 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1797,Z5426,Z1797,Z1797⟩,⟨(R Z2740 u61 61),Z6890,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3868,(R Z7578 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4275 u90 90),(R Z7780 u31 31),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z968 u84 84),(R (R Z5084 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2013 71),(R (R Z5678 u107 107) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7085 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,Z4675,Z440,Z440⟩,⟨(R Z1205 u56 56),(R (R Z5206 u90 90) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2332,(R Z5864 u124 124),Z2332,Z2332⟩,⟨Z3508,(R Z7274 u44 44),Z3508,Z3508⟩⟩,⟨⟨Z594,Z4845,Z594,Z594⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5325 u90 90) u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2632,Z6804,Z2632,Z2632⟩,⟨Z3733,(R Z7450 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z4968,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1849,(R Z5464 u107 107),Z1849,Z1849⟩,⟨(R u63 Z2836 63),Z6919,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z3903 u84 84),(R Z7603 u31 31),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R Z7694 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z5007,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z5528,Z1897,Z1897⟩,⟨(R u120 Z2923 120),(R Z6961 u28 28),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4386 u107 107),(R Z7829 u44 44),(R u71 Z330 71)⟩,⟨(R u85 Z1058 85),(R Z5128 u84 84),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u57 Z2086 57),(R (R Z5723 u107 107) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,(R Z7154 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z496,(R Z4751 u84 84),Z496,Z496⟩,⟨(R Z1312 u28 28),Z5248,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6732,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3589,Z7304,Z3589,Z3589⟩⟩,⟨⟨(R Z646 u69 69),Z4890,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1704 65),(R Z5367 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,(R Z6846 u28 28),Z2659,Z2659⟩,⟨Z3793,Z7490,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4151 u84 84),(R (R Z7736 u28 28) u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z5032,Z882,Z882⟩,⟨Z1924,(R Z5553 u107 107),Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z7016,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4498,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1098 u21 21) u30 30),(R Z5152 u84 84),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),Z5762,(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨Z3418,(R Z7192 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R Z543 u107 107),Z4776,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1379,Z5271,Z1379,Z1379⟩,⟨(R u121 Z2542 121),Z6759,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z7378,Z3647,Z3647⟩⟩,⟨⟨Z683,Z4922,Z683,Z683⟩,⟨Z1765,(R Z5392 u90 90),Z1765,Z1765⟩,⟨Z2682,Z6875,Z2682,Z2682⟩,⟨Z3837,(R Z7529 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4230,(R Z7760 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,(R Z5068 u84 84),Z935,Z935⟩,⟨(R u7 Z1984 7),Z5657,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z7048,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4603 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5185 u84 84) u124 124),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z5807 u107 107),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3454,(R Z7244 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z582,(R Z4804 u107 107),Z582,Z582⟩,⟨Z1447,Z5303,Z1447,Z1447⟩,⟨(R u98 Z2589 98),Z6787,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3691,Z7418,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z739 71),(R Z4947 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1816 u107 107),(R Z5445 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2745 u21 21) u61 61),Z6895,(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,⟨Z3876,Z7586,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4289 u90 90),(R Z7789 u31 31),(R u7 Z304 7)⟩,⟨Z974,(R Z5091 u84 84),Z974,Z974⟩,⟨(R u71 Z2021 71),Z5693,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z7100,Z3319,Z3319⟩⟩,⟨⟨Z456,(R Z4702 u124 124),Z456,Z456⟩,⟨Z1235,Z5212,Z1235,Z1235⟩,⟨(R (R Z2342 u110 110) u125 125),Z6149,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3534,(R Z7279 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z598,Z4851,Z598,Z598⟩,⟨(R Z1605 u127 127),(R Z5332 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2637,Z6813,Z2637,Z2637⟩,⟨Z3739,(R Z7459 u31 31),Z3739,Z3739⟩⟩,⟨⟨(R u48 Z773 48),Z4973,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u98 Z1855 98),(R Z5471 u124 124),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2848 u56 56),(R Z6928 u44 44),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3974,Z7615,Z3974,Z3974⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41492 ok41492)
