import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s21841 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8633895967397272535068) (lf 155653) (lf 155653)) (node (lf 1062946280693907596) (lf 9150639022727563657306) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 52232775720983) (lf 3187075)) (node (node (lf 5435957257) (lf 136350717116456) (lf 5435957257) (lf 5435957257)) (node (lf 855784546461073558) (lf 891787497707962376) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832804045) (lf 3506485)) (node (node (lf 33537050976269) (lf 7896161325630509187124) (lf 33537050976269) (lf 33537050976269)) (node (lf 5704818755) (lf 7969714097152671875092) (lf 5704818755) (lf 5704818755)) (lf 131407143297191) (lf 3506547)) (node (node (lf 10846928735012546469922) (lf 8855392024062220468288) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1495239061920055308) (lf 7305793449980110340134) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 62129856716849) (lf 117660629778496))) (node (node (node (lf 2483134469) (lf 8265096193911231774748) (lf 2483134469) (lf 2483134469)) (node (lf 91880723694654925561987088) (lf 1103463281693196296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 135804653068439) (lf 3162383)) (node (node (lf 10403094675) (lf 7822284272944942678060) (lf 10403094675) (lf 10403094675)) (node (lf 12819259563) (lf 7969849198544423469064) (lf 12819259563) (lf 12819259563)) (lf 1008928926440472734) (lf 3195211)) (node (node (lf 6375612447) (lf 123157382692916) (lf 6375612447) (lf 6375612447)) (node (lf 12027736550504854511682) (lf 7969885233938512265236) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7584161833) (lf 3383707)) (node (node (lf 26940786663433) (lf 131954281152576) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 7969876249829001691198) (lf 5302214727) (lf 5302214727)) (lf 1007667) (lf 136353669906516))) (node (node (node (lf 1155085) (lf 128653330300956) (lf 1155085) (lf 1155085)) (node (lf 1080969475564863632) (lf 1103503964429336596) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 66526963769429) (lf 3391773)) (node (node (lf 954862087519248530) (lf 9150566939844758159404) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11732417495893667069982) (lf 1044909887320621064) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 843875) (lf 3473755)) (node (node (lf 1318945) (lf 7896161326730020814902) (lf 1318945) (lf 1318945)) (node (lf 7047094341) (lf 8781532967083465801750) (lf 7047094341) (lf 7047094341)) (lf 13355992207350703931434) (lf 128654135607336)) (node (node (lf 128104984289417) (lf 136353133035596) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192781) (lf 1044943972181082182) (lf 62128917192781) (lf 62128917192781)) (lf 2040053) (lf 1917034))) (node (node (node (lf 647185) (lf 8633941009990616088616) (lf 647185) (lf 647185)) (node (lf 3557072917) (lf 7453115184498247565320) (lf 3557072917) (lf 3557072917)) (lf 12765696388194831515674) (lf 3162411)) (node (node (lf 1270031589472165906) (lf 8855256909476329340980) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12953567392) (lf 8191020978444014092300) (lf 12953567392) (lf 12953567392)) (lf 61029942616103) (lf 3359083)) (node (node (lf 1008911880453062800) (lf 9150639002936354357302) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129206509478091) (lf 891800692518862880) (lf 129206509478091) (lf 129206509478091)) (lf 1957999) (lf 116560312827956)) (node (node (lf 33538393350187) (lf 9150566962934502342742) (lf 33538393350187) (lf 33538393350187)) (lf 46734814781461) (lf 2039929) (lf 9150359765465805717532)))) (node (node (node (node (lf 1161964990027153412) (lf 7822284264148849655836) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3288719399) (lf 9150621011627589025888) (lf 3288719399) (lf 3288719399)) (lf 122610110882003) (lf 3318163)) (node (node (lf 9731940489) (lf 7822230229749414133804) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 7231871349203642138632) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 53332690034775) (lf 3162431)) (node (node (lf 10478020867438799912972) (lf 9150539922645040398388) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5704884293) (lf 882786895388770324) (lf 5704884293) (lf 5704884293)) (lf 9076843046387410583718) (lf 3424633)) (node (node (lf 127004935774371) (lf 8634040102376557953088) (lf 127004935774371) (lf 127004935774371)) (node (lf 121509793800333) (lf 7969885243834116915238) (lf 121509793800333) (lf 121509793800333)) (lf 1657386792259289136) (lf 136352327729216))) (node (node (node (lf 13221568645) (lf 9150539909450900865052) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766697) (lf 1103469879031496716) (lf 106114751766697) (lf 106114751766697)) (lf 9076798002144061571222) (lf 3293455)) (node (node (lf 12013756563) (lf 9150449846254446313516) (lf 12013756563) (lf 12013756563)) (node (lf 12752142506) (lf 7969876220142187741192) (lf 12752142506) (lf 12752142506)) (lf 53332690018337) (lf 3490125)) (node (node (lf 6375596055) (lf 128654940913716) (lf 6375596055) (lf 6375596055)) (node (lf 126458200178887) (lf 999880487445594132) (lf 126458200178887) (lf 126458200178887)) (lf 66528037642281) (lf 105563585773596)) (node (node (lf 57727112241161) (lf 116561923440716) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731143) (lf 891820483728162884) (lf 7449731143) (lf 7449731143)) (lf 13651140118577370775602) (lf 131955757547606))) (node (node (node (lf 9887797121270329483268) (lf 6641602578033813061672) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691405347) (lf 134700912476192) (lf 3691405347) (lf 3691405347)) (lf 136903762043093) (lf 3178785)) (node (node (lf 1252030385236402194) (lf 8634112148975479734316) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 106115691372703) (lf 5682263784414951669772) (lf 106115691372703) (lf 106115691372703)) (lf 15504007363) (lf 3408225)) (node (node (lf 10625756967207516209168) (lf 116560447045686) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 7047159889) (lf 972859988790345750) (lf 7047159889) (lf 7047159889)) (lf 129207851638955) (lf 100067101294636)) (node (node (lf 1044931881915957384) (lf 117661971955796) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5839167571) (lf 1071978764487606352) (lf 5839167571) (lf 5839167571)) (lf 8121147495) (lf 6346436651858344083484))) (node (node (node (lf 1216014783430770704) (lf 8043735271623384268840) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 16376045716) (lf 7231790284410349322248) (lf 16376045716) (lf 16376045716)) (lf 120410684874907) (lf 3326251)) (node (node (lf 10537361555) (lf 7822284277342989189172) (lf 10537361555) (lf 10537361555)) (node (lf 5033730115) (lf 882782497342259212) (lf 5033730115) (lf 5033730115)) (lf 131407277777123) (lf 3506539)) (node (node (lf 2886000675) (lf 7822338327135587500096) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300482) (lf 882796790993436708) (lf 981897982156300482) (lf 981897982156300482)) (lf 110620845065368920025317422) (lf 131953475846196)) (node (node (lf 33538124898317) (lf 8634112172065223917654) (lf 33538124898317) (lf 33538124898317)) (lf 1531270608053633044) (lf 136905775456473) (lf 7527082315773431414812)))) (node (node (node (node (lf 1335443) (lf 8633941003393546321948) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 131956428636256) (lf 4228243499) (lf 4228243499)) (lf 135804653084887) (lf 3178761)) (node (node (lf 11879456905) (lf 8855247897879028072492) (lf 11879456905) (lf 11879456905)) (node (lf 8120705079) (lf 8560036922513145774088) (lf 8120705079) (lf 8120705079)) (lf 123710025195735) (lf 3522881)) (node (node (lf 990879889489084564) (lf 9150548929844295155764) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 116561924366530) (lf 7969786154746709934100) (lf 116561924366530) (lf 116561924366530)) (lf 7584161895) (lf 3219847)) (node (node (lf 126456052383911) (lf 119859653066816) (lf 126456052383911) (lf 126456052383911)) (node (lf 1062962225558880396) (lf 7969876238833885413418) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507124990128) (lf 123158993305676))) (node (node (node (lf 882786900221427845) (lf 9150566931048665137180) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 132504104607917) (lf 720657312494387220) (lf 132504104607917) (lf 132504104607917)) (lf 1777753) (lf 3211543)) (node (node (lf 46732801122323) (lf 9150503889449974857772) (lf 46732801122323) (lf 46732801122323)) (node (lf 104465551409306) (lf 891787498379329544) (lf 104465551409306) (lf 104465551409306)) (lf 1585320401457315872) (lf 3424597)) (node (node (lf 12819112095) (lf 7527136373262611120182) (lf 12819112095) (lf 12819112095)) (node (lf 7047012421) (lf 855766396733521942) (lf 7047012421) (lf 7047012421)) (lf 136905372803241) (lf 128653330300956)) (node (node (lf 2751766537) (lf 9150566957436944203852) (lf 2751766537) (lf 2751766537)) (node (lf 16040714443) (lf 8781541999571487998020) (lf 16040714443) (lf 16040714443)) (lf 2007219) (lf 1785946))) (node (node (node (lf 112710479093893) (lf 6715425583125804515368) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499315) (lf 134701315129382) (lf 1499315) (lf 1499315)) (lf 123159866687700) (lf 3293473)) (node (node (lf 118209782145171) (lf 9150666019036560490540) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592305) (lf 6272559594774731063308) (lf 4362592305) (lf 4362592305)) (lf 7046996005) (lf 3514795)) (node (node (lf 123705863938193) (lf 8634058111277509328950) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101532535098593296452) (lf 8781623039076013375510) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 1071985919098699946) (lf 119858310889516)) (node (node (lf 10994736874783114616866) (lf 8634112170965712289876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14698586323) (lf 7986798647) (lf 9150341751067296202780))) (node (node (node (lf 13825720464) (lf 117659019165736) (lf 13825720464) (lf 13825720464)) (node (lf 3691307031) (lf 7305586267904576503816) (lf 3691307031) (lf 3691307031)) (lf 990912328639266970) (lf 3178801)) (node (node (lf 981871590655615122) (lf 8855301945472603127860) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14161584323) (lf 1071933684510752780) (lf 14161584323) (lf 14161584323)) (lf 131407277777063) (lf 3309935)) (node (node (lf 12013887651) (lf 8633995066380284166208) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173398212802) (lf 999906875724562468) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 131957436268774) (lf 112162400469046)) (node (node (lf 11068316686594672508964) (lf 128657222615126) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 121510599237829) (lf 136905574121688) (lf 8264952078723155656732)))) (node (node (node (node (lf 1089541) (lf 8043699236229295472668) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 131957099724906) (lf 7449600047) (lf 7449600047)) (lf 135804250415255) (lf 3178765)) (node (node (lf 1543675923) (lf 7527091331768779194412) (lf 1543675923) (lf 1543675923)) (node (lf 8120606761) (lf 7305703361494888349704) (lf 8120606761) (lf 8120606761)) (lf 122610245099727) (lf 3342663)) (node (node (lf 1302559) (lf 9150566944242804670516) (lf 1302559) (lf 1302559)) (node (lf 116561924366468) (lf 7969876226739257507860) (lf 116561924366468) (lf 116561924366468)) (lf 7584161895) (lf 3441021)) (node (node (lf 2751782949) (lf 126456722931776) (lf 2751782949) (lf 2751782949)) (node (lf 5436465227) (lf 7969876242132420296752) (lf 5436465227) (lf 5436465227)) (lf 974947) (lf 117661971955796))) (node (node (node (lf 92368641532036) (lf 123155772080156) (lf 92368641532036) (lf 92368641532036)) (node (lf 132504104607889) (lf 1103490770289606676) (lf 132504104607889) (lf 132504104607889)) (lf 6510288983) (lf 3195163)) (node (node (lf 117108525670533) (lf 8043744281021662281772) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 8781541966586139164680) (lf 4094074925) (lf 4094074925)) (lf 123709958095064) (lf 3490135)) (node (node (lf 14966579355) (lf 8043699250522946633782) (lf 14966579355) (lf 14966579355)) (node (lf 5436399625) (lf 8191210135125922136086) (lf 5436399625) (lf 5436399625)) (lf 1925227) (lf 94569274638376)) (node (node (lf 7046766601) (lf 123158993305676) (lf 7046766601) (lf 7046766601)) (node (lf 6510223439) (lf 8191327254005001420868) (lf 6510223439) (lf 6510223439)) (lf 1859795) (lf 131956831289446))) (node (node (node (lf 918828891648401540) (lf 9150395800859894513704) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466515) (lf 1103503968992739416) (lf 1466515) (lf 1466515)) (lf 1794139) (lf 3227943)) (node (node (lf 117659959222418) (lf 7527091336166825705524) (lf 117659959222418) (lf 117659959222418)) (node (lf 11806208975238779502624) (lf 7305577262904345001996) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 195719646969892) (lf 3457381)) (node (node (lf 1008894837821505680) (lf 8634085132875273601078) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12175328513094859710530) (lf 7305703374689027883040) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 16175177933) (lf 131952938975276)) (node (node (lf 15771984035) (lf 131955623329876) (lf 15771984035) (lf 15771984035)) (lf 14430134467) (lf 16712130743) (lf 7527046286976412385308))) (node (node (node (lf 3288473613) (lf 9150593959243499175976) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 7305631303900850290696) (lf 105015642742935) (lf 105015642742935)) (lf 14832853149) (lf 3309873)) (node (node (lf 15944730714125) (lf 8265060178308352278580) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 7010483405318030360596) (lf 15235342531) (lf 15235342531)) (lf 131407143526567) (lf 3457393)) (node (node (lf 3557138469) (lf 8043735284817523802176) (lf 3557138469) (lf 3557138469)) (node (lf 42336231399437) (lf 122052099571748) (lf 42336231399437) (lf 42336231399437)) (lf 131407344877774) (lf 136351656640566)) (node (node (lf 130304007577771) (lf 123159932829786) (lf 130304007577771) (lf 130304007577771)) (lf 9003002018649834406036) (lf 25502367804) (lf 98966515908636))))) (node (node (node (node (node (lf 286725) (lf 9150404801462079504412) (lf 286725) (lf 286725)) (node (lf 129753983303820) (lf 128657491050586) (lf 129753983303820) (lf 129753983303820)) (lf 48934106488855) (lf 3227907)) (node (node (lf 3288604689) (lf 6715425585324827770924) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974220161190) (lf 74772159692808) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14832803997) (lf 3522869)) (node (node (lf 10478020867438799962132) (lf 8043735278220454035508) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5704884293) (lf 8191075026037589147668) (lf 5704884293) (lf 5704884293)) (lf 135805189808295) (lf 3252619)) (node (node (lf 10847144907794660253730) (lf 9150539929242110165056) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 121509793849541) (lf 882796791798988838) (lf 121509793849541) (lf 121509793849541)) (lf 62129454063665) (lf 119859653066816))) (node (node (node (lf 4630814725) (lf 8486457122796149047324) (lf 4630814725) (lf 4630814725)) (node (lf 91882494582086001678942224) (lf 1103469878763061256) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 135804116066455) (lf 3211535)) (node (node (lf 10403111059) (lf 8043645201829859950636) (lf 10403111059) (lf 10403111059)) (node (lf 12819259547) (lf 7305793433487435923464) (lf 12819259547) (lf 12819259547)) (lf 1004422578034032798) (lf 3342667)) (node (node (lf 2080595991) (lf 126455917625396) (lf 2080595991) (lf 2080595991)) (node (lf 117661570228418) (lf 8191246162823429537812) (lf 117661570228418) (lf 117661570228418)) (lf 991337) (lf 94568469331996)) (node (node (lf 57727649128487) (lf 136352327729216) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 7969885257028256448574) (lf 6375989323) (lf 6375989323)) (lf 811091) (lf 1736788))) (node (node (node (lf 42333143932933) (lf 9150666010240467468316) (lf 42333143932933) (lf 42333143932933)) (node (lf 1080969475564830864) (lf 999880489391865876) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 8120901717) (lf 3440925)) (node (node (lf 954862087049461892) (lf 119858310889516) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11732417495893667069982) (lf 1071931485487497224) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 876643) (lf 3490139)) (node (node (lf 53330676293661) (lf 8043735279319965663286) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436383241) (lf 891795194960723990) (lf 5436383241) (lf 5436383241)) (lf 131407411962059) (lf 131952670539816)) (node (node (lf 96768366002312) (lf 8043744303011894837332) (lf 96768366002312) (lf 96768366002312)) (node (lf 7584096337) (lf 1071965570347958342) (lf 7584096337) (lf 7584096337)) (lf 2007253) (lf 136355548954736))) (node (node (node (lf 385055) (lf 8633995053186144632872) (lf 385055) (lf 385055)) (node (lf 11363464594523139899412) (lf 630578719991365640) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 121510733373595) (lf 3195179)) (node (node (lf 1270064574955216914) (lf 9150404814656219037748) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 106115624206496) (lf 8559955859918876213260) (lf 106115624206496) (lf 106115624206496)) (lf 61029808136231) (lf 3391851)) (node (node (lf 1335331) (lf 128655075131446) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 999887084515360800) (lf 120410282221763) (lf 120410282221763)) (lf 62129856929895) (lf 119858847760436)) (node (node (lf 26941055131661) (lf 119861129461846) (lf 26941055131661) (lf 26941055131661)) (lf 48933972254741) (lf 8121147497) (lf 94568469331996)))) (node (node (node (node (lf 1204357) (lf 7896071240443822080028) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (lf 119311441748167) (lf 3416479)) (node (node (lf 10805715085) (lf 8043591158634331406380) (lf 10805715085) (lf 10805715085)) (node (lf 4362526773) (lf 7305658325498614562824) (lf 4362526773) (lf 4362526773)) (lf 53332690034767) (lf 3309887)) (node (node (lf 88521223397525) (lf 116560312827956) (lf 88521223397525) (lf 88521223397525)) (node (lf 5704818693) (lf 891794094777729044) (lf 5704818693) (lf 5704818693)) (lf 9076870068535266164902) (lf 3449251)) (node (node (lf 127005875314855) (lf 117660629778496) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886822541) (lf 972868784883367974) (lf 130305886822541) (lf 130305886822541)) (lf 132507192074417) (lf 1572928))) (node (node (node (lf 10000375941) (lf 116558702215196) (lf 10000375941) (lf 10000375941)) (node (lf 97318390276241) (lf 134699570298892) (lf 97318390276241) (lf 97318390276241)) (lf 9076770979996205891734) (lf 3326223)) (node (node (lf 14161240211) (lf 105564659515436) (lf 14161240211) (lf 14161240211)) (node (lf 12752142490) (lf 8191237149027105013768) (lf 12752142490) (lf 12752142490)) (lf 53332689952801) (lf 3342673)) (node (node (lf 6375858207) (lf 9150666023434607001652) (lf 6375858207) (lf 6375858207)) (node (lf 1035945575865442498) (lf 1071938082557263892) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 136905372803303) (lf 112160655638556)) (node (node (lf 3288670245) (lf 8043744298613848326220) (lf 3288670245) (lf 3288670245)) (node (lf 7449862223) (lf 7969885260326791331908) (lf 7449862223) (lf 7449862223)) (lf 2023669) (lf 1753174))) (node (node (node (lf 112710479126669) (lf 6715389554328785485864) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691405331) (lf 1103500666699710496) (lf 3691405331) (lf 3691405331)) (lf 136904298930391) (lf 3211553)) (node (node (lf 1252047977422446610) (lf 126455380754476) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819292319) (lf 5903624713299868942348) (lf 12819292319) (lf 12819292319)) (lf 15772442819) (lf 3440993)) (node (node (lf 123705863954589) (lf 8043744286519220420662) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973352457) (lf 999881586957221910) (lf 5973352457) (lf 5973352457)) (lf 1071986469458690250) (lf 112161729380396)) (node (node (lf 127555161366664) (lf 9150566961834990714964) (lf 127555161366664) (lf 127555161366664)) (lf 6107603027) (lf 8121147479) (lf 6641584557038233780252))) (node (node (node (lf 1302673) (lf 8634031081983163662376) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 7305577260705321746440) (lf 1499191) (lf 1499191)) (lf 999920078253867210) (lf 3375405)) (node (node (lf 14698127515) (lf 8043645206227906461748) (lf 14698127515) (lf 14698127515)) (node (lf 5033746499) (lf 882782498147827724) (lf 5033746499) (lf 5033746499)) (lf 128108608643239) (lf 3162479)) (node (node (lf 11476983971) (lf 7896125303430559924288) (lf 11476983971) (lf 11476983971)) (node (lf 1053955576194228418) (lf 891820483057057828) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 13503521126143666798638) (lf 136351522422836)) (node (node (lf 33538393350181) (lf 8855473100950141190230) (lf 33538393350181) (lf 33538393350181)) (lf 1531272257522401300) (lf 136905708437736) (lf 7822230220953321111580)))) (node (node (node (node (lf 1597587) (lf 9150449837458353291292) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 136354475212896) (lf 7449468971) (lf 7449468971)) (lf 122610110881943) (lf 3227913)) (node (node (lf 11879587985) (lf 9150395803058917769260) (lf 11879587985) (lf 11879587985)) (node (lf 8120623145) (lf 7231889363602151653384) (lf 8120623145) (lf 8120623145)) (lf 123710025195727) (lf 3547567)) (node (node (lf 990879889489084556) (lf 117659824472116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 954875284410613892) (lf 7305793440084505690132) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121032807) (lf 3375485)) (node (node (lf 126456052375714) (lf 8634085138372831739968) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062970472097464460) (lf 7969885246033140170794) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507124957360) (lf 126457528238156))) (node (node (node (lf 1188972292932182020) (lf 119857237147676) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 132503030833297) (lf 1103473178103300116) (lf 132503030833297) (lf 132503030833297)) (lf 53332287348821) (lf 3227927)) (node (node (lf 29139004465157) (lf 112161729380396) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362575925) (lf 7969885227341442498568) (lf 4362575925) (lf 4362575925)) (lf 1585320401054597152) (lf 3473749)) (node (node (lf 14966595743) (lf 7822284278442500816950) (lf 14966595743) (lf 14966595743)) (node (lf 4765294601) (lf 7305658333195195957270) (lf 4765294601) (lf 4765294601)) (lf 131957033582760) (lf 131951865233436)) (node (node (lf 57727112224777) (lf 119860458373196) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 972885277557784644) (lf 14966972615) (lf 14966972615)) (lf 2023651) (lf 128657893703776))) (node (node (node (lf 112711552966797) (lf 8043591156435308150824) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 134701986218032) (lf 12282388643) (lf 12282388643)) (lf 136354006221012) (lf 3227941)) (node (node (lf 118209782210711) (lf 131952938975276) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592289) (lf 6493920523659648335884) (lf 4362592289) (lf 4362592289)) (lf 195720049868868) (lf 3375461)) (node (node (lf 123708011454621) (lf 8855419040162426601526) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 999883785980477466) (lf 1663051) (lf 1663051)) (lf 16175177963) (lf 123156845821996)) (node (node (lf 11611234467) (lf 126458065109076) (lf 11611234467) (lf 11611234467)) (lf 14295916739) (lf 7986667575) (lf 6641602571436743295004))) (node (node (node (lf 1187857) (lf 8634058103580927934504) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 675614716265152520) (lf 34638307581975) (lf 34638307581975)) (lf 15101305051) (lf 3211569)) (node (node (lf 1286173) (lf 9150449850652492824628) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 8191048004439824875540) (lf 15235326147) (lf 15235326147)) (lf 135805324288199) (lf 3342703)) (node (node (lf 15235113123) (lf 9150503900445091135552) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 108857020432420) (lf 1679437) (lf 1679437)) (lf 1080995317913796814) (lf 116560447045686)) (node (node (lf 11068316686594672508940) (lf 131955757547606) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 121510599237781) (lf 1007723) (lf 8633886960198017777692)))) (node (node (node (node (lf 872488965) (lf 8633995046589074866204) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (lf 122609976631495) (lf 3195149)) (node (node (lf 1812111379) (lf 7822239236948668891180) (lf 1812111379) (lf 1812111379)) (node (lf 8120705065) (lf 8560081958509419560968) (lf 8120705065) (lf 8120705065)) (lf 122610245099679) (lf 3408201)) (node (node (lf 2214846491) (lf 119858847760436) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 8191237155624174780436) (lf 1630279) (lf 1630279)) (lf 8121032807) (lf 3473789)) (node (node (lf 22542605918217) (lf 9150639008433912496192) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 7969885249331675054128) (lf 5436465223) (lf 5436465223)) (lf 974931) (lf 123159530176596))) (node (node (node (lf 11275411588) (lf 8634112140179386712092) (lf 11275411588) (lf 11275411588)) (node (lf 864788446778294416) (lf 134700107169812) (lf 864788446778294416) (lf 864788446778294416)) (lf 66526963769431) (lf 3244315)) (node (node (lf 117110136348821) (lf 117659287601196) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 909801896888844296) (lf 4094074909) (lf 4094074909)) (lf 123709958095008) (lf 3359067)) (node (node (lf 12819095703) (lf 8633995060882726027318) (lf 12819095703) (lf 12819095703)) (node (lf 5973270537) (lf 7305793441184017317910) (lf 5973270537) (lf 5973270537)) (lf 61030076604459) (lf 98967321215016)) (node (node (lf 97318121824393) (lf 126457528238156) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192783) (lf 8781623064364780814404) (lf 62128917192783) (lf 62128917192783)) (lf 1859763) (lf 1884262))) (node (node (node (lf 918828892453732493) (lf 98967321215016) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 1103509466953613406) (lf 1482805) (lf 1482805)) (lf 52232909840411) (lf 3260711)) (node (node (lf 117659959279767) (lf 7822239241346715402292) (lf 117659959279767) (lf 117659959279767)) (node (lf 106115691323553) (lf 7453151215494289850380) (lf 106115691323553) (lf 106115691323553)) (lf 195720049623076) (lf 3506533)) (node (node (lf 1008911880453079196) (lf 9150593966940080570422) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12175328519692063694914) (lf 882793493264105504) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16175177901) (lf 136350985551916)) (node (node (lf 128654404575394) (lf 136353669906516) (lf 128654404575394) (lf 128654404575394)) (lf 14430134419) (lf 16577781975) (lf 7822194192156302082076))) (node (node (node (lf 5435957261) (lf 123156577386536) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322663) (lf 747672307484622856) (lf 135802505322663) (lf 135802505322663)) (lf 15101305045) (lf 3391797)) (node (node (lf 33537051025429) (lf 8633995059783214399540) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161633475) (lf 7231844334202947633172) (lf 14161633475) (lf 14161633475)) (lf 127008828350631) (lf 3482023)) (node (node (lf 88253503491431971867082756) (lf 8265096213702441074752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 8560081975002093977638) (lf 44535388872717) (lf 44535388872717)) (lf 1974385) (lf 1490998)) (node (node (lf 130304007577741) (lf 8634112174264247173210) (lf 130304007577741) (lf 130304007577741)) (lf 9002984002601856041108) (lf 2007261) (lf 7527091322972686172188))))) (node (node (node (node (node (lf 286739) (lf 100066027552796) (lf 286739) (lf 286739)) (node (lf 129754184654988) (lf 131956025983066) (lf 129754184654988) (lf 129754184654988)) (lf 52232641372183) (lf 3252619)) (node (node (lf 5436088337) (lf 7084360466799689891884) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220161174) (lf 972852292208590856) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14832738461) (lf 3277113)) (node (node (lf 10478020867438799962124) (lf 8265096207105371308084) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 630853) (lf 8560009907512451268628) (lf 630853) (lf 630853)) (lf 9076870068535266394310) (lf 3375481)) (node (node (lf 10847144912193109426215) (lf 116561118134336) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 121509793849485) (lf 7969876236634862157862) (lf 121509793849485) (lf 121509793849485)) (lf 1657386792662138960) (lf 126456722931776))) (node (node (node (lf 9463472261) (lf 8634031075386093895708) (lf 9463472261) (lf 9463472261)) (node (lf 91882494649641645491159056) (lf 134699301863432) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 9076798002144061571270) (lf 3244303)) (node (node (lf 12013723795) (lf 8633941012189639344172) (lf 12013723795) (lf 12013723795)) (node (lf 12819194011) (lf 7453367386077380771848) (lf 12819194011) (lf 12819194011)) (lf 1843297) (lf 3391821)) (node (node (lf 6375596059) (lf 8855491096656953032756) (lf 6375596059) (lf 6375596059)) (node (lf 126457663250626) (lf 909808493958610964) (lf 126457663250626) (lf 126457663250626)) (lf 8121032745) (lf 98966515908636)) (node (node (lf 2751782921) (lf 8634031101774372962380) (lf 2751782921) (lf 2751782921)) (node (lf 7449731147) (lf 8560181067388035842110) (lf 7449731147) (lf 7449731147)) (lf 811059) (lf 119861129461846))) (node (node (node (lf 42334217805837) (lf 131951865233436) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 1103509461987557396) (lf 1466419) (lf 1466419)) (lf 8120967257) (lf 3490077)) (node (node (lf 7822230220957683957892) (lf 9150593961442522431532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953575607) (lf 8781623031379431981064) (lf 12953575607) (lf 12953575607)) (lf 7181492323) (lf 3318163)) (node (node (lf 10625612834976808796176) (lf 8634031089679745056822) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973254153) (lf 7969885235038023893014) (lf 5973254153) (lf 5973254153)) (lf 131407411962027) (lf 1376296)) (node (node (lf 127555161366694) (lf 8634040113371674230868) (lf 127555161366694) (lf 127555161366694)) (node (lf 101553901350691461298487312) (lf 8781623065464292442182) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2007221) (lf 1966192))) (node (node (node (lf 647199) (lf 112161460944936) (lf 647199) (lf 647199)) (node (lf 16376045746) (lf 5682263782215928414216) (lf 16376045746) (lf 16376045746)) (lf 122610245066955) (lf 3244331)) (node (node (lf 87421711769747) (lf 100067638165556) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953452704) (lf 8781316788803793485836) (lf 12953452704) (lf 12953452704)) (lf 108203214782563847118798918) (lf 3441003)) (node (node (lf 2617548835) (lf 131953610063926) (lf 2617548835) (lf 2617548835)) (node (lf 129207314784459) (lf 792724797103849508) (lf 129207314784459) (lf 129207314784459)) (lf 62129856897071) (lf 123157382692916)) (node (node (lf 33538124898341) (lf 8634085150467459645526) (lf 33538124898341) (lf 33538124898341)) (lf 1531272257522516036) (lf 8121032793) (lf 6715425576528734748700)))) (node (node (node (node (lf 1335429) (lf 8043645193033766928412) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 9150639026026098540640) (lf 7449485359) (lf 7449485359)) (lf 119311441748119) (lf 3482023)) (node (node (lf 11879456909) (lf 8264952087519248678956) (lf 11879456909) (lf 11879456909)) (node (lf 3691421737) (lf 747672310303211528) (lf 3691421737) (lf 3691421737)) (lf 53332690034719) (lf 3350935)) (node (node (lf 86322065875085) (lf 8043744285419708792884) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 972858889278357524) (lf 117111747289283) (lf 117111747289283)) (lf 9076870067985174806694) (lf 3506553)) (node (node (lf 100066833784994) (lf 8634058116775067467840) (lf 100066833784994) (lf 100066833784994)) (node (lf 1062970472097464516) (lf 999890383050244134) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507124990184) (lf 116561923440716))) (node (node (node (lf 13221601413) (lf 8634040082585348653084) (lf 13221601413) (lf 13221601413)) (node (lf 132503030833321) (lf 1103503963892465676) (lf 132503030833321) (lf 132503030833321)) (lf 9076798002144061472918) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 7822338316140471222316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12752076954) (lf 8560172030501967134728) (lf 12752076954) (lf 12752076954)) (lf 53332287299617) (lf 3375445)) (node (node (lf 10805829787) (lf 131953475846196) (lf 10805829787) (lf 10805829787)) (node (lf 5436399685) (lf 8191327227616722354196) (lf 5436399685) (lf 5436399685)) (lf 132506789404841) (lf 117658213859356)) (node (node (lf 26940786647049) (lf 8634040108973627719756) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 8191246189211708604484) (lf 13893198023) (lf 13893198023)) (lf 2007267) (lf 128657491050586))) (node (node (node (lf 112711552868493) (lf 8043555127638289121320) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 1103503965234642976) (lf 12282405043) (lf 12282405043)) (lf 136904298930389) (lf 3244321)) (node (node (lf 1252047979033116695) (lf 9150638997438796218412) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 105565935550622) (lf 666609713080860684) (lf 105565935550622) (lf 105565935550622)) (lf 15772442787) (lf 3473761)) (node (node (lf 123708011454623) (lf 9150548930943806783542) (lf 123708011454623) (lf 123708011454623)) (node (lf 7047094281) (lf 1044917583902015510) (lf 7047094281) (lf 7047094281)) (lf 1071986469458690218) (lf 116559775957036)) (node (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 6107619411) (lf 8121147447) (lf 7084306414808068325404))) (node (node (node (lf 1695889) (lf 116559507521576) (lf 1695889) (lf 1695889)) (node (lf 4228309031) (lf 666607517010395144) (lf 4228309031) (lf 4228309031)) (lf 999920078253867162) (lf 3457325)) (node (node (lf 14698143899) (lf 8265006135112823734324) (lf 14698143899) (lf 14698143899)) (node (lf 13356277955) (lf 891789697402585100) (lf 13356277955) (lf 13356277955)) (lf 135805726957799) (lf 3211631)) (node (node (lf 12013854883) (lf 8043699256020504772672) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173398221003) (lf 107757508788260) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 13503521126143398363182) (lf 1474612)) (node (node (lf 26941055082509) (lf 126458199326806) (lf 26941055082509) (lf 26941055082509)) (lf 119311307530437) (lf 136905708437720) (lf 7896017197248293535772)))) (node (node (node (node (lf 1597603) (lf 105563585773596) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 128658296356966) (lf 4228243495) (lf 4228243495)) (lf 135804250415303) (lf 3260681)) (node (node (lf 792721505079361672) (lf 98967589650476) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4362510377) (lf 7305676339897124077576) (lf 4362510377) (lf 4362510377)) (lf 123710025195679) (lf 3211591)) (node (node (lf 990878240020267148) (lf 8634058110177997701172) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112163408068740) (lf 7453367392674450538516) (lf 112163408068740) (lf 112163408068740)) (lf 860263) (lf 3391869)) (node (node (lf 1384489) (lf 9150593972437638709312) (lf 1384489) (lf 1384489)) (node (lf 1062970472097415308) (lf 999892582073499690) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132506990739632) (lf 131955086458956))) (node (node (node (lf 92368641532036) (lf 8634085118581622439964) (lf 92368641532036) (lf 92368641532036)) (node (lf 106114751733905) (lf 1103486372243030036) (lf 106114751733905) (lf 106114751733905)) (lf 5973401685) (lf 3277079)) (node (node (lf 46732801187861) (lf 9150539918246993887276) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575917) (lf 8191246156226359771144) (lf 4362575917) (lf 4362575917)) (lf 123710025179297) (lf 3490133)) (node (node (lf 10671579287) (lf 8043645207327418089526) (lf 10671579287) (lf 10671579287)) (node (lf 5973352519) (lf 8191102048734865047574) (lf 5973352519) (lf 5973352519)) (lf 136355080093864) (lf 136349911810076)) (node (node (lf 3288670217) (lf 8634085144969901506636) (lf 3288670217) (lf 3288670217)) (node (lf 16040714439) (lf 999906875724660804) (lf 16040714439) (lf 16040714439)) (lf 2023635) (lf 131956428636256))) (node (node (node (lf 774704907479523460) (lf 8633886966795087544360) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282388627) (lf 134702925742142) (lf 12282388627) (lf 12282388627)) (lf 136354476007638) (lf 3162407)) (node (node (lf 100066162565266) (lf 136350985551916) (lf 100066162565266) (lf 100066162565266)) (node (lf 35738356162593) (lf 7010429357724455305228) (lf 35738356162593) (lf 35738356162593)) (lf 195720049868836) (lf 3391845)) (node (node (lf 123708011454609) (lf 9150566945342316298294) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979623499) (lf 882793492458536992) (lf 58829979623499) (lf 58829979623499)) (lf 15906726093) (lf 126455380754476)) (node (node (lf 129204227498147) (lf 9150639019429028773972) (lf 129204227498147) (lf 129204227498147)) (lf 14295916691) (lf 16712130791) (lf 6715389547731715719196))) (node (node (node (lf 1140957193) (lf 9150566937645734903848) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 7969669054559328321544) (lf 105015642841255) (lf 105015642841255)) (lf 14832853205) (lf 3244337)) (node (node (lf 18143888236565) (lf 105565196386356) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 720657306655916052) (lf 13624729795) (lf 13624729795)) (lf 128108608413863) (lf 3375473)) (node (node (lf 3020234789) (lf 112163071557696) (lf 3020234789) (lf 3020234789)) (node (lf 44535388921925) (lf 972886377069330468) (lf 44535388921925) (lf 44535388921925)) (lf 131957436268750) (lf 119858981978166)) (node (node (lf 11068316686594672459788) (lf 136353804124246) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 119311307415701) (lf 1007707) (lf 8855247889082935050268)))) (node (node (node (node (lf 2483101701) (lf 9150503880653881835548) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605737) (lf 136355548954736) (lf 35737416605737) (lf 35737416605737)) (lf 135804653068487) (lf 3244301)) (node (node (lf 1812127763) (lf 100067101294636) (lf 1812127763) (lf 1812127763)) (node (lf 1405158271735988264) (lf 7231979435594699227144) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 1008928926708973774) (lf 3424585)) (node (node (lf 2214846487) (lf 8634085131775761973300) (lf 2214846487) (lf 2214846487)) (node (lf 6912925767) (lf 8781532965983954173972) (lf 6912925767) (lf 6912925767)) (lf 8121098345) (lf 3506557)) (node (node (lf 57727112241189) (lf 128655746220096) (lf 57727112241189) (lf 57727112241189)) (node (lf 6376005711) (lf 999895880608383024) (lf 6376005711) (lf 6376005711)) (lf 1007715) (lf 128657088397396))) (node (node (node (lf 11275468937) (lf 126454307012636) (lf 11275468937) (lf 11275468937)) (node (lf 1080969475564863656) (lf 81372115501076) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8120901719) (lf 3277083)) (node (node (lf 810733704834072708) (lf 8634058105779951190060) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094009373) (lf 972852292208951304) (lf 4094009373) (lf 4094009373)) (lf 123709958062240) (lf 3391835)) (node (node (lf 14966579351) (lf 9150503894947532996662) (lf 14966579351) (lf 14966579351)) (node (lf 7047012361) (lf 882787995705966614) (lf 7047012361) (lf 7047012361)) (lf 13355992209000575549514) (lf 100066832859176)) (node (node (lf 128104984289447) (lf 9150639015030982262860) (lf 128104984289447) (lf 128104984289447)) (node (lf 6510223437) (lf 972886377069412422) (lf 6510223437) (lf 6510223437)) (lf 1728691) (lf 131957099724906))) (node (node (node (lf 918828892453707908) (lf 8633895973994342301736) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557187605) (lf 5460866824533992112136) (lf 3557187605) (lf 3557187605)) (lf 12765696389844703002698) (lf 3309863)) (node (node (lf 963870386419851410) (lf 8043600170231632674868) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115624206496) (lf 666609716033650700) (lf 106115624206496) (lf 106115624206496)) (lf 1892455) (lf 3539301)) (node (node (lf 8265006124671624773776) (lf 123157516910646) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 113813212455107) (lf 7969876233336327274528) (lf 113813212455107) (lf 113813212455107)) (lf 15906480301) (lf 1409068)) (node (node (lf 1417261) (lf 8634058128869695373398) (lf 1417261) (lf 1417261)) (lf 14698569875) (lf 16577781943) (lf 8043555121041219354652))) (node (node (node (lf 2214731785) (lf 9150638995239772962856) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322647) (lf 792708304429416456) (lf 135802505322647) (lf 135802505322647)) (lf 15101305037) (lf 3424565)) (node (node (lf 33537051025421) (lf 9150503893848021368884) (lf 33537051025421) (lf 33537051025421)) (node (lf 15235375299) (lf 7305631310497920057364) (lf 15235375299) (lf 15235375299)) (lf 135805726941383) (lf 3359091)) (node (node (lf 1368103) (lf 8486457142587358347328) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 7305766428382346068006) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 62129856913489) (lf 112163071557696)) (node (node (lf 96768634470540) (lf 8855473103149164445786) (lf 96768634470540) (lf 96768634470540)) (lf 9003002017000365523092) (lf 1941725) (lf 7822239228152575868956))))) (node (node (node (node (node (lf 548899) (lf 7527136358968959959068) (lf 548899) (lf 548899)) (node (lf 3288719403) (lf 136354072559706) (lf 3288719403) (lf 3288719403)) (lf 103367511432038939215151174) (lf 3260675)) (node (node (lf 5436219409) (lf 7527082324569524437036) (lf 5436219409) (lf 5436219409)) (node (lf 1107986125593821334) (lf 6494001586253917896712) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1826911) (lf 3309881)) (node (node (lf 10478020865789331144716) (lf 8634031088580233429044) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 696389) (lf 8781370836397368541204) (lf 696389) (lf 696389)) (lf 8781695141208057757862) (lf 3408249)) (node (node (lf 10847144912193109418018) (lf 8043744292016778559552) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130305886871693) (lf 891803991053746214) (lf 130305886871693) (lf 130305886871693)) (lf 1657386792662138928) (lf 128655746220096))) (node (node (node (lf 10000343173) (lf 8855392004271011168284) (lf 10000343173) (lf 10000343173)) (node (lf 91882494649641645356941328) (lf 1103463281961631756) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8191327264458147414166) (lf 3260687)) (node (node (lf 14161207443) (lf 8855301941074556616748) (lf 14161207443) (lf 14161207443)) (node (lf 12013887643) (lf 882780299124572168) (lf 12013887643) (lf 12013887643)) (lf 53332690018385) (lf 3457357)) (node (node (lf 4228112407) (lf 9150639001836842729524) (lf 4228112407) (lf 4228112407)) (node (lf 126458200121538) (lf 972858889278717972) (lf 126458200121538) (lf 126458200121538)) (lf 860201) (lf 100066027552796)) (node (node (lf 7046766631) (lf 9150539935839179931724) (lf 7046766631) (lf 7046766631)) (node (lf 6375989319) (lf 1044939574134571070) (lf 6375989319) (lf 6375989319)) (lf 679987) (lf 123159664394326))) (node (node (node (lf 9887652997286160605188) (lf 136349911810076) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3691421747) (lf 134700241387542) (lf 3691421747) (lf 3691421747)) (lf 123709622509781) (lf 3522845)) (node (node (lf 954862087519248516) (lf 123156845821996) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953575583) (lf 5534689831825006821388) (lf 12953575583) (lf 12953575583)) (lf 15772475619) (lf 3342687)) (node (node (lf 10625756967207516225552) (lf 9150539923744552026166) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7046995977) (lf 8560181045397803286550) (lf 7046995977) (lf 7046995977)) (lf 131407411765419) (lf 98967589650476)) (node (node (lf 127554691580040) (lf 9150548947436481200212) (lf 127554691580040) (lf 127554691580040)) (node (lf 1728595) (lf 1044957166320730192) (lf 1728595) (lf 1728595)) (lf 2023543) (lf 2031736))) (node (node (node (lf 647215) (lf 7896161319033439420456) (lf 647215) (lf 647215)) (node (lf 134152566751380) (lf 5903624711100845686792) (lf 134152566751380) (lf 134152566751380)) (lf 122610245001371) (lf 3309867)) (node (node (lf 10671595675) (lf 7527136372163099492404) (lf 10671595675) (lf 10671595675)) (node (lf 4765294659) (lf 7231844329804901122060) (lf 4765294659) (lf 4765294659)) (lf 108203214755541699262988326) (lf 3457387)) (node (node (lf 2885984291) (lf 136351656640566) (lf 2885984291) (lf 2885984291)) (node (lf 129207314800843) (lf 855775192826560548) (lf 129207314800843) (lf 129207314800843)) (lf 61030076833839) (lf 128654940913716)) (node (node (lf 24741897609229) (lf 123159664394326) (lf 24741897609229) (lf 24741897609229)) (lf 1531272257522515988) (lf 1693419988264484952) (lf 7084360458003596869660)))) (node (node (node (node (lf 1597573) (lf 8265006121918684200988) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 128657893703776) (lf 3154468903) (lf 3154468903)) (lf 122610110881991) (lf 3514795)) (node (node (lf 10805715081) (lf 8633886968994110799916) (lf 10805715081) (lf 10805715081)) (node (lf 8120623157) (lf 7969741112153366380552) (lf 8120623157) (lf 8120623157)) (lf 105784551419033653416149022) (lf 3408193)) (node (node (lf 88521223348365) (lf 8634040095779488186420) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 7231916391796985692180) (lf 117111747289221) (lf 117111747289221)) (lf 1908841) (lf 3187075)) (node (node (lf 126455112851618) (lf 9150566950839874437184) (lf 126455112851618) (lf 126455112851618)) (node (lf 990904631520952460) (lf 7305793452179133595690) (lf 990904631520952460) (lf 990904631520952460)) (lf 1085498367919587504) (lf 117661435084876))) (node (node (node (lf 13221666949) (lf 8634058096983858167836) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766673) (lf 1103469879568367636) (lf 106114751766673) (lf 106114751766673)) (lf 9076798001593970114710) (lf 3162391)) (node (node (lf 1220629) (lf 8633995055385167888428) (lf 1220629) (lf 1220629)) (node (lf 11946770586) (lf 8781532959386884407304) (lf 11946770586) (lf 11946770586)) (lf 1585320401457315920) (lf 3391829)) (node (node (lf 10805829783) (lf 136351522422836) (lf 10805829783) (lf 10805829783)) (node (lf 5973270597) (lf 747680004066017302) (lf 5973270597) (lf 5973270597)) (lf 136904835915945) (lf 126454307012636)) (node (node (lf 57727649128485) (lf 8634058123372137234508) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972619) (lf 8560181070686570725444) (lf 14966972619) (lf 14966972619)) (lf 2007251) (lf 136354072559706))) (node (node (node (lf 95118293049477) (lf 8264916056523206393896) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482931) (lf 1103509462792863776) (lf 1482931) (lf 1482931)) (lf 1117015867454570708) (lf 3277089)) (node (node (lf 10256777044239291965458) (lf 128654404042796) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1581121) (lf 6124985642184786214924) (lf 1581121) (lf 1581121)) (lf 1053968771877191842) (lf 3490145)) (node (node (lf 106113677893777) (lf 117659958689846) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047159817) (lf 1071939182068891670) (lf 7047159817) (lf 7047159817)) (lf 1062978719843958954) (lf 117659287601196)) (node (node (lf 1342097980676988962) (lf 8634085149367948017748) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14430150867) (lf 7986798679) (lf 7822176177757792567324))) (node (node (node (lf 1695903) (lf 8043744278822639026216) (lf 1695903) (lf 1695903)) (node (lf 4228309015) (lf 7231799291609604079624) (lf 4228309015) (lf 4228309015)) (lf 999920078253801626) (lf 3522861)) (node (node (lf 14698111123) (lf 8633941016587685855284) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 999876089399083020) (lf 13624713411) (lf 13624713411)) (lf 131407277777095) (lf 3285391)) (node (node (lf 15235080355) (lf 8265060184905422045248) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173263995074) (lf 972885277557686308) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 13503516619794991923246) (lf 105565330604086)) (node (node (lf 33538124849165) (lf 9150639020528540401750) (lf 33538124849165) (lf 33538124849165)) (lf 119311307530389) (lf 1121531563521933528) (lf 8043591149838238384156)))) (node (node (node (node (lf 106663500726404) (lf 7822338307344378200092) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449468967) (lf 131956831289446) (lf 7449468967) (lf 7449468967)) (lf 119311441649815) (lf 3293449)) (node (node (lf 1204243) (lf 7084369473998944649260) (lf 1204243) (lf 1204243)) (node (lf 8120705077) (lf 765686708812726280) (lf 8120705077) (lf 8120705077)) (lf 123710025162959) (lf 3260743)) (node (node (lf 990879889489035404) (lf 8855419039062914973748) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 116561454579844) (lf 882786896194338836) (lf 116561454579844) (lf 116561454579844)) (lf 66528037642343) (lf 3416479)) (node (node (lf 26940786663461) (lf 123158187999296) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 7305793455477668479024) (lf 1695823) (lf 1695823)) (lf 1007735) (lf 1671244))) (node (node (node (lf 9664798852) (lf 9150593952646429409308) (lf 9664798852) (lf 9664798852)) (node (lf 132504104607913) (lf 882786899080019988) (lf 132504104607913) (lf 132504104607913)) (lf 66526426882133) (lf 3293463)) (node (node (lf 10182836931262867980292) (lf 116559775957036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362575901) (lf 8560181037701221892104) (lf 4362575901) (lf 4362575901)) (lf 123709890961569) (lf 3539285)) (node (node (lf 12819095707) (lf 8633941017687197483062) (lf 12819095707) (lf 12819095707)) (node (lf 7047094343) (lf 7305766419586253045782) (lf 7047094343) (lf 7047094343)) (lf 136355549880488) (lf 1277980)) (node (node (lf 7046832169) (lf 9150593979034708475980) (lf 7046832169) (lf 7046832169)) (node (lf 16040845519) (lf 1044942872669454404) (lf 16040845519) (lf 16040845519)) (lf 2023603) (lf 1835104))) (node (node (node (lf 918820095555379332) (lf 8855247895680004816936) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1466531) (lf 134705744511056) (lf 1466531) (lf 1466531)) (lf 136354476007636) (lf 3211559)) (node (node (lf 117658348609682) (lf 7084369478396991160372) (lf 117658348609682) (lf 117658348609682)) (node (lf 4362477601) (lf 7231790286609372577804) (lf 4362477601) (lf 4362477601)) (lf 1603338648525766692) (lf 3424613)) (node (node (lf 864779649745649808) (lf 119858981978166) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12175256455500821782594) (lf 7231889376796291186720) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 15906726061) (lf 128654404042796)) (node (node (lf 15772000427) (lf 128657088397396) (lf 15772000427) (lf 15772000427)) (lf 14698602707) (lf 16712130775) (lf 7084324429206577840156))) (node (node (node (lf 2214731789) (lf 119858042454056) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 7231844327605877866504) (lf 100617327796375) (lf 100617327796375)) (lf 14832853197) (lf 3260721)) (node (node (lf 18143888236557) (lf 7822338320538517733428) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 6493974571253223391252) (lf 14161600707) (lf 14161600707)) (lf 131407143526599) (lf 3408241)) (node (node (lf 3557105701) (lf 7896161332227578953792) (lf 3557105701) (lf 3557105701)) (node (lf 44535388921869) (lf 118753162035236) (lf 44535388921869) (lf 44535388921869)) (lf 131957436235982) (lf 131953610063926)) (node (node (lf 97318390292621) (lf 8634085152666482901082) (lf 97318390292621) (lf 97318390292621)) (lf 9003002018649834406084) (lf 1007677) (lf 9150395794262824747036)))) (node (node (node (node (lf 4630585349) (lf 112160655638556) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 134700107522068) (lf 62126769446957) (lf 62126769446957)) (lf 122609976533143) (lf 3293453)) (node (node (lf 10134659219) (lf 7527136367765052981292) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732671016) (lf 7305766411889671651336) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 1008928926708973726) (lf 3490121)) (node (node (lf 4228128799) (lf 9150593965840568942644) (lf 4228128799) (lf 4228128799)) (node (lf 56630687948871) (lf 891794095449096212) (lf 56630687948871) (lf 56630687948871)) (lf 925801) (lf 3539325)) (node (node (lf 3288670247) (lf 9150666030031676768320) (lf 3288670247) (lf 3288670247)) (node (lf 7449747535) (lf 7305793463174249873470) (lf 7449747535) (lf 7449747535)) (lf 1007699) (lf 131955623329876))) (node (node (node (lf 92368641532036) (lf 9150638988642703196188) (lf 92368641532036) (lf 92368641532036)) (node (lf 1080961228892078224) (lf 1103500665894404116) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6510288981) (lf 3326235)) (node (node (lf 954848892909928580) (lf 8855419034664868462636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 999873890375827464) (lf 1564735) (lf 1564735)) (lf 123709823844512) (lf 3440987)) (node (node (lf 14966841503) (lf 112162400469046) (lf 14966841503) (lf 14966841503)) (node (lf 5973352517) (lf 7969876227838769135638) (lf 5973352517) (lf 5973352517)) (lf 13355992209000575549482) (lf 105564391079976)) (node (node (lf 128104447402121) (lf 128656551526476) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965261) (lf 999907975236288582) (lf 7583965261) (lf 7583965261)) (lf 1108019663920054450) (lf 136355146301546))) (node (node (node (lf 385041) (lf 100066832859176) (lf 385041) (lf 385041)) (node (lf 4094074901) (lf 7231754255613330292744) (lf 4094074901) (lf 4094074901)) (lf 12765696389844703002650) (lf 3326247)) (node (node (lf 1269787) (lf 8633895980591412068404) (lf 1269787) (lf 1269787)) (node (lf 12953567408) (lf 7969660049559096819724) (lf 12953567408) (lf 12953567408)) (lf 61029942616135) (lf 3359079)) (node (node (lf 1008911880453079184) (lf 8855491097756464660534) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 120410416455883) (lf 8191237162221244547104) (lf 120410416455883) (lf 120410416455883)) (lf 1080994218401956012) (lf 105565196386356)) (node (node (lf 26941055131685) (lf 8855419057754612645974) (lf 26941055131685) (lf 26941055131685)) (lf 1744981) (lf 16577650871) (lf 8633850931400998748188))) (node (node (node (lf 3288473609) (lf 128654135607336) (lf 3288473609) (lf 3288473609)) (node (lf 135801968320663) (lf 882780298319003656) (lf 135801968320663) (lf 135801968320663)) (lf 15101304989) (lf 3473717)) (node (node (lf 18143888187405) (lf 112162266251316) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 720657309608706068) (lf 1613893) (lf 1613893)) (lf 135805726941351) (lf 3424627)) (node (node (lf 56628540153895) (lf 8634031095177303195712) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495237412451287052) (lf 8191210143922015158310) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 62129856913457) (lf 116561118134336)) (node (node (lf 129754184655018) (lf 126458467762266) (lf 129754184655018) (lf 129754184655018)) (lf 1761367) (lf 16376496348) (lf 8043600157037493141532))))))
set_option maxRecDepth 524288 in
private def p21841 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22332c55703fd187609d8c448c271a442fc41e38d7216a20e8c1e3040e316400181d085e7077c0b381d0808f011c309861c85e30bcc17885be8ca700cc6208c4a82f705ec329866485871844144c68905850a0614085b705111c2e2f2829e8e070eac62141d1840e074237fc027006d1bee08e8c4e8de7082c64346f187463182377c11d01951bae08e8c888a8317cc2a0453f8be614fa29ec5f30a7911762fa845c88c317d4230445f8bea117a36bc70b0dfd1a76385869c8da31c2c36b46a58e2e1a92320c7170c81180e38186028ca71c0c32946218e1e1882349c70f0dd51a4634986908d071a4c341466f8d2619ba323c6930c8d1b3e36886ce8d871b4436146b98da21ae235ac6d10d691aa636886a88d3f1b4434f46458da21912373c6fb0dcd1a9e37d86a68db31bec36c46078e42181a370c7210dc11b7e39086de8d1b1a3437946c78d1a1b1a355c68d0d551b1636286f08d0f1b1434346858dde1a12327c6ef0c9d17e638f85f88e031c742fc46fd8e3617e22d4c7010b51181e37e85a88013181c00446038c06002207ac07d01e9312e04e8c4a8137046c04d4bf78bea31f22f6c5d70bd90fe62e183f887f7170c1fd43f78b860fda1fec5c307f9099e2e2826684d3171413445eb8b8217aa2f7c5c10bdd2fbe2e28bf697cb0bd45f7466180522f920e8c66103a132062e88bd881eb3204019409b813603d407044cb8996005a662c5550bfd19b637d866c8c271c0c3098032998704bc06a4cc18416020c16a8220997f12d40ad468b8d8a1a2a32ec2710cb932f6048803c8d471a343514cbb9116230414b88a2997304bc0384039837e00e265bccb1031d32d60078324996713d40c746278a5a00e2034c62700d132c600680388c3318640244caf876a01c2656c09100e132ae014803f838200fa316c6ef0c5932a626e83248d2b18e434a4bfd97fa051a629cc5300d11c4634a86a18e221a82653c23300e132960498158994700b402b4c55813a048c0348c5501953286139865c993f01b41214c9d80360122315c62b00d1326e20280ca993300b402a4c9782ce079c0e74c9584de0322649c1df044118863108068992301a4310870f0ce20b5c1124c8f82d230ee61d81828337066c00e8032991b06b400e8221006631dc33a4c8b85da0c8a644c07d0342082432e4c8785aa0892642c2d30585310e08c806b0ada0b0c2bd82cf0485197600086c50cba060400280031885000630b86370001314e62981848c9301a43248146990704f420980d68d331a3434c46198c3201a2640cc79028931fe63b861c98fb0f34244845e97fb315c326466783a2011c30fc6670d8a187a398c79d016a1cc2307c60f0d691af638b86bc8e131c2c38446298c5201a2357c7170d5d19863308bfd044131ee0c5828298cb022463246598e06196263cc64d18ef1c0c3094c7580d231540674c738ce20892111cc3704452f662d485f917b21bf2638c4d5187f16a461f86d298df2fcc26a47198e3217e2634c02518d1198e388866298a7314c32c4c6d82a60b9230cc6210e1e1862635c02d00b131a6044803698cf01e40f6822298cb009402a4c63804a009c08a46258c4a01a2630c2eb080a0c8262fc01b00653176014803698b716043e24633803601d437c4605804e2f92300c07f036a01a431086250c0218143088633000300cc00080c898b3011c110861b8c361c4433946798cf201a262bc7030c6531563198c538e06189233cc62717f20322304c6090cf13146130876c8c5f1c3c3174c4f803a01f437cc03300d21be4308463d8dde18f2626c07d0065312e09180c898930b5c11046558e1e195231cc7110c71188e3118068988f01a4324c6f90c91311604f80d48c6b18d4377865a988703240198c418c5e1c3c3084c3f8e421bf261ec6090cb91b8e38b86e29877197403486090c5130e61108c3780d219c437cc70f0c41183630686f8986b00a401c4c338766128a618c2370b2917b62e184490bd930be0b6816f0b7d302e2428c0a8c1f183c3864c2d8b8617fa615c5c90a36179a614c5e70c161c1a33dc7170cf51c4e38985f8984f14c411d4c258786308e38a84ae880f173c18e84069843176460f4bf189621c56364860b8c161c542fc467d8bf22fc433e4c1f8b8217b237fc6ff0b51307632186b18e161ac260dc5c10a5617542f54c198d5a1aee39086ba982f1aec3908704982b054c25f4c1385560ab412b81da98231c2c33e4c0f847201c2606c485009605440894c0b829e012c0894c098b5a2f7a603c55508ee0d941c646cb8e121c2c3654c05886a300e1e483e48627002c00983129803107c20d80ac97ff0eb417a837084cb17141324bfd8e1e19c2344c70f0d112fee036806f02b11a5e34b8bf98dde18d25fbc24f04c92fd626d8bf38bf21b5c5f8c70b0e312fbe1d6832297db0ebc1b84beb8b1a2fa61db807097cf11f41c943c587320f125f2c08f006d058623e839482b70584035815a97c715742ff45f18b8217c2216c5370a6617542f64427885a16d4213449f85da0c9224ec49f00de12725f0c55d0b5e2f7e24285fe97bb17d41aa845d17b717e435d8bd98e421c4a5ebc7070dab1c5c36a4bd588fa17fa5e9c5f506aa11821eac501179d0f4e1e983d5002d2f4610f8588979f05ac0c94bcd8bea12241e6845c979710e41de831d06a1) (ReplayFast.packedGroup 6 0x20c624469782521a5a0e8c07903a107b62ab8dcc804300840f64331867a0cc26cec1251b3936362e18d8c9a9304cc6a44c95824e3252379c0830de5381e23c8e069bf311d46fc42e987320ba26e1c1391b8529962428a649c2304bc06b4d2f812234ba678c47919e100fe048803e993b01d464e45b989d616e202ec55b0aa61564707805d00da016c02c8e05001e0dba02ec55b0aa61564707836d06d63814007805c9c1f37fc70480589c1b0db41b583d11c170bbc1fe4e09801a076a703c0eb08dd38162fe8e0381d6380623685bd055d37fe0368dfd83b600541b5470f87661c3a6fdc1531b0d37e60758dd89bef09441414d5b82ee356a6fac5890282086c1724df38d520c141bf4df18a5e2dfa6f7c50f0bd537b618284d29bd7093c1554de983be33026f3c165033206026cbc1691b2d37961848d3e9bc70aec15e88929bc311ec1fc4ddf86722eba023c3051375006e00d80469867106c61946358c6a03326eec165042a06026edc7d906121f6a6ecc3d108d90d5e3bd876d051e1f1a174c2e906ea0d5a6ebc4ef198537560b581da808f01d40234dd3811e00f23e4c7c902ea05dc3e947c98f9205e43e54dd18476156c1214dbd88fe36f26e7c13b059937360eb81fe8b7316cc2d685b9037a30bc0c74db3812236ca6e5c485022d372624083fc9b8f0cb455f4dc587960f926ddc1651b751c5638a84b29b87119c0784dc18252326a5d7cbaf06860d1c5e04baf97520d345d74a73865a29ca198c33706611bae13986ea83db07b40244dbf8b6e10ba6dec55b0bfd36ee0cb8dac95772aec1bc8a6286630cc4553450b8b8a2f7a283c50b0b66141a532c55d00a60e5207bc0f714c936e60bc84da9b6f13042694db586720d0c5894a6994d60cb45344d83886205045f84cf38bb217aa203cd8319e5078e2e781e3080d36ce0e0803c9b63151c2a485049b5f0b440cf82249b5b082461d4dab84a20aaa6d4c41701ad369e0b282170305369606180bd1b47120c1fb4da1805200ea394c729052e1c926cfc06d0af1367622d80e2819f048c04e80ce9b3704a431443d987b20bf42df4d9985de00bc00b4d97841e061a6cac155097505460a88d869b271bf4373853c9b231d2402287269b1f17242f34d8d879e177c2df4d8b860e362626184d29b0f11fc25d4d85860a148c2694d83887e147c1838d0e87c3168c1f084d89b0317f46bfc113022200ac02c4d7d8a2a1304269837d1af71aa436d4d798bbe109268dcd1b0a7935de2b184c50a7935d62ae8053040135ce016805c9ae3006c30c4b6784de2d9a6b7c5d1098a2f626b6cb8304e22cf25bfc5d50bd52ce659c827116fd35ae11f82e49ad3112c6894d67861216a62d48d658d6a0f926b1c355179919fe36c867e9ac311ec2238d009abf17e432381069abb130c26a4d5b8a42135235bc6830d6d35661e884709aaf121c22f44e989d216fa6aac6d909a533be2208cee8c1f183c1f34d53888235461e58cef99de1c626a7cd1507c935362f387070daa182c2ce84d482e705ac0c7417182e205cc2df46bd8b7e05cc15744b1979a10ec24486bd0d9212c26a5c2070c511c461d082eb06421c441ad4d49896a12825afc3a30c412d765ae84a7095a2d7a5aecbb909562d726a3c08d03ee01626a2c0931a8704c40384b7b826601c254dc3b506512a465488a9b034a2dea548c1b7033e06d45484d41860e2fd2678c3d719e134fe26184d89a7b0ddc1ba8ad6967f022c56e468d86960d0c59f46698d1a19a269dc5010325026604c809d1591132626485dd0b7d34e602682009a6f01b465b4d358b020892699c40f1a630ecc1944d1f875a347a697c1bb047d34b60fd808d00b1216616282510551215e42b851d0a42216242bc92b0a4a215a695c4c109a931c61e4843307cd17de2fb84c118e134a629285e69a4f11ec1fb40c787ae11b2060c0c700160302692c6410d91348e1e883f69a43154c2ff4d1f85ea0c9268ec5b5183d346e2698d198da21b9218cc55d06230c4400783189a2f1bf430685889a2b1ad43804d138bae307a688c47507a20fe2687c6af0daa134c2d183e49a1b0f441fe4d0b8bbe10ba684c2370b1d341e1e783fa9a0b1bf4681c6e70a8134061e783f88cd71b843354cff8b8a17fa67ec1d7055d33ee21884b899f3054c1704cf788ee0d942354cf588f233c2679c6c9095d33c6075846c99df1ac41f34ced846e0b92675c44107ca0bfc1ca4ce98b5617fa673c5af0bfd05460a8814b00e133960498156817702ec1334ce384620b922a6c1d70a993386118859099bf02ec1344cdd8a82179c38486e499b708a416f4cd98286041266bc4c30a8133561e5846099a7302c0384cd188ee11c2667c36d06e20bbc0b04697880a1bc434b80ce999b131c2a54cab84160b545cdc6290d160b025ccc47f022d2e5e5cc8b9b068a2e5a5ccc33306762e62333c091195513f610781690ccd132e26684ca89ef13dc27e85be999712046164cc9890617fa663c2f905ee16fa661c3b5064909361268264991315542a74c878b1608fa63ec2cd0c97094415741458c72192c0a24c61858e01c25f4c13f17d131660488036989f155c1014c459986002c01b4c43876e15da390c63503091c7e2a9854e8e3b0ecc191471b89020fe238bc41f06451c3e176840f06451ae600a83148c5b17042ff40098c5a)) (q (ReplayFast.packedGroup 6 0x373472184c3147a150415d86e9101a202c3618bcc904337347218a3d05761b043e64801933a0a54145885c8fcb0a5443f46c1860e05dc5b88b5509562db229bc37105f60bf41168bff039a0d4c37589290a6e0a842df85d50af216342878e3e8a6f074c0e682ab1b5616dc0c685370b1a14242bc45378a1e38f2258c37105de07dc1ca42a780e2350c0978dbf055501361158371054e008c17d82e317fe07341a98205008201341c28071129a14dc0a08d43025e0aac6d585b7085e20843608dcd096228fa360ca251c422914417882c8a6f0d4c1158bff05c60dc41778013001e031401182a7040a0e140268071129a073436082cb0a6e18645128a3b1c3a288c400883e8a6f24a447a87e5039a14da360c1cd1b5628a430c8a250f661b044eb4a29925223d47118a3c929b12ec2ff8d431c6d20be15980b50212190c3588c71052e0a2c4a644b1947a0aec40688130962202a416c82f107e12c44164821945228ac41087f0945728a447a85370fde1fdc25887ec9453245448e89270962243a511c0b502862bf457d832d15fd215614a829710f91b065148a52889f385447a8a3d056e1fdc14d87ca854f18b41c28204804708ac1b8801305de0b8c5ff81cd06a6077406f82a7054a03c408c812d089e07dc1168ccf1446008c3604619947a0acc681402386e6008c0e683e39b9a295c70c40238026003c0628e21102226740118a5310aa28ea011c8110b16294c51d80b507c6050c5158a4f15962bf45818b0715f22bd403d8023074e086430c485587c602d40a18a4f15ea134458246c18026003c06282ef05fa0bec1a983950bf616fc2e388550d8214dc3f787eb0fe21fdc52187ca90ab241c48a891d10aa249c521ccd507c6305c6944a2386e2004c00780c505de0bf417d81cd06a617042df85d50bae15e42c6850f0bd239045118b01147a271639889cf138a290a511ce450566288c51e836294470f8c51187369c8b340c4ce4e4394ae203a720c6eb1c7f1d9c71ec4c30a821b94313c6d11b15113e115844f0c4d38ee1f18a429c732c0451e4d0394ae2052313c2a706e20bbc17e82fb072a17ec31349058fd6241448489011497050c25846eb96022bda360c6c111d1189e2c88e3b0b29113e1158371002603c4096813500d60a9400780c505de0bec1718bff06a60e1471c84bb1a0612ec0e685910b2a17fc2bc85c10b56189c278842f0dd6113c5258a3e9a07003c2c885950bfe15e42e085ab0c4e13c421786eb089e292c1b189ce8d8323ac66a84c31a061b0271cc1cd0b22165425d85ff0b8216ac2178579089e189c27886eb14962562171c23117c20dc400982fb05fa0bbc1718e39072a17ec2c88595145a0a8471dc5bf09da15e271cc23117c201341c280710bfe0b1c71bc5b105550b8e15280f1025a0b8a5f0c3b10b2108ae5f0822a9c2b23bc70a89268e830a643a04d6f848e35ba71ac2b30c27184c16c4e3392fe0a544354e319a3215025f0c47701d62f8423644e5863a1392716c307180908ae1158e2c9c5f0f0c50c4e2d88ee339e673846c926f0a5c49b4e2b933638a6145896090030a444004e27933a389614b8a1a9c470adc3f24a4d8ff20adc47a422b949a08aa710ce1d12fd366636b86e4949b11dc1af8a4d009a12ec049820494a3086c1024a45852e283251fca3d05760acc4074a3b941a288614b899292b31fc448e882191da14de26182b71a0914a6147895886c720d44f280b5060e10d458c422b8a5211dc0e683530bfe08ac482882114ae273a115c5ad0b5617040e982a5054e03bc2948a5108ee0d7c1b1837303ba0e5452680171b3200a41028233045615d429b8921144206340b9850506460a1420b8e21147628fc1a48a4494432884710c0b5107128865108a269a0b17cc6824e1f82861c5270ec29713a9386e68c84d49c33204c14c87cc9b9b0acc51e4d7193360a644304d5f85760acc40a481185760acc4084d25860e34fa60ec7070bcd2d7614782990e792cb605a83eb183a040a3fac7f509862952580cb0105760acc4044b018fd60adc4744af7947a241a52bc2bb14791fd652a85410dca1b8c36886f714ae0adc3fa8a5b8a3e362a52bc8f10a3e0f0c2c44a558fe60adc4774a4f816a292460e83ea9493050c0814a2f8786345a4e2ca3d08722712515c0b514551f963fb82910fc928b611882de9457050c2598d25020528a605a814315ee0b4457c4a23816a050c5804857851e2512421c28f0ee5209e05080c48a53294423b835f06c603bc0e985ff149a005c2e08395005e00a41028093046608ac29b8a4f10ae28a4515884314461f3c4148529104d288e07f8a49069a288a421c5c10a6e293c05a85230a3e210a515ca41147612ac5174a29945628b42558a28949f293c52d84ab14ad28865208a3b146a28cc510839d00f604ac10a8d7094a30d7c0268a4d81da01c2525ca4b094e12b45264a4396022c9c2558b2c947b17cc5284a31816a291c5218a3d095628c2529c297107d294638986e119ad291e15d80b51abd28964cd8937851e24da375ca4714a2292452a8a530dd628921f1c4311b9a129c2568b5d07c62c0a6e6cdcd176a12a45ad4e178b9a239252cc29111c9292e52584ab14b1385614d88549c2717cc4944dcd87c62ca42548afe9b5f082c6d7465d834a19726bec3051af934d60438d349893) (q (ReplayFast.packedGroup 6 0x8c115436384a20b2c154422b8c5a2c1471341f795fa0574037837105f618b40118b0517fe0d4c0fb813702760abc2db842f06c507de709806f06e20bbc5828353055a037c1ca8041124229342fc87010c8e1b0c66a87ef19b223aa0aec02302ba0abc2d885fe82bb18b40118afd160a2ffc1a980df045603c40ae882704b20aa415f82cd03ee19044748a3b930a241614b89da91d3240c48288e88c83008c1a983630c8228ec4cb820300820a5c3e8c5f3148e20da320c35300460d8c7138b2b056607fc10d822d040601043208297052a1f42595cd5f160f17cc10180410e0228c43618cd510190d8e1b189208c83050c66c864105b10d8e1b188f4960b08c40ff4b03855204dc07846418c821a3a57fc5f3098631ba57ec02306be11dc70080ed194e07fa57ac5f30986364a52acca71a7201c2525c5db0a1926262e6894e926b005c05e8e0a902301bc16646cb8d96179a2a0c98d179a2622117c81114a90576096815d01e201b400983708457002c00780f100de0dc2011c023045607341a98a3f149608bc2a0893515e92be614b877e95e30a5c1478932926b15041178a3f039a24d2528c2970f1528ae14b8990926b0d4c5158a5114791ece14789348a831ecc1178a3f039a0d4c2a08053039a27642618cd70dca1b446ad8a5310d915066fd83531456014c502848513f2130c28e84410a821b9438486b10bce166c67547b38f661214522c62d13b527161e486d68f6708bc0e68353145612143168a06845f28fc522851713ae014c6fd8a030f660f2c22089c5143208bc28e8a150bce171c2e6829912c621fc12882c518f5294e1148204949708ac0118a3f039a292c5118a5306a62bc457acdcd13092bc61a98a2b9456335a52bcdcd1345294e51188e114a30acc3c14a2394463382525c22b004628fc5118a4a949f037c66a4a4b948a338428b4a45890a290e31687be947f07341a987671236335c4858a2b8796014c24283530dca1ba435886c319aa037c08a80af07d20bfc53248db91d20a4446d4a2985222372512c0c302291bae0e6876714460d4c375858c94470ec41b882ef14c9284e009800f0185271624287070d5e33aa4acc47d0c5923860e6886186a628f241ec44b105b175c212480b851e2542400c6b50db51f965ed8cd483a7074c3f746c1852e263228bc297133908be28b8d8e80630a4447040238062008c1158353045d186615d82b310250f8e3fb82b711e508be0e6822f0c321b043f283e31002147471e4801947a0aec42347e5839a1f923fac2c51b551b063ce884108fa0aec05a8a030bea0f2c38c86b119f60f9a30cc929125a24bc28e86c0845f08bc30c83e30fea28f415d88388feb295c423844110660f2c2618a3d0a821b94358825f07cd1f9652b88448c33275c3d98841057602d450d8441140617d46a8422f925228f44858765125a24bc22087f9098614742a086e50dd21c2435886c30bce246c2cd8cd501f60f9a018c22b0b820d4c2ff847d006207341178619099d08be11789288ba334541f442a787861c52117c8111406210450789d70bea0f2c05a87130e021aec35a8bcd07ce27c42188d12806300c4037806d0456008c2e085ff070a07341a9822f0fca33cc5bf82a70be628f415d882b108a20f44198805098635dc1e582470ba23662153c92d1246144415347e58a1e1bac71e83e28dd7143c360ce3d12150a9e49689230ac635dc37186f714a2161a117c22f16fe33cc4948a031082275c50a89630bea0f2c15d84c1048e3202117c9290a1e0a9c29785fb045d0a9e2e085ff08fa14cc114815905c908be42082bb054d074e15b88ea806308ac01185c10bfe11f41c281d3045e00c4227435d8baa1412018c3710026003c0628575039a0d4c287852f006224a440882050436283c50c8e2f140617d468b40318c3200c44ac42a79406275c2fa8d40845f074c1b8801305fa0bec5ff81cd06a6081410d824300d603c41ae822f04a20a9c40589590dd61fd451e42a7900224a2117c5c10b7e0aac2ec82cc83a70dc417e82fb0aea074c5ff8205045e08a403882c70d8214cc170812d054e11442f846c18b82175428685bf04a206322fdc17710fd113e2f585f10bae11421f1ca3d057620aa1c1c0b50e6d0d7617d80130b82175c21783d904a20352018c92d0ff2248c26285630786341457881011655008e11581cd06a60b8c011835d076220b42fd847d070a0e0c2c8858d045a00c422783e3105d113e116844e899f293451e40318a1e08b4037806d02ba074c0e683530a56133c0188e4110161f944c9897f0d822182018c5d7018200f4018894d802e096442ec3db0b7d20b61d8882c90ab055c25d482d8b2208b431682e3039a0d4c41683e310a920861e5882119a92156116862d105f21546b8482d845a18b40e6844e904330641f24537898638c426944b1852e284a1b1c91b0ff2244c525892e83ef0f6c0688d0a809b0c1c6878706804708ac17181cd06a6008c02681f7045a329c66784b10bf60d8c29b882d05961864410482d839a0d4c30c8dab104321545124537839a0d4c227436386e20bbc17e822d0466004c00780c505f607341a98537105a0a846a185bf0baa175c2bc858d0bd20d8c71c882106c7204439889c51c760d8a416c37105de0bec5ff81cd06a636ac4008e39039a0d4c41082a71017) (ReplayFast.packedGroup 6 0x258a41bc5dd1bed205615d82cf0bfe16bc50f8a3914662904513846d0bf20e9c06f82a50c8e040c51a828f024201dc10a8b9a901f02d415d81cd0be61c0468286b50b46110c1f3442f9c2610bc0adc88f057a056a217c80f110e0c2466b86e50da2362428785250b2a08dc42440c78212383c0e68353106e10bc063883b13362054479483b90760acc51e8a1a907720ec49340c7885e04243f88e091c1e07341a980c71102267440aca3d0572227c40a87d691031f9c431c47910c303ac51240c7885e042470781cd052e0d4c709883b111e1fcc15a847901d60454380846d018e02bc35a83c707cd20ee51e82b5110e1f4c40ac30919ae11e407581150dca11b405786b1078e0fa2217c109106e07341a9842f102a25cc4cd88f31152130c1848cd702f2346426c4815821210bc41b8815143520de6ff8dfd104f0ec45f08c270b19205615b88e0885f04240e6842f06a620544ce881b8576218240ac88511de203e15e8a3c885f042414b880e818f10c41a980c7097210ba407c2b706a607347098a3d02b51fc600881da82b7223c47d8309008a1c04354837e82132bf41c2815b021218b423182ad055e09443f88b0505991fc6035806f06d6003c02b82028457242411589828fdb2bc446d41098212056c582881b15fa0e14084815b160a2c043f889db0be60a5c3f689688fe317cc48488f70fdb1bf436c84c31b0919fe33f82628e6305dc0ff822d11011a063f8826282130424340815b160a2672340ce251251042657e838502b62c141a98109102a17cc3fc82b30e021aa414b881d0612209a084c5f302b62c14340810908e6380406f88f5016a0aec3f646818be62bf40ad82b7021211cc3988e010b62037c15482bf0d0202d43f6c5f90c8e1fb4081468186a61a043f6c141097504260ad8b0502b62bf41c2835302121fb45068993052e24723f8c5a707d11fb62f987ed132a20dc4db82b710751fb63f6880f052e1fc23f6c5f310c623b43f6896e90c70adc14b85f3107623e2084c1090e531efc4ce8691852e24a2084c15b15fa0e141a985f30e5204243fb881d10260c241598690821317cc084897311e61fb618482bb0d231fb438041098be60adc0a188d90bf202d434886471492042406f8041055a080415f886291b317cc47e883b8e020c243f6c6a9104d1ca60ad8afd070a1ca4220883b11ea02d415d85f30fda25d241dc29702860adc1a9883b08c617fc2d882a9057e1a062f988ff061217e4340869110c7086c16c483b855e094452c48358ac220c6287858c905f1ad41f5482786fe010410148239af60dfa40dce21120d205e4b9828b1279203614789308fff239c14888d88fdf0a5c4ba473188e617fa267c3dd01de11b20adc1cd15fa0e141a9815b04621cc426787ef0c5a11cc60d85950a1e14c43ff89a5139e201c4e847ff947a335c15d86e510461f3c36881771a551fbe57e84cf02b61cc411887ef13aa1f3442b47ef839a0e141a98a3d0986335c15d86e5102e20a42fdc6d11b09133e0ad87310462073457e838506a61fbc316847308c61fd460d84cf0b2a14c43ff85fb106a20ec403c3bd1af917ee18482bb016a1a0421385a10bf6098a3ffc93b051a218a267ca3d19ae0aec37486a9099e207a3f7cafd070a056c118873106a607343f787cd14361fee14789628fdf28f466b82bb0dd21aa4267881d0f9a0a3c3fd47cd858a0b7a398c15b12162bf44948231039a0d4c66b86e90d5223fc267c309099d1a0638086a9099f0dfc0208204884f1a0434186b50bf2167c1f4415b839a0e141a9880d099e073457e838506a6056c11782b30576201c66b83090dca1ba436886a91bca0dfc0bb8041040a08b43e6415b8ffe0f5c26781cd15fa10dc1c28353084e28f43f7883d062203040ad873110360c2451b87e49037206c4b889b5060e209a213c431084a109c6bc85b70b56373c15584630bfd209e0a18afa8fff07341c283530ffe20365808a3d13ad0d76295835c8fff133c1c28d5f099e073457e838506a61ffc3168473101a28f4413843f13c9209e2198a0e901b073451e8841147a02d44df830907d61acc35a86d90e02167426984d90a1e17ec11685948fff133c0e683530fdf28f44ce8a3d1c491fb618487e59a2a0faa3e8c7e90fda0c2460145378fd20c2429b46418792184e1848d4e899f0e141a981cd099d132612884c8899f133c494443785ea0eb41b5442f888210dc51e89e487c70f8c51e8926870b11e41b1c0eb19cd08ae145894682bb008c0ae8385040507de0788c7c82bb008c57e8b0506a618b40ae84bb097217fc0a0842f086216c415782a901be0afc52a83b10b22086c116822b160207dc71985f31c6a2612115c22b105e0d8c15982bb101a12c6183882086c717cc71a85f30fca20341838b2c845729340fbce130c2623d20aec62d00462c140ae8a3b12150576011815d085e2bf4037837105de004c00780c505f618b45828bff06a607dc11583630962265a217c12d02620ab21b1c62d1abe0d8c1ca80410fa2190409b813b055e09142db842f0be6130c38086c30fde0f2c5e68bd9131227d23f7c9570522281a320cd5f06c60ab406f86408fa3357c2f98b0701be0ab4157813b0b6e10bc38086c313222f344c546418c821f4414b85f3148e203a320c5f3160e28c438086c319aa1ffc14888308457)))) (q (q (ReplayFast.packedGroup 6 0x73451e41d386e2003c23e8ccf1b2a0152062c0f3018e03140ae87d501f717cc1c240c581e60d4c1b6836f0762004c00780c501f6338441240fb81e60db4036836f001e015c177801300de0d4c07d40fd949e0aba07dc0fb039a056a07dc0f319ae28f437481d3056e1b0c66a88e701f603f41848ad682b703c40fb82ac818f056c4eb80c70ab615643fe815b0a6e20aa29ec66d0dce07d429e821b0ac2164a3edc40515c114de3ed82bb0be6031c0ad83530fd605e429b855913511fae2ad88b68a6f011437e8af515fe19b429b47db818e156c2ac87fd02b6222470988f70fd60af4022855911ee0d4c3ed48098be62122264c1cd19ad056e06385590ab60d4c3fe84c9108215642ad815b119e26fc15d80b5107513261a985f30992202415c8849107d225e6dd8ace907f031c2ad85590ffa20fc2ac872a907f132440480c70ab2156c05a82b90be6203c2f2c7010e321ad460885e49013031c2ad85590ffa20243f1482f905e1b6a404c80909920d4c05a82bb0612130c2f986fd0e021b6435386b509a60df41a483ea901320240634829846e164a409c25110b20b142ec8dd5050520262ac855b11651326063855b0ab21ff4264880883df0c2437286e90da21aa46f281ef06fd13261a988130ff217cc26448138ab223fa264c2bd109111a62ee87f510b211a470481710992005a404c0c70ab622523fec5fd020238123e7c5d9050510be2f9884911fd04261478896818f031c23b862d018e10bc084890b102611dc1b1882910120a3c14c87fd10621f3a409c42f120a242a084c3530212031c23b842f102520c6162823705bd204e48589d7116e0aec0bc8aff15ea1584522850f0a4a21b46848af88fb309442c7c5dd050d10be21787d9018e11dc08488310b1e0d8c316883e8b1f11dc1b1847706be247449e82b902f218b41a988130bfe16bc57a8aff08da158428780ed181e163a49ec62d0fc1247631687f6906310bc0638477148610bc3ec80c708ee04241a9891d106218b40e68dcd125d24763fc87e302f20acc2f988998dfa1b64692442f8fb2031c217847706c62102217c91d11321f64063847702120d8c23b893d05721f5c2ff85ab126210ba49ec5f311b124ee0bc852315fd247614b88998fb2031c23b889906c61fca44cc7d906a6247444c493190b20b144764395898634fc26a82ff0a1e0e542c685950082158410d853d0cd607d248ec6d30dc2335c0e688310ff123a60258a248fb3031c08487d9123a11dc52187fb08ee0a5c474899c923b17cc08480c70fb20aec1c2c3530709236e60782e48fb31f6449448238bb221823ecce1306a6236c23b835f06a624743ec8a3d15ea1c640e685610da21d7c70080ed1b16303c411491d898611dc1af835311b205ec2ff85af08da03b448e853d113e1b9248ecc0f0ac21642476cdd51bed23a642c82c50bfe37542d58df691c3079c66b48db856e0e1657a87190ac21b441c248d98e32227e36888998a46362a1c2c3850b192206615892290c70bfc2918d88906b2514145897e9047143c2c747e986fe35ec26c45fb89861b643738d89106a14f20f4c5610b19031e063883103d220ac0f485fb13ad1f6e6f987008bf707a408485fa8f971b446f784d48bf70d4c48585f3057617e433789a9116e01140bc8af515fe14de0fa85610a1e086c2c944638bf61c620f4c0c710621f6c4208109018e20c43ed81e90fc60ae42f983531092207a0f4c7d30fe61fa41a9881506a6384c3f985370fee07a4316850f08c60abc2db85ea8a6f1fa442482b50fce07a4287852518621f2a0f4c7e90612130c29b84d303d2208a424c3090e021c6451e86a90da20dfc0f38de4906311e470147db82121f6c41880b505760d4c46789bf107701140bc8309084e0dfc13186a70b421bf2418c35302b7384c0ad47db9062031c08487da904f01b441347db816a0aec2f983530e021aa441d88490fb6203a430c5310bd5203e2f985f90d06270440781790bb237bc57f484985760d4c40a88b2907717cc15d85f90d0602d438086b506a620ec2f2c17915fe098c2d385e507cd20ee15d828f1076216440a889890770aec40a8297113d20561848814906304241a9882591fe0c243ea8815898617cc38c8af50da2158441884d28fb70c24022837e8fb318b46f1404391fe1f540218a3c8fab0af444a417b857a0adc44240438612130c2f987010e322bd435486d104260dfc6f284d3008a010c0b38c970a4a05ea1c2c50f1b1504063f88e091c1e2182063c1090fe2382470780c702021f541c2886310490e160e68353070a1f6c15c8a3c8fab07341a988f7120e1fac23c84c319ae18b437285fb121104060638101102a275a080c353021207340638889057a2bda063c109039a0d4c0638101070a21041c287d519ae28f437282b90da21f646ed8de51b121f242878c3090371b446f247d58fd21f4c1848cd70dca1ba436886a91bca0dfc0f78a3c885f0a3c3ea4101818e04243f88e09039a03cc062842f0202205405a82bb143618b423187f5137e0c2421384a7919e129c4b14815839a206a407c8b3127e129e0bc824704c504061a98e1302b60d4c51e8353057a378c443862d19ae0c2423984630dca1ba444686b10d520dfc1be80fd02022bcc25383ea885f07341a9842f101e02d47078dd5086e2054231828f0fea) (ReplayFast.packedGroup 6 0x288a2fdc50d0046031c1b6836f0762005429681db0bf6276a313c513070917ee42c85e59086242a2e8c385113514b62ad8ce08a1b008c51d84b18046242a12ec28b12a107be50689ef179a28020e9c30702f7362c0b3cd650db501760bd87d3056a1f9a021c2b305760ae43eb4023818e008c2fe855b00ba15641b78013001e010c25c84310186059c494836f05de0d4c3ae817903a6037c08a83830dd1074e0e9830910421ec20e9c4b11365059e06380230086074c2ac836f001e004c1b680c317fe17f42ad82ef00de0d4c2f984b9086207bc1e5816704ba37ec15c83830d01074e1a985590ab617f425c843103a510be15c870084bb22cc1848d4f05660aec4558dfb0fc5074e47f889512360c241e583e50d661b6435386e71bca23841bf40438046031c2ac836d06de0bf41d88bff06a6010c1ae81d304b90a6e40388c883a7031c01180430ab20dbc17e836d07622ffc1ae855b06a605442f9836f05fa0db41d88bff06ba01bc1a981ef0796059c409823b0572202449f8d6f1375059e2f282b30dc9010e06380230ab2156c0e980c70046156c2ac857b008503ee282850d0a5a0632058c50f1051010e1a980fb06de00540ed804302ce21640f7829b0162235415c8626853717cc463829b137102c605882b908b907be2f988c3053626ca07dc92f11fe248444a891b0612110421783cb07ca07bc3598cd70db207946f2404380860aec07d86268087010c497448b93ee26bc40389fa84bb283c4df88071429008e01187c083d30c1c6a741d3940624a44678a1b141e26fc2fa83cb0572110430940c5887e0c1c1f2405393f226cc40389fe8047008c06280c717fe0d4c0e981e90cda014c6fd836d06de01bc1d88be1002a004c17d858d046e076c078883d0a1e1f2415785b7183e10c426184d50db61ad440f87d10bf60f2c33e41e98b8209745ef83530ff21f8c2e482b90a1e07a457a425d97fe0d4c1b6836f07620bf41ae858d0a1e05441c2823b918e232c40388b283a7008c2e080c706a617fc0ae836d06de01bc1d8801319c216340e9850f08fe056c0e68e3c82bb12140ae41d397fe0d4c1b6836f00de0ec417e8ce106ba05442e886e5056625d44cb88071331054649088ff100e248a029cdfb03a5008e0638023018a014c3b6848b08fa12ec25c8151086201b41d88be10b1a143c2e48153047614b412e838511a9122e1a9836d07621634287848a8cfb206433e87dc891717246c381530bca122c15986268b930e143f1448b8dd60acc2f2415186e2333c007808b02a20152029c0230916031c029835306da0ec467086ed134617244e046ed8ba20f2c37582b312ea110c2fd46eb852e20544ba46e58be628f438081cd0d86335406f8c7d055917464c889b30b930acc40a448b818a031c1a987f9123611fc2ff85b109161bac53284b9055e0bfc21880df1041122e48d83cb06a623fc67d85d084bb17cc51583cb052e22ac4cc82b9098a17243808bd90d6a09741f340fd8796353a011c0c5018e008c24580fc8c970b140c58836891717cc1a9864b0faa122c46a82b902f22262245c3cb17fe0d4c3f5848b1072231c604848505720e142ff8af50a1e144c2d585610a0a282a245c57b01620ae43728cd501be1fd422ec28f113902c622083cb0be62bd451e87190e26084c38486b10d7630ac1f3845d19aa02c4245848d0ada038431c86ec8fd70d4c1b683b10b1a143c1c288c7116611042fd438585720e123eaca0711860ae40bc8af515fe158428785251a1221da325c3530ff2246c4978921079611042fd88ff181212142ff85b10c961b9644f86be8c97110448d8bff06a633545e680df1226302c15782ab039a3754163807119ae0ec43728a4b0e1222022fdc3090bf61acc1f240fd8046031c1a980fd0c9622ac4d18731857224ea325c7310be60acc14b8a57039a1c4c35d828b19aa259c06f864a8e63264414b8a0681fb17cc44a891b11ea24bc15a8a3d14b21c4c0e682510d7603f233ec2b91011073e15a870082cf0db41b7801503b601bc2f9835302ce073c2f282b30e261aec66a80df0cc731f4609462791aa20244e045e58be622ac4ba829b857221220e7c9911366230c159880882cf225447a82b5085d008e063816704622f841b6815d004635d20b3c0c70536059c029c15d0046014c10141678be60d4c1b6839702ce268c4e082b3147a1c640e686d10e6237920b3c57b02ce0a5c4cb4167888207740b382b3132225d41e585d082cf11042f98a3d0e322bd438486d1042630ac2b686ed0cc6073c0b38de50fdd0a6e06280c706a61fe448d88f5125e24841e584410ba223fc51f8d75045a0a6c42d45d186120f9435986a70dce0dfc66b8041039a080a062c5e5018a031c3138929016a0aec2e88813094f280c25385f50cf9174649482bb016a03cc50185d1143617d41e581d319de283a313c0f3018a08bc06385e5125202d431346e9860e2c22340c1790e322c2c5848c110d62098c2d3832f07cd19b6413895906d9189e50188cf0bea05e438c8c110d620c1c34045e5818e03cc0ae836d07623384062822f0ba3280c49489bf0bea0f2c05a83090ba1074e23e81d30bfe12ec0378be10b620b6c60982a90fe203c207dc2bb016a17cc2f285f31186354c46340c5818a0aec07d45378be6189c38c438582f22bfa15bc15b03ef)) (q (ReplayFast.packedGroup 6 0x120c02b83b10b1a143c1a98151070a08ec29682031abe07da023c0430046012402e836d06de0bec17783b10b8617fc2ad82fd17fe0d7417180b10bc20d4c0a883fd015e130c2f980530476011c15c880f0b4e091c5ee895d0912253a023c23b057205e407640438092306c01184750092056c2e185ff0ab60d4c021881302a2130c1e884750be608ec15c81790e321b4403d84d9048e011c49f880712b9010e0ad835302a2008c0248df907a211d4236815b06a611d42e185ff0ab6010c2f987190da2031c17f8d3f02f208ea063c0430be617e432386fd0d4e0f4423a80df0bc20ff4057823b101e031c39b415b804611d40b040b1889220b2024c0230b86012405880b388f612ec02e836d06de01bc00a8013001e0bec177850d096224d2058c0b1125e008c059815b0cc7156c30cc5c31991056e024810506da0ec4059852d06de004c03780b106a6056c0e686191479189e60885a58b4a098a059c049020a02c401180b306de0bec241801506da076c037806d0cc62164313866985722352313c4c30be61c6431388d502f201ea331c483001e01640af811301be17cc30f87130d761c6426189c111aa05e403d85a717a61eba059c10501620d4c4e088d50166211a322c8ed0551189e12389668c3f0acc15c88a88ba30b3460940558056023402a40b181621db22e4c52b0b6e03ea29ec10d07f914ae0ed82ae8163012401180b114a1143623d8dfb126902c602e836f002a0db41d8852d03b62164296828f05321d2439e80b10709133e14b828f0edd12c61fe810b0bfe156c0ed866288d3148c22284d508c72f5c2f343e382f2213211cc2511b1905862ac8c2c820b008c02ec5c30ab212042ff40498be6008c2e1835307a211d46fc846d01be17fc2ad855900ba01243fb88fd1126378c15b404980ba008c1e884750092170c2ff855b1bf217cc1a981050fc20ae40bc84c30e3228f403d81cd048e2164401410580ba008c08285c308ea17fc2ad875a820b008c02e84750b8617fc2ac835301662702076c71900f7304436882630506136202ec0231bf201743fc805d004611d42e1807b0bfd031e15e84b080f715642ad8895057a23fc26185f308c50176011805d08ea170c2ff855b1bf2148c2e4405d8092008c23a85c30bfe15642ad84cf06a601ec2348353018e017203dc5c30bfe15642ad82bb147a073442c807b018f1174059c2bb0be61bf42618385008a05e4287853c80f726ec31388b280bb0a3c49f4049804637e411c83d108ea133c23680ed0a1a017406387350f120d4c23a8df907a211b4076810506e6010c06f85f3009223140bc871900f61b442e883f680f70d4c57a83850ac2143c28a85270516282443c895b0316141c5f284170fb101262f987190e022bd451e86d10c8a084c66c8a49015e02cc1fc83fd08620bfc70f8d3f00f605e464b861f0091031e0118df904720f4423a84cf08da03b4286805d008617cc063881d0fc2055e0bc871902871b44081c3051a7d031e01183d108ea37e4267846d01da130c11c850d00ba0d4c0638973020622a2063c02307a211d46fc84cf08da03b429584c30472143402e8353018e23144db810382f2011418287e8818f0f4423a846d01be031a02ec0df0be60d4c449805d02c2040c082c5590986055c25d41038fee23cc2f9891f0e321c041f181430da219140818105015e079c1fe85d185fe34fa0b0c7f711e6037c29588fd123e0114380864519b1055e0ab8093011616442ca81610ac2143c17f8d1a8a1b08e428682970e6222aa15bc701008a191435482b68a1b008c6fc87f90472008c6fc805d07a211d423680ed099e14343af855907a211d423680ed1bf20d4c2e88af50ac224842c88ce5097517462f987010c8a1c6436883d108ea11b406f8a49015e218c1fe450d80ba037c2f9857b06a614ac38c87010e121b4432286a90a1a174466c8a49015e2bd451e83f907fa3834109843105fe0e5c6158d3f0ada19a464b45d191ce12c4442452b8a560dac00a800f126914ae03688548a1b223447c84b1808a0ade1bf810705070bfc05783fc8473156c011815d88ea30b2063c5f305661c0432287190da2292405783fd05fe098469f40238046275c0ae82b70ab20a0c01180c717fe12c428685d10a5616341d88371002a0bf411c45d18ab217441d885788ba317442c6450d8962057415b8559050617045ef80231602306c45b89d302f2145457f415d856e156414185c102ba17fa15bc2830046031c15b850d121517ee11b81c48a1b2ffc1b6836f05f60bbc1d882fd06ba0b8c00a81930a5a17ec2c982370a1917ee1b683b10a5a174628785088a1b26a445b894913a621b4182817902fe2da2284c385116d0ade063836d050601bc1b782fb05fa0b8c1668bff0026005401182b703b60aa42db890b130a37bc14585d0856f0b8c1d8835d00de17041a9855b0bfe242c284847f16020ada284c949051625a44be880712f50b8e2e082510bb216fa141c50d004617ec25889db018e0b8c0118bff05060ec41b8801505fa15642bc81db10b219b411cc1db10b2165411b8239031a19f42db85088cdb143c336467d80e2076c16382a88507031c2ac82e30046163428782830cdb0a3c2e8428384a221643fa82c503b63754008801506e201bc0788bdf0b560a0a171c5590cda0b8c582466d8ab2) (q (ReplayFast.packedGroup 6 0x101e21f8406886f1a7c36d42fd8bae17ac2f6850f05fa22da1bfc5d70bda17ac485850f05fb0f2c0e9421d97de175c40985c101d611e467883d70932126c23886bd04b2035466985d7086e0dac215800f08921aa20f8cbef0eda0ae43ae4157890a03b20a8c917057222fa08ac1511251040e0ab811503de14fc1bf8bef03e2087435386fd0db217e40818929119e28641458963060a208c6dc852710fd040e29f837f17de055c08a81f1043a1a9c0f786fd0db217e408182fd0c8622da081c1570a7e0dfc5f7811503e2087435381ef0dfa1b642fc82fd0206187a2fcc8ff137e22cc0bc8d3f05fa0c1c4d4421d822a14fc1bf8bef02ae07c44ce88f506ba0bf4373898483e3191c3cb81ef0d4e1c4c35d81f1119e358c45d41f183de1bf436c87130d7617e4337873d125228644f8817917ee0a2c06f896304a2208c157887f039a08740f8473d86aa2f34489810382f2040a353c2b30a190df66f7838485fb175c241844905fa17bc17f86a682af2fbc29f811502ae0df2353c50f0fa9055e0f78a031186246c4d982b502ad0df60f788eb12da263445182b902f21bf436c86a71bca0df238ac3551091191e4ba898b1322267447a83cd09120d745ee45d187821c5229fc48501da0dfc3e241eb856a1bf436c8a5a83c3130c2c381e103d6386c0af41f586a6087c15a85f90cde07d402086fd0db234fc17f838e86ff1d7408a878b03de0ad430586f70a3e0dfa245c48b05160a5439e415f898614fa08ac5c101d611e40af85d10bae33c41eb849908e21af41b5824f04b2003c177811505fa030a2e8c7d70b7a0f44323415f81d617040af85d719e20f5c24d86bd04a2174235ec6bd0a55057e07587d30b7a14ac00683dd07a211e45f7815e820311e4075810108dd1f5e23c80eb19ea11c415b85408c8f11e40758bef0c8d1f562f98bf31b111f4e0758cd119ea0d7c15b84a08fa311e4075824f1bd619b415b813108de1f261c381128f4f05d439d4789860e37123c3c30701f9101e1e184068ef3149c0bd4773860e147c1e5817a8edf0a2c3b946478c8e14aa1f4c3e9100236221bec3bd060a0df469f835302f22284451848301d635623afc35506f91d5e40d87188dcf1b9c477843f060e041c07e46e78c861df2264c3550612371441086b301be1b9c26482ae83a710fc0e9429b8536240a28bc2b30a2d1cfe663832a8dcb17cc1848de50db61b6435a86fd07ca0f243724735801a004435447098222044c01580c28deb01b425041cf8be6073a376c0a701b11ba635a86e88dd71ac4374c6c107cd1b964c382b511711b0605782668c3f242c21f861e8d53030c08a468192960a34437467d92860a34434429b853625e20b0c3e702c22fc2336c2cd0555191e006801102bd191636f86f484970a3c4af42498be6286a05bc303180900c601888f080130f9c1258249001202da30fc3cb0c3e0d54494464387960d5421f861f86060ef41f2837d0d4e1aca08ac111022a022c02c428190b237543fa80e901ce0b146fb82810bbe035a0f7c5f303dd172630f88f3056a224a2d3c91509b203f22d0ce170bcd057e061815e8a830ebc250452d84ae0aa2294c7f5058a039c06b82808a2f221c15a88e68a1b23d415a889489b3223c15a88ee899f224415a88f082bf057c1558131022112c6074852a894f10f43d3425784ae096400b448b8ede0a3439f4425884a0b3c267828b0ef11096267878886ff0f0c5e8415f82220454045815e86df17d42f98a0086db17d438986bb179a0d543cb435d85660ae445542fd879e11241fb42d9876a0c8a15bc13f18250a6e145894284bb0a3c4ab423b851e257211cc2510c8908be15f814105b107de16288590bbe23b20f7c5f5140505860578141022104160bc82b917e903f62fa80fc818f09442ec86448167177449840b1858a0b82029c5cd12c5011e12e898c8087076c42c40238046170c02980b300861d9c029810506de0bf417d836d07622ffc021802306a6011c2ad852d02c2283c0f780b106ba18b4241822f0916031c2fa8bdb179907be1b683b10a5a0dbc17e83531402266c2fa82b30e261aec0f782391c510586029810506da0ec4023852d00862884021805306da0ec429686c100a60db41d8852d06de0bf4021802306a60584159878682c314b42fa8713052e1aec2a08239126d056e5da8bbf06662afa023c053020a0dbc17e82fb06da0ec45ff804300460d4c0238a0f143602c41ae848b0bea031c5e686c30e020ae414d88ae818f26b440389e8808f0414021805306de00541b681db05de0bf417d8013076201bc5ff802306a6011c42c852902b603c429585c90b6e202c06385f50c161c4c38386bb179a0584218842513e1058625380af07fa17f42c6850f1b1e28520adc36f002a076c42c82ef05f6120c1fe80af094e054615c8756820f0acc15c88a481db15643164053804611d41e8846d01be37e402185c306a604142ff855b00a61fcc47d888f1c260af415b40538b8611d42ff855b1bf2014c063c2bb05721f7a029cdf9108211d41e8846d01be170c23a85ff0ab60f441a989bf119e01140bc8053015e0ff417f837f0fd21a9c2ce86fc80a7041c3218647182217e4024c5a104c5011e28b804380460124021847b089a12e2021c0490046010c5ff805d06da0dbc03683b1001e0bf41ae80470bfa) (ReplayFast.packedGroup 6 0x208c14a886680a30f3402580df00a213244ba88ff051624fc4118865060e1de2063c0c7138622e44d5890d02f21b92063c9b31186273448d8309079205e417e4051916e26a40af8bd302861afa025c00908fe010e29582650e690106004847f018e01040a981eb03e6156425d80e709460ebc1db83b3071a0e4c00485590b2208dc23f81530976039c20385ab181201440258beb062e14d400a804301f5039e07382b683e71efc0e7c9f513b628741e481e4808301043df410382f215646a786fd05fe1b641ca40ed8ab203b4004404191aa27d44ed83c900821564285892f02f20c1c1f140ed88fe03ac1b18c0d09261254038404191aa268c15a8249001211fc50e821f0082281c0e7860b0d6a1b0c34783e7015e08bc06f846103ea05e4133892e8083002423f80eb055e073421d84950296381c08983530082335c33581f2818f1f0400480c708fe03b408143018012054c23f8bef0e1105162618179048e0512081c10307960f1c2ea81e50601040e4ec851f0a12040a180c301142d0f1e1838def02f50b2e15a878683cb0c1c28f817a82bf05e4081c2651215031e004847f01da031c0f581ef0206175450189cd02be277c4fe83c90601057e0af88c2820707bc40981030f59054603684a282071d4426189cd02be254c4ef83c903ca0544081891683cb099c2f580af0a1e0c1c1f4415f82be278c4ff83c91be221dc0ba8521070a35740f2891a83d703ac15582c70875031e004847f01da10cc1e380c7059610ec0f7899103d6277445e83c9056a07a20f5c8c3056a07ac4ef83c903d10f1e004847f0c5a0f1c3d684c3001211fc31683c7132207bc219845d056614fc38c445d932211741e489e288bb1d440e786b507ce02bc133891a8867002423f862d0866031c16589cd087700240758c0d00e20d7c2498e06886727341e3c1f1001211fc07587d10cda052c384436d88be1afc358878886030c1c28a817a84bb27544cd89bd056a184a11dc9e10c8226c211cc6fd0db2353c69f89d4845f0aac117811083a70f2c1e689c682bf14442b1815e8167120c1fc407b81d60f5c180843b0a560abc2ef85c502e10176020811680130174294807b0012094411d407b801202cc0e9807b04a21fea03dc0b300f61efa0fbc857120d074e00480b30203093c3b340bb82f20ae433f8d3e81670174294800904a211741c285e303a50176004824f0ed900263db87c1017601ec004805d03ee0d5a02ec10114a214a2004c009020202cc2948a510eba0ae414783850a26149428e805d129e27b4325887080bb0db402e87c4820302ec3b640b3820202cc0fb8239020202cc185825d0a5108e605d810101660c2c3b141d389860f1a059c009047214a40e980bb0a52040400482390ec6230c50189e302f2172c219828f0a26255c05989fe878f05e42344101878e11bc08080bb0a52168414b83cf0bbe170c35e80eb132116861e785df0b861af4075876288df0f1c29480bb087628ac3b1443b83e203ac1eb8cf108f214ac238849b0932003400a836b11d201c21e3c00904720f1c5158528878f02ec00482391235040629480bb087614a405d83c7020110ee2c3830181d60c0467841018a5202ec2c380eb08f21f5c15582af0cda16bc15b813108de040408983870bfd0f1e11c8586861703ac30f852a8603126c336423987a21f5a05dc0bb0011074e21d87a482c3263c15a88c0801314a40b087a317de074c11c83c703de110407984c30cde148c1c2891b11ca16841e585cd0e0e1c140bd86070d5e0c04185800883a72fbc29487a302c203ac3fa82af0a56187c0e983c792c60a3c49441d38fae0f1c2fd81d28cdf117444a45fb81d61fd4294850f0a3a149433785fb125a0a3c4b245fb9baa17ea337c85b051e217a0b0c52900f605840f787a317de0d7446c87288c8f0a5c48d41618a520584286c99d17de1a420b0c5290c8e110407582af039a11e42f98bef06ba1c6451e86b106a611c470383c7090e05821aec35d0a19191e4c28bef0c870a5c485461f81d6005415582c708f233c41eb849908e201c4605836a847307c411c452980f61f1a11cc859058a375411c85df0a51161e2c382971451161e3d988ea83cb1ba436d41e186121b041f5415f83c2182c3898aff0dee1b842c381df02bd07860f086f70daa1b8c6ae81e502bd0e561c68353072917e62e985a8896305e415c880d126e12be2f987568867179c5eb8d5c880f15645ef43e387ca0dfe4008d3e85fb059c6f2421d8be61c5203dc07b0f6d07c600884b0828b181c3698d5c820717e438c407b820607bc03d8bef03e205143e084c30bae1c643d887cb02f20bf20a2c92906fe246a081c103043a01ea04dc17707c501ee22481f10206204c203809b090607bc3e084c30e32051403d83cd0c3d01ee45d807b129d0516461895700f705e412387cb0b6a01ea04dc81303de0b3c07987130d76051450189f113ae2fdc244809a828b1c6426186430a7d026e38c86b10c161b242198c7117e212bc04d811b010a0512321c7a307961eac30fc77b0bf3091c2e986d68a7f278c4ab89cd048e174c4e244078892096c0f8810301d611e43eb85b50b7a0f441ee852b080e055c39a440781d60aac16385c108f217fc2af8c0b00e20d7c70384870a7e286420389d68a7f17cc12d87091b06307a224cbef0ed9))))) (q (q (q (ReplayFast.packedGroup 6 0x24018847f009a014c25f810b1a3a378202ec06b0599014e004866d056e052c6c3405182021daa026c0090062012e22687c6808f16dc60f404385da0c9a020ccdf006300c4140803100962fbc0218047008207dc05d8307022a03f2021c009008616f4073404b80620a0402380410096014402681f680a3092c492404d80a6147402685e68097011c0048031008211fc1278cff0abe07ac029879d0f5a0f2c37586bf009602bc1f386b50e1a179c28e87bc8097054c23f811101be355c6c34047801200c4020805d0b7a09142d8824f04a2011c07380510cde101c03d804b05720a3c10e893e80970f2c26185f311ca012c47f407b8ec60ae40bc828f095e24e2028c24f04a21792023c00908fe00c402e85b10bfe094412785bd02a601042af809b0bca19bc023873100a10176018804104ca0a0402185e50206011a028c3cb03ca24b2023c957051e246a021c0eb03d6074a018c0410086093c128805d00a2130c2f9804304a2093c2d88245008200c4203804700f60a5c2f984c300f61ffc18480c71116220c1e585cd0b51031e15a821d0b0d01ee03d84b1021101ee47588d711ce0f2c025c5cd1acd011e2d88407009500c6028804304a2093c0208047052e225414b807b0061011e021824f0082178402388f480a30104021824f04a21fb2021c0410a1a010c02080c701da2fbc028810706ba1e1a083c5e1197503b607680c7059603b4020804317de01445f7864681db010c02080c717de014407688a302070f2c183852302f503b602180c717de01444c884c90efa0f2c004847f0be60d7408188f4818f010c02080c7130a190c020405181da0142063c77f0e9a0ad42e28407098617cc37e86d91b0a1e3202ec05d05220a5c46f40bb9016245202ec93711dd010e020826500860104132805d0c861a4403d8297112901ee15a851d0a6d01764ce88ab0a3a0e1447a404393420a5c4964041801201042de82450b62093c128804300f6101c063815300ba039c49780bb12c20a34676887c8177054c05d830703d204060bc88d4817725541468ced10e90176004815308fe22d44ea89a7121205e426180e713960d5418280bb0fd202bc02e40e782a633d424a849311b5031e2d8840704a2093c2e4804b0456031c715810101ce2352080c8c103c226c2063c5c9018d039e0bc81e90612205a03dc041008601ea063c8fd124e224c10e891880f7093c004807b02be276c06380e7119a051450040e78012057c0638a0707960c1c0f281e902f22342063c92712561dcc48c407b84a2093c122807b13b609240e788cd13de0ae40bc83c9060e08e204dc0eb0f9211c203dc909124e24ac48888e30be6130c0b0404784a21092021c0091ad2010c004847f0c5a157c128824f04b2011c0a98ced0e12037c075809b03de050c6fd83cb090e0db2023c043001211fc316855f008e09442db85eb0a62122a023c043001211fc316855f04a2093c12c82451c26011c0a98ced0e1203ac04d81430ece0f2c261807a808f093c0218e13008e23ec487890709b21902023c0430096093c7098251048a130c02380c7079601ee47f891311ca0c242fc404b849e09642de800908fe03ac67a847109260dac00786a8808f093c4854043801235a4004825901ce010c128824f020e040403d81ef008e0f2c0254107906a241a021c00904b2010c073c15306020a8c17040438b6200242038251049e0914073804303e207cc10f81f5020d087e2db837c83e307c43ba828b0f0507d6159878683e70f2c18381e5099e03f20f8c4c30be6243448b88dd02c30f242e98c3f14b5039e2d8840704a2093c03d80e711422224145889a81f7158c27240e785361d843b785f312ee260449983cd0a3e03ea03dc009008711fc31685b70b7a03ac67a8471070e044c25a8c1e8083010402187bf008201ec021800903e605840a9847f1bf607c424b80e719fe236c2af41e182f212ba0b0c00902be0dbc0b084c911620b2c4b9416182c223044d88719095e1ac40bc81e1123107ce02080430f41057e2488cf080f70104021815f00f6276c0f8c0090616054c0f8847f1bf6121c38480df0f5e0f2c1b6415f80f6276c18585c5140e0f2c004815308fe37ec25f84870812104435e80df06d901ee03d87a102be23344cd82cb1401057e03d87a102be15642858a070b921e1a0f4c37f1b89057e03d87a102be23043b988d082bf09240af82b5140e0f2c0f4415f931e1dcc4cf410791461dcc453404b860e169c0838d4e808735a400440418082012c0f980431436281c26489c080870024020804b0086054c23f80eb02bd07ce020804b0f41074e004815308fe057e29582af022600346a382e4808709244ed804302be074c12489c109920974466415f82c208ea028c00908fe03ac39a852a8087002423f80eb0085012e004847f0c5a157c0258153102633b402880eb03de099404d81430f82132445988ff028b0ae43c34143828621ac483828d1289050e0a1886712020a344a04143879a22dc485894910da149c07dc5d30289026e07d809b10e6254414689148137026c340890c81370c1c1e483e502f61acc36c8d3f0136149c42940fb8cfa240a028c00902a611fc31682ab1b020b1c03688da80971f0402580eb001211fc316855f04ca031c02880fb099225ac28b878681f725dc480828b1282) (ReplayFast.packedGroup 6 0x2b1c13c8ad4835f140456c84f115c601cc036806b083629740478cad15ba2b2c569839b0b06081c0ef81af0446048457085b1066a2b7a20dc5010c1d0bbe0488a5d003a024c5658add00e604743238acf0c960e641cd841b15b62b640c7819305de065413583ff00663104066464b80e6024452e80931596191c567811d003a01b4513866d15b2192c0c78193032a09ac01986fb0c2208443178ad5019a09d413d83ff0e7d19b6048866b8bba2972325c01500da0c9220dca2707320e6c1ce8adb15b22b8420d82ee8c8f0474107865c8c870ec45728add09be2b8c0df82fa8c832b2c30fc51d167d184e317861304d609e40668ac68c270f545e7860f95b213c4303c33d15c5033e0678ac68bf70e7c56e45f9827e151c237c46f094517be32e8ace8bcb13d469b83248bc709ac13c8c4b158d177619c8adc8b97047c10586208b93084431245c5871e2b32285c399010a0cb419a85a915ae2b7c570866715a60f1c2d886210a1516c608c811d02362b1c56484130146035a285c399159a16c456c851d0a162b2a2d8cd3309ba13d444b450b959a0e64338850b0b5f368428b450b878e06540df850b159e2b9416b8dbb044a13742bd8c428b530cdc571832d15ae199c56983c70a3a2b2c042839b024218842d4806d18b90f1e1038209041a2b445678ae502d606fc1e345a98a3a2b2c090832d15ae0cdc571866715a600a4042839b0ce200ec0ca81bf0a162b345678ae502ca0b5c1048dad044a13742bd85768b4f01b42d0c32d18ba2b5a2c8c2d7028d161e5668cb1097b289c006801502de05b42c3816b00da023c0488ad303fa05ac56881df15be2b7456584ad002a289c1918325083613d425e8ae3035e213a2c3c40b064601b401a454d97d21f6a29fcacb0a6b147456e45218a422b9404784f1037e32da295c1c11ba514a66d98ad28a4336cc569852115b914960478cb900e22b1c09987da8a430cdc571850b1ba5147619c832d14ba198456b450b8a160bee19c8a5c8047075c01183af05f5145e1968ad68a27312c5644197832e2b320b4c083024205a2150c39b15b905a62bf84e10346058e1048c3b0c52088c0b181690d8a07745688569054a14e4150852a8a1b328456342818282047408d8ac71592372c140450b841a16040ca8087037e2b3c56684e31b4e0cb432c8ad70cea1984284c22505ae2b2a276c13b01b6104c56f833515b913a60cc8acc89cb15f456e444389da13a221dc43b15520ce45d9443b865a0ccc55e441d888610ea20ac501076a347c19282f90e3e15e2205c415081616fa20dc41b083a30ba26dc1cb03210e0e1c187a289b31d3439180b50e8d13462808a9a899f34f458b4379899e2c941bc8adc899f0dec1ba8ada89930ed411c8501002a0caa119c3ab0df508b61168233007909261248b38896b0abc09b82a887070e0c3b644b18b76151415744af86720cb455644a7846e072a24ac3c10965124e2ae8bde8917143c19e8bae81ef03dc5334487959a134456b446f894211cc23844638de21a546ce439188c636220f6c1d703da080c046805682930e440a44469895604840a3446598fe3272230c13105b60b321c0c3811af6136a22fc0eb0fe911762218760887711143cd4433987e134a215c1930385041e08387b686ff021c1bf4429825a3292212c40f17c90bee17d846506e110466878c1c88132a0c19d8b72880f003435c41d38272074a07dc51901f50fa62fe8112811311cc23f80f0804b0094044423d83f208f21f2cd6108f6111c1f1c02f07ed061610a818482ef14c42f8417582ee05d4441438f803a0e3a1e5c01101790f1e278818e872b1164078439198f200ca1c7c1ad00650df6005837c870f04f406d438584f20b721bfc20d186e07ca1bec01306290dbe08e8bfd01910db610381df18710d8e103822486bb09b4597425384e2094a185c16b031904d605181348603098407f872485fb009c06142ef875a0bd419542cb993e15da164c3ab0add0b1e2ad81fe856f0d9466842b5813e036214dc13b01b50a5e28e82939a9a16642cb8c6e852304c40acc08f02b10a3e16482dc8503028c6e1425d88ea3762129c26f16f9092e1998bb6849309bc1368b34848b183c2f3423b8aae153211cc501031d07ce1068d3480f3175c0f9405388f2014a010c079004108be23a8d228457027c708421f84321c0a10ec11f195507de1c885fd071d07d61368ddc8007196c30a80330006060a0f9c44b0bdd07c6068842b02be10a2044c08900b1006e0f3801a83df13fc2df41eb82a62e620f4c14f05c9079601780c283c3042c6f581310cd9074e09f82aa826b04d406b41cf85de005a0d3c1610ed905ee118820482c30a643a2415180d605420afc3b3064903960728111025e02b20a5c5dd021216fa0a2c445094d050e2ef885c8213094c0844115881a16fa084c255002d02ee3c580bb0f8d041e3d8810389121eaa080c45b0e2103f607e8a91037206dc0d38a8681fb122c39d40ed91ca0a4c42d40e78142044a063c7a3086a1eaa05dc2970ed902c628f8a1c808f110c3d14041887a110c3cc40318012011c0a980b100620104025c76d051e1dea018c047009600c204dcb3d14de0ce459d404b8012012c004807b88fe3052023c07b14a2011a03dc0410ed9014e0758470809b11fc2ff40478f8e0134023804d1842)) (q (ReplayFast.packedGroup 6 0x40b084250312033456c8acd039613d45e78ad1040e324a066c189020218bc212821f15aa082c11081dd0416086c08086930d1200040b08119159a072c06681df04de2b44563816b179e076c09e84dd09e214e457082c915c90626080862f000205842128087037e2b2c5718acd01a62b940c48ad102d60f5456c821f15aa33040ee81db0a8e2b6c1d085ca843f046409d8137027e2b1c04c8c9b15c104060008161084a1844338809d14ba021c0dd8acb15a62b340808bcf15a2062610381df189104062128161037e2b8c0dd8ad3010e2b2c16b808301a62b9426e81890a0213fc56c81ad0de6089c1b18ad503ba2b4409d8137027e076c6d88ac715922b8429c8adb080a04020d6c58315b9034e10686a6813b1094566801d01a5000604e8a5d04d61094566801d01a6184431782770001034e1c7803280032b5404e8161159a09fc56981bd15c6297400e826b084a0464317812d159601f41698001189a2b1c30a80d30c9e1a140a3870b053e129410f412d825e04b40d6427f813a297400e826b084a046403f80330c221a243178277019a2b5213bc13b026e06b62898ac6819b0b4410582c0813b05840c5826b084a021c0df81bb035a2b1c147808715962b4c16b8ae3023202741ff80cd0c6e1a1c14f851b0f0902760438acb15a60b5c037809d159204dc09c82dd15c21e04202832915b102760438acb05ae020c04e8c4b06de18dc2528687053e1c2c10fc5e108aa2b7a0d6c161031609ac0438acb03762b4c16b808300de289c09d838504ee09fc0698ad50f021cfc3c28ad9063e08720b0c161082a29720b0c573035a04bc565807d027a2b8409d8ad5084a0464019861518ee1a140b0830b15a217240dcc39d15b905860d6812f159604ec56a842504d60b4c14f8161053906b62128ac7035a2b9420a82ef158e109408c8a5d043e01f416a8401019a2fe430a8573006506b60dc806b001a00d45638a5d043e2b1c16a81ad15bd087e565813115aa04cc570812d15920ac40c7818d037213741358ae518960eac10c86370d221a2c362807f043d0ac65658131025a05b40b582b085ab2974212807d09922b940dc816b159a2b4400e80330c22185c31786090b162b540008de905a9162e08c8137035e026406544c994ba0b0c2b98425023201f417786530df22b2410c813715a9100652e83ff084a2b7c200840315c22b6409c813309922b245658ae500fa0bbc290c5730ca512a62948ae2884b0b2c0ca841580d600f20dbc1b715a50b2e2f28a5c8473177456c41b9831e13c4571823915b201ac32b866e836704f409f8133158e000456541ad94ba0464566801d035a06cc56a8131027604dc09f8acb158e0264570807d080200cc62080ca836705ac0b682bf03662b2c09682b0836705ac5688211057e29740d68acd003a046403e80330df2185430b864f0c1237a456981b303722b84571813d00022b1a0d9c11909520e9c56c81470a02105416782ca835b2b340d981ad05ab2b8c0dc8ad285870ea41d583a515b20a26570842515b5087e10f8ad284670654144813104662b2a144c19502322b5410c82c3010e06fc0dd8acb15c62b4c16a857f010609bc11282890ce10b0e52e8ad505862b2c2908573803a2b32290c13315c20eac10c819502321be41c7c08115b90b0e52e8ad50432046403e800115c606f45698acd05aa0e3c13782c2846704fc570857314ba14841198acc8ae70eac0df81bb15c62b4c106857f01060b5c6cd860904491486106868f0a410bbe135806b031a0c2c0c88ad1159a084c268823305de2972268c26f15a906e6037806b0b1613c4643857302e6313a000ca5d03722b54137800115ca297403e8119159a007432980331592184409c862f15c203341ff840509a22b62000ca5d0d1e06e456a826f15aa01f408c80010d163212353c57f04491a560a183228d23027408c826f0cf11a3e037806b14ba017c10c8ad51a8604ec09b813f15962b1c04c8ae1159a00740d980330c2218bc3778dc107fe2b64645834715ad15361a68adc846704c409f8acb04662b82177c189196106be0b58ad1159a0bbc28081af0a9a2b62177c16b15a22b341ff80150d022b64202840315c22b7c1db8be905de352404a4681876a0caa33fc21315ca081c56981af05dd19f609d80dc8cdf0cf452e465f812206ec32bc03515c600a424345e583622b322d3c093197111a604084688afb0ce456c452b893e0d0c56b45258afa1604290cae3037a2b4a28bc1bf02f91236333851682fb0cdc57140cf84de2b1a043c661010e121c5714087810e2b640be80cf15a9021e0478087159e06fc2f2800f0069021e047808715ca375c0fac00f006d021e5668dd3032a021c56a81f50cb219d40e08ad305a207cc56e40cf8a422b3c0678dd282fb05f42d38adc878b0d0456b42e98e420332043c08702f9033e566819503ea196c5fc826d05d201bc096812f0a4a033c56442e9811e2b742d3807082fb023c6a14087810e2b3c0df84f51a6d021e1d683b3072e023c0988caf15ca021c2958ad2810f085c566816502fa2b6c5708add033e021c2c0866115ae34f433781810cae197c32c86a10d561894174848d078919be135808f159e09c46228ac6830f049c139862518ea196400281868cdb17ec572464b806e2972323c34b14b9183e08e811f0837) (q (ReplayFast.packedGroup 6 0x2b2c5698ae302360b5c04186290c12034a011c05f15ca00440c28023032613c4571805d013b027456c402380be2b9402e8ad9030a008c27880c995c6027619b8adc8047095402f8ae500ba2b640118539030a019c009800b0022289c0c7822315a6081c1058ad115aa15142a3827b0b7e2b6c1e980ab05d62b242f186310d420c5c1ac8d3d15b9017e02e8ad90046061400885610432084c1068ad515a22b4c02f809d0202063c0dd80c8820333340c58553058a08f2064c1bd0c0e297202fc20d15a6158402e81850022017c04ec193031a04b40de822080bf008c1098ad10a920834569821915aa158402e8ad9030a017c0088a2704d6095413c827b0b7e2b1c0558ac9013a14142ee8a5d091a2b7204ec18f032a06ec5668a5d003a194a02ec023030a289c04e8adb01922b9410c805d15a9032600980111a7614042a1825501910176000809d15b60eb40388185002208345698101031a08d402e4101813a2b6c1d6802304262b442a48013144e095434a409d835a040404e8ad48203095401181850026289c10c821115ca2b4428085450193050c340409d835a09ac0c28063012e09e4563815f14ba03243188639013a0ed41d98ae515c2084c6ce8100813b0614009809d15ca1404192415f95ba06b40c2827b04aa004c0af8ae50a02330a0afc185041a057c56941ad830a00440c9818d1a7613d45728ae3041a2b4c0dd821e8047061400881ad15ca08345698023031a088e0de81bb04432b8c10fc54d14b907be5708d9d15b5008e0c281ad15ca084c568821915aa0a9456480130016095c04b800104d609e456380ad07ba008c56c8c3317fe2b8456d8d9d0c76315c62540238026002c0c281ad15ca084c568825704322b541528279015a0f6c1ee8ac7058a08345698dd504ce07bc56d837100462fb4036824315c22b740c585250c8610144f541ef8026002c0c281ad15ca084c568825704322b541528279015a0f6c1ee801107a62b1c1358ac9041a2b4c6ea81f9012e0d4c0f78ae1093a2f9c56e832d06262b5a0f7c45b080a1a5c2b389dc835b06b41da816f876e2b7456c8ae1067205ba0d9c255014609e415541ad830a004c0058a2704ae06b42bc81af89f207ba0d6c013030a025c00080a707ba02ac1ed8ac706e22b2456d857909ba140456c84630313128c57041858022000456782170412083c5728ad315a206140c481db194e15d20c4cacf041e2b4410a8ad5054a004c0058257030a085c57280110002289c2a2818915c206741ed894d084202b20cec5f907ba128a0c4cacf041e2b4410b8ae50a8e2b6c29c821515aa0a94564820915a606146a28acb15ba019c0318097002612ac22d8d9d0c7e1a8c363835b091e0bac1ff82d915b10616567821715ca0ec456d83b515b20bac1db8ae115ba083c568821515aa025c1528ac91b3a18ec56681650c0600740b7c5a914b900e60c28a2702da05bc2058adf002a0034192806d069600e452e4185802a0c9a0b9cacb023a32540648ad504d601720b0c12718ee02042e48ad10c22188410a820b159e2b4c0b08a5d030a05cc0de8187869a2b8a0c2c5010af905860dd817309e2197a0afca2706862b5c1788339069a0d2c56c8ae315be16e427a840b064d04f61a58ade82770ed409cc001195904de19a8ad8825b07040dd8506810b021c565850b15b60ebc0008119010a06ac5664085810e2b2c2d88acd078e15ec26e80871596142c56d839b010204b40428ad1026e2b942718acf037e05ca09bc5471b3d04b61d780cd800201c2042c1df044500fe04280cd15c6003c01f8ad305ea2b6c1768ad715ba0e64096833f15bd04b61e380871596020c69985b109de13d45728acf0b02188416b819f18e5033604282ed090d02161d9815f0646103c56f8085159e13d4571834915b90276000820d023102160af808715962b74066808515c613bc572821709d20272042c0cd15ba0ecc0438acb0002021404e8209023332b4569409d82be13741d9832307fe107c563811d013a2b540408c8f18aa040656880cf854a2b22066cadd010e2b2c1d98323083e2b1c08e83ff02be1374033839f15ca375c571808504e20ba204ec2730c6a0612042c19d1599000608c8001159e2b74040809d14ba021c56580cd15c204f409f8139158e2b5404c821504e619e41dc8084819b027452e8add0102033456c8001159e0464037806b073a00dc566800f00520c9456b84dd068236ec254409d95ba02040668ad900022b3c037834b06860d3456f8ad715c6127c645870f09ba13bc1ff841715c22b94563809d042e061c62a8ad5026e2b22042c2d306dd020604080850275033656e82fb15ba01ac2d0409d874e2b641d583a315ca2b6c17a8dd680030584080862f019a2b4c0de81bb15c6297400081b3013a2b5457086150c9e033c56582d308d22b72067c12f019e04b2066c0cd02d7020c03f813b9596021c52e4001820218bc0008161023204ec09b821f158e026456c823301962b940d78d3a819b033416b82d1159604c456a40cd820218bc08c80cd0cea19dc63b864f013a29740438acb028e06240b58ad88313021c565821f15aa062457084ab15b9062609e8139158e026464a416b82c206fc57181010d2600040b584dd0a0206b45728233158e04f457083ab041a15b20b5c06f0326005419240cd8436) (ReplayFast.packedGroup 6 0x34c5688ad515ca0f5415285e31591025e0438acb0956025a055c03b02f901760438acb01522b3c16b803b15c6000c000805d01aa183c13c8ad5041602b405540a980762b8c001800101522b1c19b8ad91b520d2456f40df82d6021c28440a980762b8c05480ab866e2b62054c08715960474104803b15c6160c0b5819501522b7c6488399073a0a22054c03b06922b8a04bc03f15c100ee0438acb01562b1c08e8add010200ec0ca81c1037e2b4c5678acd078e0b5c1388de70cb6196461e864f0cea037c11283bb0c5100ee04b8ae501522b646eb800f007502a62d78adc812f32f456980e115b22b740548acf032e025a070cadd073e32f456983c70102021c56580ab158e047401f8ae10956311c06f40ab81562b7206fc16b0b2102ae06580871596289c0558121023e046c5708ad51592107c2108ad90a162b6c1d7828108ce0da415183d8815702ac29440cb8006000406b40ab80ba0f1c0438acb01562b6416b80ad95960204001800101ae107c570839d0c9102ae0438acb0a162b6c001832d15ae00a40e7839b0102000451382d7066a2b7c6d080d7159a065420c840d06da05c4568405d810e2b2c00184ab095a017204bcad9010e2b2c0548acf09c62b346d386590cea025a054c5170b5d025e16b81f2810b04a4095841a80d3061c0de80391965017e699813c80bb2b7c6418ae0800f2b1c093850c8007000c56c82a1025a000c56c805d158e001c08e853e800f01745638007159e09c402e8125158d001e56e805f14ba001c56480ab00062b64009800b0022289c28b818d031e052c275817c80bf000c11c402382521972003c00315b201745638023024601a456780a915a6017c0b584dd010a2b8420283a70c561a64190800705ce30ec56b81950342368452e408580062b6415080a915a600040b5808500e20174563812301be008c04b80130016188c31c825701c602b422c80ca815301a4567805d158e048c0118001025a0214656865d14b902160548ae5000605ba02fc05d158e01a4567827100062b641508ad300be2b540b580a915ca01a4567805d158e048c06f800315b2008c04b80010c5231d461e83ff080a100c5708adf076e2fa46218d9f0aa635240ce8add012a2b442ca80851b2d017e0b5805f0006057a054c12d00ba2b1c0348acf04e2000c56c83a90151032e1ed815080d3037c0018ad900ba0044000812d00d206341358255015a0f741ed80a9072e0e9c0c440a980ba2b1c091812480d32b74001810115b1017e0018ad900ba2b1c0918097004631d42018adf080a2b84314868b0c4618e410e82c101c22b2c16780f3197d000e02e8ac70006289c0a18069159e02a45648123004604b431486c50c4618e427a8ae30a022b9428184fb09ba025c009800b002200042728257129a017c1ee80e30ad2028c29c8bff094607ba054c0a90156017a053c2d706fd01a602e8ac704e2029a001c00314ba00fc030cadd073a2b82001c0030286029c1358011032a063456781a915c613bc336400380c201941cb814309ba01745638023012e004c19183ff01962fe40018acf0a0213d45728ae3058601a20a1c0a704d601745638011032609c456740a7814e0ecc570805d158e0e5c0948add0102049604b80230cf1029e56e80130646029c570840f15be00fc32340c995c2103c09e40a78102004c19183ff00ba2b1c011809702520e7463a40a387660eb4570845b15b501a61a78ade80bb028c5648013035a061456c805d024a1c5c570405d800206b4038806915962cfc0648ae50b4e2b4c2c0839f035e01cc0a18ad500ba2b3c053816280d3032457285fb00d1029e0c28ad9035a004c654406981462b2408d81ad030a2b640098ca900ba2b3c0518ac9004600040d6807100e618a436280690c7a061456c81b315b6032457281af014e029404b8013144e323c56880e308b20dc429c85490ad216fc272842315c613cc195418583662b6c0648ae5035e00040d6807100e6050c56a805d159e028c56480a70046004c27183a90c3e2b2c08d862904221b140c285390add06ce0648ae5074a00040d6807100e6028c56480a50046025c1098ad9044230040d98ae08443032457283a506a600040d6807100e6028c56480a70046025c0d9846f15c1084e0648ae500ba2b3c27182128193028c05380a5144e032411084b10b7d08860d682230aee15ec00080a3014a050c56a80c904422b6c0d7807100e62b24011809704fa0abc16682cf181e2b4c11286730c72367457084210339088e51380a3014a029c064822115b6137427b821315b108862a382ae819306b405380a5144e15e427b844301922b62109c1af000206b4038807302862b5402e8acf01462b240118097074206cc570821102361902108cc5304d613b20d9c12500d218f46ce41af800206b402e8acf032e2b4c65681a514b906b609680a3159206b4092811b15c22b2c1d9853515b106b600581af075a2b6456e806d035906be0518ac900460e5c034863d00da025c0058adb1b3a2b841d98ad915ba06b619c864a830b0dc41b5847708d9057e1508ad88287028c15f80a5055501760d9805c825b020456e41018a2e0bea02ec0a7014a0044513819300ba2b6402fc4fb0a0616fa02eca27014e02940088193035e06340518ac9004619ac57283a906360654043812d037e)))) (q (q (ReplayFast.packedGroup 6 0xc341878315056e03bc0014095812a297a0b8c333170503ee26280fa8287050c1ae8b3082df165c2cf824482d7348400440d3860e1304069416988ea34320b2c6b30a2213046aa4163833e29f20b0c253166e09b4599415f8ac616120aec4c10a22134a0a8c305070104ae0958ac104962f02095cddf02562ada0a5c3891945051e00283b10475050e1388b66827b1ccc05a876882770e4c64c838c827314542608dec826f10e41e6848903c504d61e085888043008430d8c66822b148c08a4133868a0cbc535407580ea317a096c3cf1a4d038e35b8262815302a4071412b866e12ba06ac47b01a9046e2d6811a80c711f4031412984620b1a093c3cf07c9049617682f707f90486657854a823f022c651411d817a0304017822e806b00d421d833b066a0cbc5534035806a04741a2833f156104765d4834b154500d601a8baa823716cc2dd806682330c242208410822b1c6461486d10b323612080c6d51b0a167430540f5886e2f2a071c4930011038629385d3063a13040bf84e681bf08d40f440d78ab605ea01cc1330071035622683f881a7033471640cf80a60c52066c80109a5032e2ea8c1e806b00d45de40c98aee152a056c48107ed024e1fa80928067094416280330fe902ae22685f0815315545ef40a782f21b5433d85a509a9028e07584a2813b047407a409988260e1a04bc5f3145d025655383771549024e0178a13062d021e0068011017d02162978cf281031c642ce84d280e7155c31640698ab60572033ccc7064d01962a985570481018e2d58be280c3155c0eb820280bf15645ea405d861e3722029c013001e02f201fc3af16f500ee24489f280732fec250403588760d0c55940338b8217646798c210f9e0a1416f85b9022a04d2011c22905c9005e67a805303a61502003c13f094100162ab81d70a9d000e00b84cd03b20d94644400180062b1c01f84d1007e09ac01d8acf0072000c563803514ba008c002800100e6001c566801d0cfe00cc5688611061618bc1528235013205ca003c0350046001a01fc03b159e00140018ac7000200fc568867f159900fe01f8ad50072000c563803514ba000403982a50a422b2201fc00115ba00e40018ac7006a2974002806700e608642b98ae502c200ca01dc005042a083c56a8ad1019e000c5638271000200e401a8a5d00e6148201cc0350595008e0008b3f006a29740498ad30afa00141058ad5040e2b441068ae504122b3c031800100e601b401a8a5d144e14041ea827504f61cfc1ff85c50c261842003c09500010016002806500062b1c0008073006a297456e85ef05422b6401a8a5d073a0e7c5708ae50a02017a002c03514ba1794002800100e600d452e85730df100160008003158e04745658b3f02522b8401a8a5d06862b5c28e834b15b21c3c56f4003800e032a000c0030002017456c8005019a0ecc5708129158e035c0028add00ba2b6401a8a5d000e2b1c09480c8800f2b7402e8ad9006a297420b813c800b001c0118039159e08240b58625000201c432c803514ba008c0b5800700722b3c104805d15b20eb456d86230c7206841d98ae116be19c456e83b515ca160411282cf00762b44000803f15aa0b3413582a503022b2400280a301c500fe0118039159e08240b5805d15b20eb456d83b315c22d7c3388add076a2b942c08dae80772b74003805d15b2008c01c8acf041200d452e81a102d6323c6a584dd0d8a0d0c56b82ed1a3e330c56d8ae50a7616042b5400795ba06e4570802300722b3c104816b006a29740d0803b000e2b541cf8be915c900ee02e8ad90006000406b841f00c100e656e803514ba061c0438023006a2974001800109ea017c570839d00762b9401c820d03260d2c135808515be180404b403b800232ba011c03514ba2b4c01d8ae3007e2b740118acf09ea01a2011c03514ba06945668add15a600fc01180010102184432a8da7195e2b92040c03514ba02040cd403f80ba2b62011c03514ba08e456e803514ba00fc56784dd010202741d983b515c22b9410b834315ae0bb4193834b15be105c0118ac6813b00d452e84dd0a55025e6d48ac680bb017456e403f95ba137401f808795b2017601a82fa807f00d452e806915b900ee10f803595ba02ac01f803b15c600d45728add076a0174192403f80762b8c01a8ae502762b4c26e8501159e08240d1803f0cea19640c181651599017617683c4807f00d4572813b15a600ec5718501159e068c1048add0b06037a01acacd00762b8c01f84df15b2138456784dd00ba00d425e818e806b00ec571805d007e137426f8ad909c22b3c01a8d37196900fe56e80ab00ba00ec571803f00da2b7461a83c4807f00ec571803f027206da01fc0010232017401f8acf0b0e01740438acb031a2b74307839f014d00fe01d8ae3010e2b2c01f8ae1013a2b5409c8ad30afe025c379409d875600ec5718087159600040b48118812f19d432c8da715990176096805d15a606ec567803b15c6025c10b809c812f00ec571805d15a6025c04ecae50276027204bc03b15c6000402e8ad3195a0e5c0dd8acf159a06540438acb09c2369c32c862502422b842d883b315ba04dc56f405d95ba06540438acb01522b3c16b805d158e047404b80ab81562b6204bc03b15c6160c0b580871596025c0a3864d0ca2315c30483630de6) (ReplayFast.packedGroup 6 0x307c042844d01a31eac3e280cd8f46002c3dd4097808e03b40238823012e03343d14097808e208c00187c50f16147c04287bb01a2057417f822f08621edc3e085f3012e0b5c15340d18da61b7c3e080fb0f55000e0238823000635a45f780850bda1eec3d180d10a2203263b680c90f6d03463d187b50a2a07cc0684003808e208c00180850f761f1400587aa819b1edc06687c48007011c2ec8003183e11343d14003808e1e8c00180ed820e1edc41187b10f561f142fa84391849000e023808500061eec28a879702720c1436d869f0f6e2f2c3d540e3860a03d409c40cd860e033206cc4c10865032618380c8817702ec06c40cd819a1c0438c86b50da203142d1851f09a50346064892c819b16742cf80c50a3e0332064c43f019236dc2cf80ed0db503263f28261042102ee32280fa80972dac5b68339036501062aa8cf706ca0322002cbef01e2001422e8101009603c4218807b000a010405d821f0a461d741c187b102f217d40714041800a03c40808431008211cc24884b8800b012c08080bb0a4603c4068843100f6001408a847b0b86087c0848aff198a089a068c04b020203c4218807b01a2067a084c1790f4d04065f78101083a03c2080c0f1044203c408081090176087c10e852302f210c40a287b10bea04140c180e2820303c408080bb0439040607881090442120c29182b902f210c40a287b11a0217d408041098212069a08ac74705321ce2084c3d108ea03c4218812d1a220454029811d0212027c0a281850316163a08ac45f009503c605d85230eba03c43b64101815e038a068c5df024e358405e825501a20a1c0c58222814f1b5405382831b7103c615c816e81772fbc05d80f10f9a02ea078c229034d03b635a80c48177178405d40e981d20aba064c0c90a95038e38c862718dd022e242838b0a79000e1e88003180d01a600980f0800b0014025c5e1008f2fbc05d4005800a011c12681a6808f03b4002c047033a148c025800505761cda002c00500962fbc023892d124223fc3fc82bd112a08a416f82e5058a050470b86cb0929001602580e301160aec15c881f0fc60014418812900d2210440281cd1066130c2e6835519b9022e02580e317de23fc3fc82bd112a001441887671c2e068a025c5230f2e0404114804701162fbc3db804b0f8a04640a082c505b9040608a8101116605be0bc82928117035c023808a822b2fbc47f8101822a165c2f381010e0d04662e884950b2e1b2a071c5230232011e09b824d034e04dc0a381ad026e093402380e3043e1f143ae8179033e0a5a071c137049a1db2023c137049a087c09b824d01c6148c0d08383008e1e8c0b787e4835b04dc12681a7106204da071c44701c5051e1628cda81db2fbc0764049884e01245fa40ed96ba03b209bcbef0095033e1fc812d019e0fda016c5f5026d002e28f80d2800b075c0d6802d0432002c0078169000a16ec5818cfc800b00140a383688117338c5168bfb0116350a113c7410ecd08960a9847f1afd06161e78d01025a0612111cd61024e0f3c223818580a6061405e411f823e0b92110c4450ec9087e10f82bb05721c8a10fc747057a1c9203ac3b7097101862328074805b06b40168060843b11143a94219835a00ac03040c9876e032208cc7970f4604643db4215855212d416641a9823606a2109ca9b0b19081610a8213040908565cf8a9d06762e82109c345065e2a7a108c6fd0fca353c36c83e082e305c419a834b157105c6561833b1785026e04d8170841f2e9c19c8ba4841b064c0e3420b88a2115c2eb8860840f147c28a87b8840b2a841998ba284070c1418388ac839f0ccc5b941b5839e06d20ecc1d915d907ce183879e83e336d458b8333163d07be5348a6c83db0de42678b1483d3154c2ca41e396921a3453a415782ae0c42058c5230161074e0f187b5077e1e420d4cbe503a5026e138809b035229cc53841e3877a0f0c3ca41df95160cbc54441d984e2063a0e9ca9b0aa1073e0e78a8d068a2e0a0e7c34b067e2a220e4cb89170a0cb45c541bb9556371c55a41b9950a2ddc19c8b74836f00bc18b41b5951e2e141a18b8a835f06d4547417182e206ba05fc013001e02fa0dacb8506662e220d2c1b5036206945b241b395022a0c1968a7e835f2a34544832d151505c60b8834306722e020b8c171170d062654981e714fd04ae0c4812a83530d0c1998b42807700ec508415f8dbe1ab201dc03b140904f6417815c81031b5404040e583be06a206dc13d0f3d03661e1815e814b036406d80a501c904662208118814f0ae4053414980fa05220d6c55703d906a603f8c8c81f7173c07d41a3860a0e420d0c307060a1e320cfc43d0f55067622287b681cf054c23f80e703d504be06d829b025e0b820cdc9f3079a28120cbc4db0391063e6c8877081c7358402980e2831b1574665418989160cc45518341156102d615d80b4830f08a463641858bbe07c2035c06b0de9009e01383fc81c7049c071412d87c60fe2071c315025902d61e480b501c60f9a0aac155046a0b920b5c6630b86120c0b5418385fe02bc6834181846a01c20bfc5fd040905f609780da82f700b46964095812a2aec1ba837b14c1016e046805a806311fc6de8d21006105ce265823a82cf15743164119861204642cc859b02ce134a02fc5c100bd03be30282e48007)) (q (ReplayFast.packedGroup 6 0xbfc005802d0be2143c60f85c70b6e16d4689801109ae1b743418263057600342fb401180160a343a1817911a600440b3855d0712294a008c2290046307c2da80cb18420c44203842b0c0a023c05983f9029605fa006c845033601ec00b400b801a1edc68980cb0016010c04983c30f560c7421c8bbc801b003403d8d130196002c021808d04b600b46108083005e0ad405e801101f62d1413881931711003660f85b50be215ec2e0825b001610b403d8d130196010c61080c708f6035409680cf00c612fc03d825b017a0044063847b0c0a064c0a6807b0386060403a808500fa05c2005c093183e16d46898c21001a253c03f895d1a4e002c4a4407f811624fc00580ad1291003600680930196344c61087ab078610e418e8bbd064e0ca4051801300de2e2c06e82711691003612d828d001901966d98096801b0034049802d183e16d406585f11a26019403f807b01820404063808381f62c8203fc08313cd01966938097038221ea006c57b012600b460f85b5019617c46898c21015602942b28563001a0c9c19480a30026003c03781b501ba09c40f18da507f6031a006c0a5001a0194058826d09c6081433e809f162604cc5904065859e2f3c29981bd00fe03ec5408a99152a29ac179822b00c901fe0de80b5172e0cec199807f17220bcc5b740b5837a2e5c03f80b5068a2e3c1798b6a816b2e4c1798b74801b0b3c05a80b1179e03ec00680bb172606440de80b716e900365358193001a00446d240bb979e0d1419d8b8f032206f45b580b781ca2e5a05ac27109c62d145388345167502c60d781df068a0cec5c040ab8be2344c08a8034814b02940558bc517760ccc56240ab81562ec419d8aae81570cbc1a28ab8814b0c9c19480a3002601bc0da80dd04e22d045a8833f169d028e19380150325025e07783fa805b00b4049c0cb0f7500b6689802d0146307c2db80af04ce17c428785b5139234441fd809705fe244c12f826117e90106333812505c900b6057802d183e16dc049402d814a05dc051808d015e307c2d985b50196091c05580b10e361e6c4ec80bb0982275c0168041139902c605580a502ee028c60f80af0b6a032c68980b11a220fec24e8043063a074c0838bbe81631e6c04589a8815702bc60f85b51bc201ec2db8267070502963a280af183e02342db8267051a1db2051c0a3011a17c40528531051a1d12052c3df0196344c06840a3811a307c2db80af04ce344c48980a50eca028c42d83c901c2057c06240a39a26028c48940a5983e16dc057826707be01ec1c140a382ee002c496409384ce1db2046cc210ef500861bd8020810b11f4042408b8a2a038a041c00b0f3501f63e085630f7501e618581fe80cb019453c80831531019603f807d16b1017e0ba885102f2212a02dc2b50dda0292028c0290f6d011e0988159032d00c6001877a8053000c3bd80310e6e00a40228079015617ac2ea80470f261e3c3c6851501a5011e022847d02ce01142f88431015601e45f7876d048e011c02f87590f3e1ea40bc80b4808f011405585eb0baa01e406687aa805300a4022c00317de0d5a014c02906e602ac18880450ab601e42f585d504261654116812a808b17ac2ea80ab00f20342014c11900521d6c03c80ab0bd617543a7874d0eaa02dc35986d9027100a61b981190062019402d808b008e02343e18051046e011418281cb02aa00dc0148ae880a32fbc08c8050811b2fbc08c808b00a215ec02283bf01620542045c03106e6019402d8bef008a02ac0608383000101963a2828d089100c6018803d80061e2c3bd828b089100c6018847f19f231b403d81531bf604fc0388cad011a045c08980e7007a2fbc2078145025500f609f80a2806301b423f80030062024c2f58cf90b6e175410a862d179e022c01b803d001a07140fc806503b5022e00180310bd617540498cf90b6e08545e7847f0c5a01b404581c71ba1022e0458003006217ac2ea809319f216dc03c80fd04d204ac0f08d311b0d022e01885eb0baa024c67c85b708fe18b4055808b04ca03f600184db032e03f2045c06d02ae0c641204031808e01b403d8dfb08620ecc24b84530b861864018811d030e022c0958c690dfe07aa045c15308fe0fd41f681eb0222022c635411d82a631b403d8d6b007a07ec09583f503d5024e23f80030b8201e42f880ab102217ac0a385ff1bf6054c5f78d3101260436634811c81272fbc049812a805700ac050810d0179013e0278200828f17542ed84528127024c188838b03d505161fa81e4827705b410a4137801a0f2a094c4590939049e0dc840906960cd45404125811e30d208ec1170226028417e4119800604da08ac4ef153504263cf84350f510406194832700da07d2002c005064d03ee3dd831d0f55009e01b8c5d004d03d60ad81bb06720d0c5d6405b98ca016c0e540bb8a3202ea04bc5f513c5000e001809680671bdc6fa84b28007093401980030f160a543b6400380061d12078c0f1034a058c53d40f1835606640d88a86800b014c0924003800a112400182b30f1503b601184b700e500160a3800300662fbc002892f000a19a2064c1f103dd000e04b80330005025e00287c6810b155403683610275000e02380971ad2208c001808517de17b43dd80ed0a2203243d140ed8f3e1ef41038536812f011c2ec8823012e) (q (ReplayFast.packedGroup 6 0x17ac2da8df1000e2fbc0178021046a08dc0138c6918b2040437f805d009604a40e9806100362d8c577830116f1009e022803b046e17ac2da802f004200b40258dc9004d00b6022803b19e637c40038bef026e083200fc0450076004c6f88cf3000e00bc0108bfb02fa00e4194801f05b610a411b80150012008401c8429002a34bc018802980c2092200fc045000e00bc01d8df119e600340cb4013808a37c46798007005e08a4011804719b5001e022802f00f6001a004c06101e9001e022802f000e008400f802d090617ac67480130b6a0ff405c82e51a5a044c03f812905c20a9462c8b7f00760184011802903520022016c0450906004c00385eb0b6a0ff401780210c0a00fc013c12900c2074c5da8bc7068e2afa00fc045005e05aa003c03b008a002c30c85e9090603cc0178021059e065443080df000e31a40138db3006e014416f8c6300f60a9409481fd0abe14e403081d3172a2bbc0e88b9c800f01140098483005e008400f8051009600fc1708057000e0ebc03f808a803f011400585e900fa004c01780210252018400f85bd00c603d2014c1d302b5007e022802f0016008403081290906000c02d85e910c2065403e801301e60b3c1fe807b03a62afc5a58bb50666007c5df809d022a028c1948b6317922e341cb810b021e085c5a98aef024600d2009c045090618b402284830042002c0098cf300b60fd45f78b7f008600ec06f8c5d005200b45f780310eda019402f833d069a2c7c1308b7280bf017c137820e805b136c230802c80cb00c401080fb14e209bc54f4029808a002c01d801319e62dfc01080430906016c1fa8bef038a00b4230803101f60582009c045001617a4032804500fa008400585e909060fd41f68bef0a66037c0018c5d025e1db40148229037a00b416d801300d101b60bc874880d3050c3bd402d822e00b40bd4029805210aa030c1030f6d017e5a383391699016634d869d010100fe028806f0216053c00a803f0115013e11481d50cc9005e0288016809b0f0c18e851906a10126181843f1b8900ae2ac8c30805301e40e1400f80da003c046401183ae017c2ab8585026a158410d804f02e5003e041808500e100060228bef009a00bc014850f0eda00440008229043e004c007400180222fbc3b6802f0052143c026802b0002087c007c7a3060e0122000c001005e01646f8804d001d00ae0008bef0eda00bc02c8df1009a004c007c069001e15c418881a1163a2c5c62d8b0e80372c8c58d832d1651004e0bc875c802300040088dfa800300a45f78059005e065416784a50182284c0db80f308fe054c009810d18da33e406f806b037a0004030855f054a02840158539018600640d0801b14be2a4c53b8a89031201dc27e401b82922d5c5aa801b15cd01662988028809b01340498bef0705013623f8153097602bc01d8011809a01145f7801303d6002c22580df000231a402c8c6b0021024e0178044811f147c3ac401780de005a046c46d0f61022e23887b081130d7c3d8408786ce1ec2042c4990f61020e24d87b080ff03ac3d8407588f21ec2037c4750f6101b61eb87b080d303b40054035806a18ca030c0130449017e12c80e880af37e43d8405187a21ec2025c1690f61005e23587b0802b09743d84001801617f4017815300d204340004013830e00ea007c55d08fa01aa000c44d0106361c0008bef01820232000c4a5000217a402840018896000402083268003112c04184bb08e611f46c3844d094a0bdc17c807505c6093c0008051086201f428780bf0652204401a87450a62008c03f804a8003004c12780831b0e113405f800f002a112c5f284bb08e611f42fe808500da01bc02b805f0112005c0ed81dd070600040f6803500c203dc395408588961294194807d00a1020e252808501060142042c0030131020e225844d01060214045871c810b02140438bef011b0e0c064408b802a021600180350e8a14bc699877b0326026a041c08300fa34ca041c003006a1d14297877b013606f45e78c6d0276064a03fc76d00fe06840bc8b0880ff068403f404b8e9a1d3c3ac87550406012a03fc76d0f6217d408284d880fb14bc01d4011801e1c740088c510191019e2fa872d079a1c9c396872f048e174c06c406380c6019a03dc06301510136031804c80f3018c617407580c6331a035c0630bfd01a6031804d02a600b2032c8610075018e2e0804480bf2f9409084c70235012e0b28c02808337c401dc745006b2fbc3b6828d006100be226800a805b0e2c1f4811701420512010c5ed0089005e29680690559004602581b30686073a006c2df05220b92005cbef0eda0044006800b04b6307c2da80cb0be2344c00b8d2707f608bc6d1806500761274029832701e9005e00580111a2604240058011001a096c016801700f6030401a4017801600442f88017001a096c0168c1f0b6a032c689802f0042010401ac1f3163100860ca806b1a6200d40e081bf18d21bfc58881c900022c645938b0d04120082020ccf5018100be01d849d03e62ee200bcc210022002c3a1828d0eed00460088c21051a1dea008c0110be10036005800d18421ddc00685f1184214c402080170462156c03c80f10a62217a00bcc211a2617c400685310082032c021825b00be049a006c5f1051a0034008c5310e89003612380930982) (ReplayFast.packedGroup 5 0x3d008a001401d800b0002082c003879f008a2fbc00280090076002c000820b000e036c227850f000600342248431060e0fac35986d91b1236e43ac87bd004608a466d804f052210aa003c04500220014005800908622fbc1c1800f000d004600287a2800f00ec000800d1416147c003400f860e04f2004c00902a61edc022800902a600140058451001e17d4227850f002601ec0a0844908620f0c25986c90d9a1b3c35286af0c1a10bc00a89a9116e00444eb83050ebd00560248796801f053c007401380261f12007c07500fe003a004c2e5001208a401d4009808a00241728013000a005401280910dfe08fc5cc81c1089d005601d80190026002400080f317de001418880150186027c0e981a1002e2a9c00e8b6c8033004c004800105c203cc002801906220054001861d002f00141888001032a0b3c0e981a1154e2d6c04e8b3c802b112400281d303422c5c1308b6c8013002403d401380760114002800b0002082a004c0010075001e02283c3001610c41838d0f0d9200ca002c0450012001c002801300160fc46b9838b0c59004e0228009001600141f880070c5a06340fd811e80130114010800b000a00341f883f505fe001c5f7802f001201cc06b818d06fa00ec00980030046336c2878bfb007204c47068017072a1db40e9806100ce2ca457780f916a500360208044801300ec0048015008a37c400287590a6208dc2c981e9001a367c62e4015808a00246f880450af6001417f800700162fbc017802108621d543a78753043e023c18e83c300b20d42004c003008a002400a8531005500560228df10f8a0114005802f000a0bfc5f7876d07e20fb421882070042029c34d87ab0f7601343db4009808a002c5f7876d000e37c4002802f004200245fd86611a9205f4203819303860b6c2148069002a00a4036400d808a14c42534009808a002c0038021000a37c402183f5005e33b40e9873701f62c7c57680ff16c10016022801b000a36cc003802f00190016022801b007614c4013804b00fa002c0038bef005e00842188009000a0ca42408bfb0046074c00f4027808a008400d807d17de001c0298327026e00bc0138039007600240018015032610a40e140278076000c17080450016006c011800700fa2fbc09b842b00aa08d40de8021056a14c4029832707e60fbc017806b18c2009c016808b054a07dc0e98031006e0ccc01a8b42806f35b40c78aea806b07645c3403183ee298c04a8a971506079c3a5402d810e02242af4027808a006c03e800717de014c0108327005e002200fc21f00c21edc2fa8c22801304a4004401b803e0b94022801f0076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21841 : (runProg 6 (evenMask 217) (s21841,get4 s21841 0) p21841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h82 h87 h93 h94 h100 h104 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u50 := (R (R (R (R (R Z4893 u12 12) u63 63) u76 76) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s21841 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4962,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1126 u94 94),Z5833,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2196,Z3318⟩,⟨⟨(R u7 Z341 7),(R (R Z5192 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1388 u92 92),(R Z6799 u82 82),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 Z2391 126),Z3569⟩,⟨⟨Z669,Z5373,Z669,Z669⟩,⟨(R u50 Z1720 50),Z7078,(R u50 Z1720 50),(R u50 Z1720 50)⟩,Z2658,Z3840⟩,⟨⟨(R Z938 u3 3),Z5614,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7605,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2888,(R (R Z4829 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5014,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,Z5958,Z1203,Z1203⟩,Z2234,Z3382⟩,⟨⟨(R u65 Z418 65),Z5237,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1484 93),Z6852,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2452 u127 127),Z3663⟩,⟨⟨(R u7 Z714 7),(R (R Z5402 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1791 u3 3),Z7154,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u50 Z2679 50),Z3881⟩,⟨⟨Z976,(R (R Z5651 u63 63) u127 127),Z976,Z976⟩,⟨(R u7 Z1990 7),Z7772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2944 57),(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5053 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1232 u87 87),Z6158,(R Z1232 u87 87),(R Z1232 u87 87)⟩,Z2254,Z3452⟩,⟨⟨(R Z489 u76 76),Z5290,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1574 u29 29),(R Z6876 u104 104),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u57 (R u50 Z2509 50) 57),Z3738⟩,⟨⟨Z758,Z5464,Z758,Z758⟩,⟨(R u36 Z1830 36),Z7271,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R Z2744 u54 54),(R (R Z4764 u12 12) u76 76)⟩,⟨⟨Z1015,(R (R Z5752 u63 63) u127 127),Z1015,Z1015⟩,⟨Z2044,(R Z7825 u104 104),Z2044,Z2044⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5123,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1302 28),Z6725,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2320 u46 46),Z3517⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z5324,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6898,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2620,Z3801⟩,⟨⟨(R Z810 u76 76),Z5504,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1900,(R Z7469 u104 104),Z1900,Z1900⟩,Z2825,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨Z1078,Z5794,Z1078,Z1078⟩,Z2145,Z3071,Z4935⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4981,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1135 7),Z5845,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2216,Z3326⟩,⟨⟨(R u71 Z361 71),Z5198,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1392 u92 92),Z6810,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2402,Z3606⟩,⟨⟨(R Z678 u46 46),Z5380,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u50 Z1729 50),(R Z7087 u82 82),(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z2663,Z3860⟩,⟨⟨Z947,Z5621,Z947,Z947⟩,⟨Z1968,Z7614,Z1968,Z1968⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5019,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1219,Z6042,Z1219,Z1219⟩,Z2238,Z3388⟩,⟨⟨(R u65 Z430 65),Z5245,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6859,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2461,Z3677⟩,⟨⟨(R u7 Z723 7),(R (R Z5414 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z7164 u104 104),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2684,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z980,(R (R Z5716 u63 63) u127 127),Z980,Z980⟩,⟨(R u7 Z1996 7),(R Z7798 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4873 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5057,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u57 Z1250 57),(R Z6330 u104 104),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2271,Z3469⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5303,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1585,Z6885,Z1585,Z1585⟩,(R u121 Z2547 121),Z3759⟩,⟨⟨(R Z784 u12 12),(R (R Z5472 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1835 36),(R Z7283 u104 104),(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2764,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R Z1021 u92 92),(R (R Z5760 u63 63) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2086 57),(R Z7847 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3020 57),Z4904⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5149,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z6740,(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,Z2339,Z3525⟩,⟨⟨(R u93 Z631 93),Z5342,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1666 1),(R Z6951 u82 82),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2640,Z3808⟩,⟨⟨(R u1 Z823 1),Z5598,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u69 69),(R Z7493 u82 82),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2848,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z1084,Z5807,Z1084,Z1084⟩,(R (R Z2161 u46 46) u58 58),Z3105,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4987,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2221,Z3351⟩,⟨⟨(R u71 Z366 71),Z5205,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1401 28),Z6816,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2428,Z3619⟩,⟨⟨(R Z701 u94 94),Z5388,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7124,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u50 Z2667 50),Z3868⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R (R Z5631 u63 63) u127 127),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R Z1973 u104 104),Z7663,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5034,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1223,Z6111,Z1223,Z1223⟩,Z2242,Z3424⟩,⟨⟨Z450,Z5266,Z450,Z450⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6864 u104 104),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R Z2477 u46 46) u64 64),Z3710⟩,⟨⟨(R u71 Z739 71),Z5432,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1821 36),(R Z7206 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2710,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),Z5730,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2019 71),Z7802,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2953 121),(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z291,Z5073,Z291,Z291⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6430 u104 104),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R Z2290 u76 76) u100 100),Z3473⟩,⟨⟨Z535,Z5310,Z535,Z535⟩,⟨(R u28 Z1611 28),Z6889,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u50 Z2576 50),Z3763⟩,⟨⟨Z799,Z5484,Z799,Z799⟩,⟨(R u36 Z1839 36),Z7289,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R Z2771 u125 125),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R Z1046 u5 5),Z5779,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u121 Z2115 121),(R u57 Z3033 57),Z4919⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z5164 u63 63) u127 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u28 Z1349 28),Z6757,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2346 u125 125),Z3545⟩,⟨⟨(R Z647 u69 69),Z5349,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1694 65),(R Z7030 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2646,Z3824⟩,⟨⟨(R u65 Z854 65),Z5604,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1923 u69 69),(R Z7543 u82 82),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R Z2873 u87 87) u127 127),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R Z1098 u54 54),(R (R Z5813 u63 63) u127 127),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2173,(R (R Z3123 u92 92) u128 128),Z4945⟩⟩⟩,⟨⟨⟨⟨Z35,Z5004,Z35,Z35⟩,⟨(R u7 Z1149 7),(R (R Z5870 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2225,Z3372⟩,⟨⟨(R u1 Z389 1),Z5211,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1409 28),Z6832,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2438,Z3651⟩,⟨⟨Z705,Z5395,Z705,Z705⟩,⟨(R (R Z1764 u100 100) u114 114),Z7148,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u36 Z2672 36),Z3876⟩,⟨⟨(R u28 Z972 28),(R (R Z5646 u63 63) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1981 7),Z7708,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2939 57),(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z5041 u63 63) u127 127),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1228,Z6142,Z1228,Z1228⟩,(R u36 Z2247 36),Z3443⟩,⟨⟨Z484,Z5277,Z484,Z484⟩,⟨(R u62 Z1518 62),Z6868,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2501 u104 104) u128 128),Z3722⟩,⟨⟨(R u71 Z746 71),Z5456,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1825 36),Z7262,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2719,(R (R Z4751 u12 12) u76 76)⟩,⟨⟨(R u28 Z990 28),(R (R Z5737 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z2035 36),Z7812,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z2961 121),(R (R Z4895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5086,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6690,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2295,Z3501⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5316,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1630 u64 64),Z6894,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R (R u50 Z2585 50) u54 54) u58 58),Z3780⟩,⟨⟨(R Z806 u76 76),Z5490,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1894 u5 5),Z7437,(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u126 Z2812 126),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R u93 Z1067 93),(R (R Z5787 u63 63) u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u121 Z2123 121),(R u121 Z3048 121),Z4926⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5176,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,Z6786,Z1384,Z1384⟩,(R u126 Z2384 126),Z3550⟩,⟨⟨Z657,Z5366,Z657,Z657⟩,⟨(R u65 Z1701 65),Z7073,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2652,Z3829⟩,⟨⟨(R u50 Z882 50),Z5609,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1931,(R (R Z7558 u82 82) u104 104),Z1931,Z1931⟩,(R (R Z2877 u87 87) u127 127),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨Z1106,(R (R Z5822 u63 63) u127 127),Z1106,Z1106⟩,Z2185,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R (R Z4951 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4964,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5834 u63 63) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2198,Z3321⟩,⟨⟨(R u7 Z342 7),Z5193,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1389 u92 92),(R (R Z6801 u82 82) u104 104),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2393 126),Z3570⟩,⟨⟨(R Z675 u46 46),Z5374,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u36 Z1723 36),Z7079,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2659,Z3854⟩,⟨⟨(R Z940 u3 3),Z5615,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1955,(R Z7607 u104 104),Z1955,Z1955⟩,Z2897,(R (R Z4830 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1205,Z5970,Z1205,Z1205⟩,Z2235,Z3384⟩,⟨⟨(R u65 Z424 65),Z5239,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1485 93),Z6856,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2453 u127 127),Z3670⟩,⟨⟨(R u7 Z716 7),(R (R Z5411 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1813 u67 67) u100 100),Z7155,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u50 (R u36 Z2680 36) 50),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z977,(R (R Z5652 u63 63) u127 127),Z977,Z977⟩,⟨(R u7 Z1992 7),Z7778,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z265,Z5054,Z265,Z265⟩,⟨(R Z1233 u87 87),Z6159,(R Z1233 u87 87),(R Z1233 u87 87)⟩,(R u36 Z2256 36),Z3454⟩,⟨⟨(R Z490 u76 76),(R (R Z5291 u63 63) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1578 u63 63),(R Z6877 u104 104),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u57 (R u50 Z2512 50) 57),Z3739⟩,⟨⟨Z774,Z5465,Z774,Z774⟩,⟨(R u36 Z1831 36),(R Z7273 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2757,(R (R Z4765 u12 12) u76 76)⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z5753,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u36 Z2047 36),(R Z7826 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4901 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5144,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1313 u58 58),(R Z6726 u104 104),(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2330,Z3519⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z5325,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6899,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2632,Z3803⟩,⟨⟨Z811,(R (R Z5505 u63 63) u127 127),Z811,Z811⟩,⟨Z1902,(R Z7480 u104 104),Z1902,Z1902⟩,Z2826,(R (R Z4791 u12 12) u76 76)⟩,⟨⟨Z1079,(R (R Z5795 u63 63) u127 127),Z1079,Z1079⟩,Z2151,(R u28 Z3080 28),(R (R Z4936 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2217,Z3331⟩,⟨⟨(R u71 Z362 71),Z5200,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1395 28),Z6811,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2403,Z3611⟩,⟨⟨Z679,(R (R Z5381 u63 63) u127 127),Z679,Z679⟩,⟨(R u50 Z1732 50),(R Z7088 u82 82),(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z2664,Z3861⟩,⟨⟨Z952,(R (R Z5624 u63 63) u127 127),Z952,Z952⟩,⟨Z1969,(R Z7623 u104 104),Z1969,Z1969⟩,Z2911,(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5020 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1220,(R Z6082 u104 104),Z1220,Z1220⟩,Z2239,Z3390⟩,⟨⟨(R u65 Z431 65),(R (R Z5246 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6860,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2463,Z3696⟩,⟨⟨(R u7 Z725 7),Z5415,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u67 67),(R Z7166 u104 104),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2697,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u28 Z981 28),Z5717,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1997 7),Z7799,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2949 121),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z288,Z5058,Z288,Z288⟩,⟨(R u57 Z1251 57),Z6334,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2274,Z3470⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5306 u63 63) u127 127),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u93 Z1591 93),Z6886,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u121 Z2550 121),Z3760⟩,⟨⟨Z788,Z5473,Z788,Z788⟩,⟨(R u36 Z1836 36),(R Z7284 u104 104),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R Z2766 u125 125),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R (R Z1022 u82 82) u92 92),Z5766,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,(R u57 Z2089 57),(R u57 Z3021 57),Z4905⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5153,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z6741,Z1341,Z1341⟩,(R Z2342 u125 125),Z3527⟩,⟨⟨(R u93 Z635 93),Z5344,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1672 1),(R Z7011 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2643,Z3818⟩,⟨⟨(R u65 Z849 65),Z5599,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u69 69),(R Z7539 u82 82),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2849 u63 63),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z1087,Z5808,Z1087,Z1087⟩,(R (R Z2162 u46 46) u58 58),(R (R Z3119 u92 92) u128 128),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4989,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2222,Z3353⟩,⟨⟨(R u71 Z368 71),Z5206,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1403 28),Z6821,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2429,Z3620⟩,⟨⟨(R Z702 u94 94),(R (R Z5389 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1760 u100 100),Z7145,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u50 Z2668 50),Z3873⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5634,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1974 u104 104),Z7669,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2929 u104 104) u128 128),(R (R Z4854 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z5035 u63 63) u127 127),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1224,Z6118,Z1224,Z1224⟩,Z2243,Z3425⟩,⟨⟨Z457,(R (R Z5267 u63 63) u127 127),Z457,Z457⟩,⟨(R u62 Z1513 62),Z6865,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R (R Z2480 u46 46) u64 64),Z3712⟩,⟨⟨(R u71 Z740 71),Z5433,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1822 36),Z7220,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2715 u100 100) u114 114),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z986,(R (R Z5731 u63 63) u127 127),Z986,Z986⟩,⟨(R u71 Z2021 71),(R Z7808 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121),(R (R Z4885 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,Z5080,Z293,Z293⟩,⟨(R u121 Z1276 121),(R Z6514 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2292 u76 76) u100 100),Z3491⟩,⟨⟨Z538,(R (R Z5311 u63 63) u127 127),Z538,Z538⟩,⟨(R u28 Z1612 28),Z6890,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R (R (R u50 Z2581 50) u54 54) u58 58),Z3775⟩,⟨⟨Z800,Z5485,Z800,Z800⟩,⟨Z1871,(R Z7389 u104 104),Z1871,Z1871⟩,(R u126 Z2800 126),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u93 Z1054 93),(R (R Z5782 u63 63) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u121 Z2117 121),(R u57 Z3034 57),Z4921⟩⟩,⟨⟨⟨Z334,Z5168,Z334,Z334⟩,⟨Z1358,(R Z6759 u104 104),Z1358,Z1358⟩,(R u126 Z2377 126),Z3546⟩,⟨⟨Z652,Z5350,Z652,Z652⟩,⟨(R u65 Z1695 65),Z7065,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2647,Z3825⟩,⟨⟨(R u65 Z856 65),Z5606,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,(R (R Z7547 u82 82) u104 104),Z1924,Z1924⟩,(R Z2874 u87 87),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R Z1100 u54 54),(R (R Z5815 u63 63) u127 127),(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2175,(R u62 (R u57 Z3129 57) 62),Z4948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5008,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R (R Z5871 u63 63) u127 127),Z1182,Z1182⟩,Z2226,Z3373⟩,⟨⟨(R u1 Z392 1),Z5212,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1412 28),Z6837,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2440,Z3653⟩,⟨⟨(R u7 Z707 7),(R (R Z5396 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z7149,Z1765,Z1765⟩,(R u36 Z2674 36),Z3877⟩,⟨⟨Z973,Z5648,Z973,Z973⟩,⟨(R u7 Z1984 7),Z7714,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2940 57),(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z5047,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R Z1229 u87 87),(R Z6150 u104 104),(R Z1229 u87 87),(R Z1229 u87 87)⟩,Z2248,Z3445⟩,⟨⟨Z485,(R (R Z5284 u63 63) u127 127),Z485,Z485⟩,⟨(R u62 Z1519 62),(R Z6869 u104 104),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2504 u104 104) u128 128),Z3733⟩,⟨⟨(R u71 Z748 71),Z5460,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1827 36),Z7265,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2735,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨Z1002,(R (R Z5746 u63 63) u127 127),Z1002,Z1002⟩,⟨Z2038,Z7814,Z2038,Z2038⟩,(R u121 Z2962 121),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5087 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1288,Z6702,Z1288,Z1288⟩,Z2310,Z3503⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5317,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1640,Z6895,Z1640,Z1640⟩,(R (R (R u50 Z2586 50) u54 54) u58 58),Z3782⟩,⟨⟨(R Z807 u76 76),Z5492,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1897 u5 5),(R Z7463 u104 104),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u126 Z2813 126),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z5788 u63 63) u127 127),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u121 Z2125 121),(R u121 Z3058 121),Z4927⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5177 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1385,(R Z6793 u82 82),Z1385,Z1385⟩,(R u126 Z2386 126),Z3564⟩,⟨⟨Z658,Z5369,Z658,Z658⟩,⟨(R u65 Z1703 65),Z7074,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655,Z3830⟩,⟨⟨Z885,Z5610,Z885,Z885⟩,⟨Z1937,Z7586,Z1937,Z1937⟩,Z2878,(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1118,Z5828,Z1118,Z1118⟩,Z2186,(R u126 Z3205 126),Z4955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4965 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5836 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,Z2207,Z3322⟩,⟨⟨(R u7 Z343 7),Z5195,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1390 u92 92),(R Z6802 u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u126 Z2394 126),Z3585⟩,⟨⟨(R Z676 u46 46),Z5375,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z7080,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,Z2660,Z3858⟩,⟨⟨(R Z942 u3 3),(R (R Z5616 u63 63) u127 127),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1959,Z7608,Z1959,Z1959⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5017,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1207,(R Z6010 u104 104),Z1207,Z1207⟩,Z2236,Z3385⟩,⟨⟨(R u65 Z427 65),Z5243,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1487 93),Z6857,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2454,Z3672⟩,⟨⟨(R u7 Z720 7),Z5412,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7158 u104 104),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u50 Z2681 50),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u28 Z978 28),Z5713,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1993 7),Z7780,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2946 57),(R (R Z4868 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z5055 u63 63) u127 127),Z267,Z267⟩,⟨Z1235,Z6162,Z1235,Z1235⟩,(R u36 Z2259 36),Z3456⟩,⟨⟨Z491,Z5296,Z491,Z491⟩,⟨(R u93 Z1580 93),Z6880,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u57 Z2518 57),Z3756⟩,⟨⟨(R Z779 u12 12),Z5469,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1833 36),Z7274,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2758,(R (R (R (R Z4767 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z5757,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z2054,Z7829,Z2054,Z2054⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5147 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z6732,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,Z2332,Z3521⟩,⟨⟨Z626,(R (R Z5326 u63 63) u127 127),Z626,Z626⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6900,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2634,Z3805⟩,⟨⟨(R u1 Z814 1),(R (R Z5507 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1905,(R Z7490 u82 82),Z1905,Z1905⟩,Z2832,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z1081,Z5798,Z1081,Z1081⟩,(R (R Z2157 u46 46) u58 58),(R u28 Z3091 28),Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4983,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),Z5848,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2219,Z3335⟩,⟨⟨(R u71 Z363 71),Z5201,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1396 28),(R Z6813 u104 104),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2405,Z3613⟩,⟨⟨Z683,Z5382,Z683,Z683⟩,⟨Z1743,(R Z7091 u82 82),Z1743,Z1743⟩,Z2665,Z3863⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5628,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R Z1971 u104 104),(R Z7624 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2925 u104 104) u128 128),(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5025,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1221,Z6090,Z1221,Z1221⟩,Z2240,Z3417⟩,⟨⟨Z436,Z5258,Z436,Z436⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6861,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2472,Z3707⟩,⟨⟨(R u71 Z733 71),(R (R Z5416 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1819 36),Z7167,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2699,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z982,Z5721,Z982,Z982⟩,⟨(R u71 Z2016 71),Z7800,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2951 121),(R (R Z4879 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,Z5065,Z289,Z289⟩,⟨(R u121 Z1265 121),Z6338,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2280,Z3471⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5308,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z6887 u82 82),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u121 Z2551 121),Z3761⟩,⟨⟨Z794,Z5479,Z794,Z794⟩,⟨(R u36 Z1837 36),(R Z7285 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R Z2767 u125 125),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z1023,(R (R Z5767 u63 63) u127 127),Z1023,Z1023⟩,(R u57 Z2095 57),(R u57 Z3022 57),Z4908⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5156 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1346 28),(R Z6743 u104 104),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2344 u125 125),Z3531⟩,⟨⟨(R u93 Z641 93),Z5345,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1689 65),(R Z7017 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2644,Z3820⟩,⟨⟨(R u65 Z851 65),Z5600,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1921 u69 69),(R (R Z7541 u82 82) u104 104),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2850 u63 63),(R (R (R (R Z4798 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1088,(R (R Z5810 u63 63) u127 127),Z1088,Z1088⟩,Z2164,(R (R Z3120 u92 92) u128 128),Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4990 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R (R Z5865 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2223,Z3355⟩,⟨⟨(R Z386 u104 104),(R (R Z5207 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u28 Z1405 28),Z6822,(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2431,Z3644⟩,⟨⟨(R Z703 u94 94),Z5393,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7146,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u50 (R u36 Z2669 36) 50),Z3874⟩,⟨⟨Z970,Z5636,Z970,Z970⟩,⟨(R Z1976 u104 104),(R Z7679 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2930 u104 104) u128 128),(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z5038,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨Z1225,Z6134,Z1225,Z1225⟩,(R u36 Z2244 36),Z3427⟩,⟨⟨Z459,Z5275,Z459,Z459⟩,⟨(R u62 Z1515 62),Z6866,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2487,Z3713⟩,⟨⟨(R u71 Z742 71),Z5435,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1823 36),Z7224,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2716 u100 100) u114 114),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),Z5734,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2022 71),(R Z7809 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2956 121),(R (R Z4886 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5084,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1277 121),(R Z6582 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2293 u76 76) u100 100),Z3498⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5312 u63 63) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1614,Z6892,Z1614,Z1614⟩,(R (R (R u50 Z2582 50) u54 54) u58 58),Z3776⟩,⟨⟨Z804,Z5486,Z804,Z804⟩,⟨Z1879,(R Z7403 u82 82),Z1879,Z1879⟩,(R u126 Z2806 126),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z1056,Z5784,Z1056,Z1056⟩,(R u121 Z2119 121),(R u121 Z3046 121),Z4922⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5170,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,Z6760,Z1378,Z1378⟩,(R u126 Z2380 126),Z3547⟩,⟨⟨Z653,(R (R Z5351 u63 63) u127 127),Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z7068 u82 82),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2649,Z3826⟩,⟨⟨(R u50 Z877 50),(R (R Z5607 u63 63) u127 127),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1925,(R Z7548 u82 82),Z1925,Z1925⟩,(R (R Z2875 u87 87) u127 127),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R Z1102 u54 54),(R (R Z5816 u63 63) u127 127),(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2177,(R u62 (R u57 Z3130 57) 62),Z4949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,(R (R Z5872 u63 63) u127 127),Z1193,Z1193⟩,Z2232,Z3375⟩,⟨⟨(R u1 Z398 1),(R (R Z5221 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6848,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R Z2448 u127 127),Z3654⟩,⟨⟨(R u7 Z710 7),Z5399,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1773 36),Z7151,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u50 Z2677 50),Z3878⟩,⟨⟨Z974,(R (R Z5649 u63 63) u127 127),Z974,Z974⟩,⟨(R u7 Z1986 7),(R Z7724 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2942 57),(R (R Z4864 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),(R (R Z5050 u63 63) u127 127),(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨(R Z1230 u87 87),(R Z6151 u104 104),(R Z1230 u87 87),(R Z1230 u87 87)⟩,(R u36 Z2250 36),Z3446⟩,⟨⟨(R Z487 u76 76),Z5288,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u62 Z1520 62),(R Z6874 u104 104),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2505 u104 104) u128 128),Z3735⟩,⟨⟨(R u71 Z749 71),Z5462,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1828 36),(R Z7267 u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z2740 u54 54),(R (R Z4753 u12 12) u76 76)⟩,⟨⟨Z1003,Z5748,Z1003,Z1003⟩,⟨(R u36 Z2041 36),(R Z7823 u104 104),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z2963 121),(R (R Z4898 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5098,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1291 28),Z6713,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2316 u46 46),Z3505⟩,⟨⟨(R Z545 u67 67),Z5319,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z6896 u104 104),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2613,Z3783⟩,⟨⟨Z808,(R (R Z5493 u63 63) u127 127),Z808,Z808⟩,⟨Z1898,Z7464,Z1898,Z1898⟩,(R u126 Z2818 126),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1076,Z5792,Z1076,Z1076⟩,(R u121 Z2128 121),(R u121 Z3059 121),Z4929⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5188,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1386,(R Z6795 u82 82),Z1386,Z1386⟩,(R u126 Z2388 126),Z3566⟩,⟨⟨Z660,Z5371,Z660,Z660⟩,⟨(R u65 Z1704 65),Z7075,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2656,Z3833⟩,⟨⟨Z917,Z5612,Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),Z7598,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2884,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z5829,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2187,(R u126 Z3207 126),Z4956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4980,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1132 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2210,Z3323⟩,⟨⟨(R u7 Z344 7),Z5197,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1391 u92 92),Z6807,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2401,Z3586⟩,⟨⟨(R Z677 u46 46),Z5378,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z7081,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,Z2662,Z3859⟩,⟨⟨(R Z943 u3 3),Z5617,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1960,(R Z7613 u104 104),Z1960,Z1960⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5018,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1208,Z6030,Z1208,Z1208⟩,Z2237,Z3386⟩,⟨⟨(R u65 Z428 65),Z5244,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1490 93),(R Z6858 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2459,Z3675⟩,⟨⟨(R u7 Z722 7),Z5413,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z7163 u104 104),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u50 (R u36 Z2682 36) 50),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u28 Z979 28),Z5715,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1995 7),(R Z7789 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2947 57),(R (R Z4869 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5056 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u57 Z1239 57),(R Z6214 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2269,Z3458⟩,⟨⟨(R Z492 u76 76),(R (R Z5297 u63 63) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u93 Z1582 93),Z6884,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u121 Z2544 121),Z3757⟩,⟨⟨(R Z783 u12 12),Z5471,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1834 36),Z7276,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2761,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R (R Z1020 u82 82) u92 92),Z5759,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2083,(R Z7846 u104 104),Z2083,Z2083⟩,Z3018,(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5148,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6733,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2336,Z3524⟩,⟨⟨(R u93 Z628 93),Z5341,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1663 1),Z6938,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2637,Z3806⟩,⟨⟨(R u1 Z817 1),(R (R Z5508 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1911,(R Z7492 u82 82),Z1911,Z1911⟩,Z2838,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z1082,(R (R Z5801 u63 63) u127 127),Z1082,Z1082⟩,(R (R Z2159 u46 46) u58 58),(R (R Z3092 u58 58) u64 64),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4984,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R (R Z5849 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2220,Z3337⟩,⟨⟨(R u71 Z365 71),Z5204,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1398 28),Z6814,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2423,Z3615⟩,⟨⟨Z689,Z5386,Z689,Z689⟩,⟨Z1756,Z7120,Z1756,Z1756⟩,Z2666,Z3866⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5630,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R Z1972 u104 104),Z7660,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2926 u128 128),(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5032,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1222,Z6110,Z1222,Z1222⟩,Z2241,Z3422⟩,⟨⟨Z440,Z5264,Z440,Z440⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6862,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R (R Z2475 u46 46) u64 64),Z3708⟩,⟨⟨(R u71 Z736 71),(R (R Z5417 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1820 36),(R Z7202 u82 82),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2701,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z983,Z5728,Z983,Z983⟩,⟨(R u71 Z2018 71),Z7801,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2952 121),(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z5066,Z290,Z290⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6342,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R Z2289 u100 100),Z3472⟩,⟨⟨(R Z519 u3 3),(R (R Z5309 u63 63) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1606,Z6888,Z1606,Z1606⟩,(R Z2556 u114 114),Z3762⟩,⟨⟨Z798,(R (R Z5480 u63 63) u127 127),Z798,Z798⟩,⟨(R u36 Z1838 36),(R Z7286 u104 104),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R Z2770 u125 125),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z5770,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,(R u121 Z2112 121),(R u57 Z3032 57),Z4911⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5157,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1347 28),Z6756,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2345 u125 125),Z3534⟩,⟨⟨(R u93 Z644 93),Z5348,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1692 65),(R Z7028 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2645,Z3823⟩,⟨⟨(R u65 Z853 65),Z5601,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1922 u69 69),(R Z7542 u82 82),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R Z2851 u63 63),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z1093,Z5812,Z1093,Z1093⟩,Z2166,(R Z3121 u92 92),Z4944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5002,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1148 7),(R (R Z5867 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2224,Z3357⟩,⟨⟨Z387,Z5209,Z387,Z387⟩,⟨(R u28 Z1407 28),(R Z6824 u104 104),(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2432,Z3647⟩,⟨⟨(R Z704 u94 94),Z5394,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7147 u104 104),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2671,Z3875⟩,⟨⟨Z971,(R (R Z5637 u63 63) u127 127),Z971,Z971⟩,⟨Z1977,Z7705,Z1977,Z1977⟩,(R u57 Z2938 57),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z5040,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨Z1226,Z6139,Z1226,Z1226⟩,Z2245,Z3428⟩,⟨⟨(R Z461 u12 12),(R (R Z5276 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 Z1516 62),Z6867,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2493,Z3715⟩,⟨⟨(R u71 Z745 71),Z5439,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1824 36),Z7258,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R Z2718 u100 100) u114 114),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u28 Z988 28),Z5736,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2023 71),(R Z7810 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2957 121),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5085,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6682 u104 104),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2294 u76 76) u100 100),Z3500⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5314,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u28 Z1623 28),Z6893,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R u50 Z2584 50) u58 58),Z3778⟩,⟨⟨(R Z805 u76 76),(R (R Z5487 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1893 u5 5),Z7426,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u126 Z2807 126),(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R u93 Z1058 93),(R (R Z5785 u63 63) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u121 Z2121 121),(R u121 Z3047 121),Z4924⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5171 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,Z6785,Z1381,Z1381⟩,(R u126 Z2382 126),Z3548⟩,⟨⟨Z654,Z5363,Z654,Z654⟩,⟨(R u65 Z1700 65),Z7071,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2651,Z3827⟩,⟨⟨(R u50 Z879 50),Z5608,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1928,(R (R Z7557 u82 82) u104 104),Z1928,Z1928⟩,(R (R Z2876 u87 87) u127 127),(R (R Z4810 u12 12) u76 76)⟩,⟨⟨Z1105,Z5819,Z1105,Z1105⟩,Z2183,(R u62 Z3183 62),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5011 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,Z5883,Z1197,Z1197⟩,Z2233,Z3378⟩,⟨⟨(R u65 Z415 65),Z5236,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6849,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,(R Z2450 u127 127),Z3658⟩,⟨⟨(R u7 Z713 7),Z5401,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1782,(R Z7153 u104 104),Z1782,Z1782⟩,(R u50 (R u36 Z2678 36) 50),Z3879⟩,⟨⟨(R u28 Z975 28),Z5650,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1987 7),Z7769,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2943 57),(R (R Z4865 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5052,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1231 u87 87),Z6154,(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R u36 Z2253 36),Z3449⟩,⟨⟨(R Z488 u76 76),Z5289,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1553,(R Z6875 u104 104),Z1553,Z1553⟩,(R (R Z2506 u104 104) u128 128),Z3737⟩,⟨⟨(R u71 Z751 71),(R (R Z5463 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1829 36),Z7268,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2741 u54 54),(R (R Z4755 u12 12) u76 76)⟩,⟨⟨Z1006,(R (R Z5749 u63 63) u127 127),Z1006,Z1006⟩,⟨(R u36 Z2042 36),(R Z7824 u104 104),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4899 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5101 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1300 28),Z6723,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R Z2318 u46 46),Z3506⟩,⟨⟨Z599,Z5323,Z599,Z599⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6897,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2619,Z3784⟩,⟨⟨(R Z809 u76 76),Z5503,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1899,Z7465,Z1899,Z1899⟩,(R Z2821 u114 114),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨Z1077,Z5793,Z1077,Z1077⟩,Z2136,(R u121 Z3060 121),Z4933⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5189 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1387,(R Z6798 u82 82),Z1387,Z1387⟩,(R u126 Z2390 126),Z3568⟩,⟨⟨Z663,(R (R Z5372 u63 63) u127 127),Z663,Z663⟩,⟨Z1712,(R Z7077 u104 104),Z1712,Z1712⟩,Z2657,Z3837⟩,⟨⟨Z926,Z5613,Z926,Z926⟩,⟨(R (R Z1949 u46 46) u54 54),Z7602,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2885,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R (R Z5831 u63 63) u127 127),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,Z2189,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4958⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21841 ok21841)
