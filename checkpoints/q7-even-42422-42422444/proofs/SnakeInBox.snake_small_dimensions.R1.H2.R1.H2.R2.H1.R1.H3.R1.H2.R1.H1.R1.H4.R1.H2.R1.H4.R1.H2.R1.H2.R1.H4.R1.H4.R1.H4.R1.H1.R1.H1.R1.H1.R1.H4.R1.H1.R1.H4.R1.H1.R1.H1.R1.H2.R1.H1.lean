import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s33974 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981886979388424203) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 9150620983040286703660) (lf 15235063971) (lf 15235063971)) (node (lf 62127843418185) (lf 1117019159478976584) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175145137) (lf 8560226086891635212320) (lf 16175145137) (lf 16175145137))) (node (node (lf 647215) (lf 1117015861950873696) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 1080980466318344244) (lf 3020251173) (lf 3020251173)) (node (lf 6510256201) (lf 5534689829625983565832) (lf 6510256201) (lf 6510256201)) (node (lf 3162383) (lf 8191246178216592326704) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 8265096191712208519192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 8456306742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789635) (lf 8191291192222633558024) (lf 15369789635) (lf 15369789635)) (lf 3391821)) (node (node (lf 18143888187405) (lf 981879282806980652) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674957) (lf 1008923970718318656) (lf 15369674957) (lf 15369674957)) (node (lf 8121098345) (lf 7674638249566820237332) (lf 8121098345) (lf 8121098345)) (lf 3219847))) (node (node (node (lf 1597575) (lf 126450682822667) (lf 1597575) (lf 1597575)) (node (lf 15302230181) (lf 136347495350324) (lf 15302230181) (lf 15302230181)) (node (lf 1080987069898653840) (lf 8265105231896812109908) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 135255098540210) (lf 1071957877390688292) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5435957257) (lf 7895981166252251250712) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 119855223881780) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224209946) (lf 7674521149379438624776) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 936859785516154954) (lf 3195163) (lf 3195163))) (node (node (lf 1677910037) (lf 7822194192156302082076) (lf 1677910037) (lf 1677910037)) (node (lf 104466155389082) (lf 918836583665762362) (lf 104466155389082) (lf 104466155389082)) (node (lf 127558718603428) (lf 8191020978444014092300) (lf 127558718603428) (lf 127558718603428)) (lf 3440987)) (node (node (lf 4228128799) (lf 94566456148012) (lf 4228128799) (lf 4228128799)) (node (lf 1035945575395639430) (lf 1053965465221333056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630363545428901930) (lf 7305658333195195957270) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85770967187484))) (node (node (node (lf 1368199) (lf 981896874993221643) (lf 1368199) (lf 1368199)) (node (lf 7046750217) (lf 116553870213172) (lf 7046750217) (lf 7046750217)) (node (lf 186922681647124) (lf 8634085150467459645526) (lf 186922681647124) (lf 186922681647124)) (node (lf 206716307161192) (lf 7305766428382346068006) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1543675923) (lf 1035911484024455192) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 1117021358502264884) (lf 16040452267) (lf 16040452267)) (node (lf 69825364451415) (lf 8560027915313891016712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 8560199086184591867974) (lf 3162411) (lf 3162411))) (node (node (lf 101715094446217) (lf 85766202376220) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356211759) (lf 1026922978078392378) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805324288199) (lf 7305658327697637818380) (lf 135805324288199) (lf 135805324288199)) (lf 3457381)) (node (node (lf 14966579351) (lf 94566456229932) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 131949851967552) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574767) (lf 7674566195271317061658) (lf 69826572574767) (lf 69826572574767)) (lf 102258474123275))) (node (node (node (lf 80999653353768227677749252) (lf 1053959967663112203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 128649974579252) (lf 102815948431523) (lf 102815948431523)) (node (lf 1108007568553951430) (lf 1117015861346893920) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 1044936280029069354) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 981868287690801176) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833297) (lf 112155286831158) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510338129) (lf 8560081958509419560968) (lf 6510338129) (lf 6510338129)) (lf 3473719)) (node (node (lf 102814874558611) (lf 1116978477548503068) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441187619047604256) (lf 963882476215304256) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62129454243941) (lf 5903633724897170210836) (lf 62129454243941) (lf 62129454243941)) (lf 3408241)) (node (node (lf 88521223381137) (lf 8855392013067104190508) (lf 88521223381137) (lf 88521223381137)) (node (lf 13758980237) (lf 1080981565829988424) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 8560027928508030550048) (lf 1974385) (lf 1974385)) (lf 102263641554998)))) (node (node (node (node (lf 548869) (lf 4832362503) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 1116987274044571692) (lf 12013887651) (lf 12013887651)) (node (lf 101553310987325458780586000) (lf 128651317035080) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 7305658340891777351716) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 131949851967499) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 1008923970718318644) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704851481) (lf 828743704423596040) (lf 5704851481) (lf 5704851481)) (node (lf 3293455) (lf 8560226095687728234544) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 954846692342661144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513944) (lf 116556688949302) (lf 16644513944) (lf 16644513944)) (node (lf 15504007331) (lf 5534689831825006821388) (lf 15504007331) (lf 15504007331)) (lf 3211601)) (node (node (lf 88521223397525) (lf 1053936877918650412) (lf 88521223397525) (lf 88521223397525)) (node (lf 125358554316994) (lf 1080981565829988416) (lf 125358554316994) (lf 125358554316994)) (node (lf 136904835916005) (lf 999900282278887444) (lf 136904835916005) (lf 136904835916005)) (lf 3408255))) (node (node (node (lf 106663500726406) (lf 136347495432203) (lf 106663500726406) (lf 106663500726406)) (node (lf 88859811120685952352403462) (lf 918836583665713204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107603027) (lf 8634085149367948017748) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 828755801064947750) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 9150359763266782461976) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1080987063388209204) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066907) (lf 7674539163777948139528) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 1071971072872398928) (lf 3326235) (lf 3326235))) (node (node (lf 18143619751945) (lf 85766739230748) (lf 18143619751945) (lf 18143619751945)) (node (lf 483381) (lf 1008908577555349562) (lf 483381) (lf 483381)) (node (lf 57731273252903) (lf 7305586270103599759372) (lf 57731273252903) (lf 57731273252903)) (lf 3211615)) (node (node (lf 6375596059) (lf 837764097147093036) (lf 6375596059) (lf 6375596059)) (node (lf 7047028807) (lf 1053967664244621376) (lf 7047028807) (lf 7047028807)) (node (lf 131407411765419) (lf 999900282413105174) (lf 131407411765419) (lf 131407411765419)) (lf 963856091224653852))) (node (node (node (lf 1677860873) (lf 963886877550231636) (lf 1677860873) (lf 1677860873)) (node (lf 7046832137) (lf 125351036977204) (lf 7046832137) (lf 7046832137)) (node (lf 5839151175) (lf 9150666042126304673878) (lf 5839151175) (lf 5839151175)) (node (lf 16712016057) (lf 7674737338654227218470) (lf 16712016057) (lf 16712016057))) (node (node (lf 10403094675) (lf 83571339853848) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 136347898544180) (lf 1450033) (lf 1450033)) (node (lf 105785658228184424664121374) (lf 7010510420318724866056) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 8781587036667273412678) (lf 3309867) (lf 3309867))) (node (node (lf 828750302635278484) (lf 918820090991345692) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 69823216672815) (lf 112155286896704) (lf 69823216672815) (lf 69823216672815)) (node (lf 127008828350631) (lf 828759097855049740) (lf 127008828350631) (lf 127008828350631)) (lf 3424615)) (node (node (lf 53328528777241) (lf 981879282807144492) (lf 53328528777241) (lf 53328528777241)) (node (lf 119860459299010) (lf 1053954470104891464) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826438291503) (lf 7010555466210603302938) (lf 69826438291503) (lf 69826438291503)) (lf 112155286732811))) (node (node (node (lf 95118293082253) (lf 117656804900950) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361715875) (lf 1008918473160097844) (lf 129204361715875) (lf 129204361715875)) (node (lf 1108007568553853078) (lf 9150666049822886068324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3482023) (lf 8560289142783976652842) (lf 3482023) (lf 3482023))) (node (node (lf 83418980840616371656237074) (lf 1080947480969347096) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1080961229026328720) (lf 123151745286198) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1585320401457250336) (lf 936849886690279432) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522881)) (node (node (lf 120409073901723) (lf 8855392004271011168284) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630403) (lf 1117004865827602496) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 7674539170375017906196) (lf 66528037642343) (lf 66528037642343)) (lf 3506545)) (node (node (lf 725166411895472272) (lf 8855401020266358947884) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5436465223) (lf 1117012562409111624) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 828759099197227040) (lf 62129454063665) (lf 62129454063665)) (lf 112155286749195)))) (node (node (node (node (lf 286731) (lf 116553870213131) (lf 286731) (lf 286731)) (node (lf 3557138469) (lf 112155286749236) (lf 3557138469) (lf 3557138469)) (node (lf 101553901350691461164236816) (lf 9150548943038434689100) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 828759099465662500) (lf 679987) (lf 679987))) (node (node (lf 95668115996806) (lf 8486204919017992585240) (lf 95668115996806) (lf 95668115996806)) (node (lf 95119232770189) (lf 1117010363385823284) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120967193) (lf 8559955857719852957704) (lf 8120967193) (lf 8120967193)) (node (lf 3227925) (lf 936853188446388286) (lf 3227925) (lf 3227925))) (node (node (lf 711652314142883974) (lf 963853891597418520) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1531963) (lf 1035951066443415606) (lf 1531963) (lf 1531963)) (node (lf 195720049893474) (lf 6124985642184786214924) (lf 195720049893474) (lf 195720049893474)) (lf 3391829)) (node (node (lf 720662262378037388) (lf 837764092583657516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98530627489893313900199942) (lf 1026940568519524416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033582820) (lf 8191246162823429537812) (lf 131957033582820) (lf 131957033582820)) (lf 702645113813434392))) (node (node (node (lf 1409392645) (lf 123151745351687) (lf 1409392645) (lf 1409392645)) (node (lf 126455045701766) (lf 1008908577555300404) (lf 126455045701766) (lf 126455045701766)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 8560081975002093977638) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715081) (lf 83567179104280) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 1053967664244621364) (lf 7449468967) (lf 7449468967)) (node (lf 122060489244826) (lf 7305631303900850290696) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277089) (lf 8191246185913173721150) (lf 3277089) (lf 3277089))) (node (node (lf 88520954929301) (lf 981870486713958428) (lf 88520954929301) (lf 88520954929301)) (node (lf 532525) (lf 1080966172667019322) (lf 532525) (lf 532525)) (node (lf 108203214755541699262988326) (lf 7453178237092054122508) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342687)) (node (node (lf 10805829787) (lf 963864884029161516) (lf 10805829787) (lf 10805829787)) (node (lf 5436416009) (lf 1053968763756265536) (lf 5436416009) (lf 5436416009)) (node (lf 130857655943338) (lf 8191210135125922136086) (lf 130857655943338) (lf 130857655943338)) (lf 94567060209708))) (node (node (node (lf 83572548509830) (lf 1117009263874179079) (lf 83572548509830) (lf 83572548509830)) (node (lf 1400875) (lf 136347495432244) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 9150639022727563657306) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640382) (lf 8781559997477323096102) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013723795) (lf 83571339870232) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446959) (lf 963872580610506806) (lf 62126769446959) (lf 62126769446959)) (node (lf 123710025162911) (lf 8781397851398063046664) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326257) (lf 8781695125257353756746) (lf 3326257) (lf 3326257))) (node (node (lf 1269787) (lf 1008892084880932892) (lf 1269787) (lf 1269787)) (node (lf 12819316894) (lf 123151745351744) (lf 12819316894) (lf 12819316894)) (node (lf 135805189808295) (lf 7453340366678639755276) (lf 135805189808295) (lf 135805189808295)) (lf 3441003)) (node (node (lf 87046200935750735069642768) (lf 94566456295468) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128657491845314) (lf 1026937269984591944) (lf 128657491845314) (lf 128657491845314)) (node (lf 132507192090855) (lf 1044936278955327514) (lf 132507192090855) (lf 132507192090855)) (lf 119852807651339))) (node (node (node (lf 94568470151309) (lf 1053962166686400523) (lf 94568470151309) (lf 94568470151309)) (node (lf 1053937981860438178) (lf 1117004865827602484) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8120885333) (lf 1117019159881777254) (lf 8120885333) (lf 8120885333)) (node (lf 3260681) (lf 936849889374634032) (lf 3260681) (lf 3260681))) (node (node (lf 117108525703317) (lf 954846689523990552) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 136347495432246) (lf 3691421747) (lf 3691421747)) (node (lf 15101206689) (lf 7305766411889671651336) (lf 15101206689) (lf 15101206689)) (lf 3227975)) (node (node (lf 981886983952629915) (lf 9150593952646429409308) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 13624729795) (lf 1008922871206674496) (lf 13624729795) (lf 13624729795)) (node (lf 7047274569) (lf 828752501322055700) (lf 7047274569) (lf 7047274569)) (lf 3252619)) (node (node (lf 1008894837821472912) (lf 9150566939844758159404) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6375989323) (lf 1080987063388209224) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792259289136) (lf 891813892027105312) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 123151745204235)))) (node (node (node (node (lf 548899) (lf 123154362794048) (lf 548899) (lf 548899)) (node (lf 11544076450) (lf 125351036895284) (lf 11544076450) (lf 11544076450)) (node (lf 132506252353681) (lf 9150639015030982262860) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 855785095276511268) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 774702702281457688) (lf 3288473613) (lf 3288473613)) (node (lf 96768634470540) (lf 1035947767908483124) (lf 96768634470540) (lf 96768634470540)) (node (lf 1794139) (lf 6124994647185017716744) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 936857586492899398) (lf 3277079) (lf 3277079))) (node (node (lf 963857191810515078) (lf 8855464059666025971736) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911211163) (lf 126452293746742) (lf 105015911211163) (lf 105015911211163)) (node (lf 195720049893412) (lf 7010429357724455305228) (lf 195720049893412) (lf 195720049893412)) (lf 3227993)) (node (node (lf 87971467526284) (lf 1008900880973873196) (lf 87971467526284) (lf 87971467526284)) (node (lf 127008023044291) (lf 1117012562409111616) (lf 127008023044291) (lf 127008023044291)) (node (lf 1925227) (lf 8781695095570539806740) (lf 1925227) (lf 1925227)) (lf 1008889888475185176))) (node (node (node (lf 319495) (lf 128651921014856) (lf 319495) (lf 319495)) (node (lf 2617548809) (lf 1116994970222805044) (lf 2617548809) (lf 2617548809)) (node (lf 14430134419) (lf 9150666041026793046100) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 936849888703545382) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027071633) (lf 963853888912785432) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 1080990361923141684) (lf 12819243183) (lf 12819243183)) (node (lf 1826911) (lf 6493992579054663139336) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 8191291221909447508030) (lf 3309863) (lf 3309863))) (node (node (lf 101715631349911) (lf 1053928081825628188) (lf 101715631349911) (lf 101715631349911)) (node (lf 368669) (lf 102263037689914) (lf 368669) (lf 368669)) (node (lf 128108608643239) (lf 7305631306099873546252) (lf 128108608643239) (lf 128108608643239)) (lf 3514795)) (node (node (lf 10671579287) (lf 1035922479140831276) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 1080992560946430016) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 8781541974282720559126) (lf 69826572574827) (lf 69826572574827)) (lf 918828891043889196))) (node (node (node (lf 221195) (lf 1008923973335646294) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 117653516124212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804653068487) (lf 9150621011627589025888) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040033) (lf 8560289140584953397286) (lf 2040033) (lf 2040033))) (node (node (lf 7748434236364146507923) (lf 83567716073496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583834161) (lf 1035930175722176566) (lf 7583834161) (lf 7583834161)) (node (lf 123160269373598) (lf 7010555456314998652936) (lf 123160269373598) (lf 123160269373598)) (lf 3506485)) (node (node (lf 85232590957989897410068490) (lf 1080949679992602652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592305) (lf 131948912115776) (lf 4362592305) (lf 4362592305)) (node (lf 9076843046387410583718) (lf 8191264172823892541452) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3285391)) (node (node (lf 87046201075363972785569808) (lf 9150503889449974857772) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1495239061920104460) (lf 1117009263874179144) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080995317913796782) (lf 8191291202118238208026) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 136347495333895))) (node (node (node (lf 253969) (lf 1026943867054456843) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 1008922871206674484) (lf 1417261) (lf 1417261)) (node (lf 6510272537) (lf 5460866824533992112136) (lf 6510272537) (lf 6510272537)) (node (lf 3244301) (lf 7453340386469849055280) (lf 3244301) (lf 3244301))) (node (node (lf 116558702747794) (lf 1116976278525247512) (lf 116558702747794) (lf 116558702747794)) (node (lf 3557072917) (lf 126450682888246) (lf 3557072917) (lf 3557072917)) (node (lf 7181475939) (lf 7674737322161552801800) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 18143888236557) (lf 94562832252972) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1080980466318344256) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 7674593213570546450452) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 2886000675) (lf 9150593961442522431532) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 1080989262411497544) (lf 7449862223) (lf 7449862223)) (node (lf 16175194321) (lf 8191210140623480274976) (lf 16175194321) (lf 16175194321)) (lf 8456159243))))) (node (node (node (node (node (lf 90117) (lf 1026922976333217803) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 8855491092258906521644) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192781) (lf 126452293746760) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 8560289137286418513952) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 81605370723245044590002182) (lf 123153758814219) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1117009263874179124) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120967253) (lf 5903624711100845686792) (lf 8120967253) (lf 8120967253)) (node (lf 3211535) (lf 8560181059691454447664) (lf 3211535) (lf 3211535))) (node (node (lf 84023517438318590189256710) (lf 8486457120597125791768) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 963882476215304246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789603) (lf 8560226073697495678984) (lf 15369789603) (lf 15369789603)) (lf 3457357)) (node (node (lf 2214830101) (lf 1008900880973856812) (lf 2214830101) (lf 2214830101)) (node (lf 14228750530) (lf 1026938369496236096) (lf 14228750530) (lf 14228750530)) (node (lf 7584161865) (lf 8560081965106489327636) (lf 7584161865) (lf 7584161865)) (lf 3416479))) (node (node (node (lf 1335443) (lf 128649974513675) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8456159284) (lf 1368103) (lf 1368103)) (node (lf 131956429430928) (lf 8634040113371674230868) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023543) (lf 8560145024297365651492) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 8043555118842196099096) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 1026943867054456884) (lf 3288719399) (lf 3288719399)) (node (lf 1558295504352788506) (lf 8191029983444245594120) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 1044946176573243466) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768329) (lf 85765531271196) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816283967642) (lf 954865381221597242) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892455) (lf 8559955859918876213260) (lf 1892455) (lf 1892455)) (lf 3473755)) (node (node (lf 6375612447) (lf 837764092986343468) (lf 6375612447) (lf 6375612447)) (node (lf 5436416071) (lf 1080987063388209216) (lf 5436416071) (lf 5436416071)) (node (lf 1630361895557480490) (lf 7305703369191469744150) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85766202163211))) (node (node (node (lf 1630343) (lf 1053954470104891403) (lf 1630343) (lf 1630343)) (node (lf 3288637449) (lf 117653516058676) (lf 3288637449) (lf 3288637449)) (node (lf 14295916693) (lf 8855446079352376918102) (lf 14295916693) (lf 14295916693)) (node (lf 16712130793) (lf 8560145025396877279270) (lf 16712130793) (lf 16712130793))) (node (node (lf 1812111379) (lf 1053925882802372632) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 128651317035060) (lf 12819226791) (lf 12819226791)) (node (lf 69825364451407) (lf 8781388844198808289288) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 8781560015069509140550) (lf 3195179) (lf 3195179))) (node (node (lf 101715631349897) (lf 837755296893321244) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956087) (lf 1035930177333149754) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805324288167) (lf 8560036924712169029644) (lf 135805324288167) (lf 135805324288167)) (lf 3506533)) (node (node (lf 14966841503) (lf 918828887084433452) (lf 14966841503) (lf 14966841503)) (node (lf 129206375243971) (lf 136347898544192) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438324327) (lf 828753601236353050) (lf 69826438324327) (lf 69826438324327)) (lf 9060220980))) (node (node (node (lf 81000833945388945089052676) (lf 1080981567373705302) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 131948912115764) (lf 129204227498147) (lf 129204227498147)) (node (lf 999917328870719638) (lf 8855473108646722584676) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3318163) (lf 8191264189316566958122) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 1008889885857677336) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318457409680) (lf 116553870213174) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510338081) (lf 855785093397463048) (lf 6510338081) (lf 6510338081)) (lf 3244351)) (node (node (lf 120407060603027) (lf 8265060165114212745244) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 1008918473160097856) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 828744804740546580) (lf 66527500755045) (lf 66527500755045)) (lf 3441009)) (node (node (lf 123705863938201) (lf 9150539918246993887276) (lf 123705863938201) (lf 123705863938201)) (node (lf 14027432077) (lf 1117010363385823304) (lf 14027432077) (lf 14027432077)) (node (lf 62129856913489) (lf 828753601639006240) (lf 62129856913489) (lf 62129856913489)) (lf 9060220982)))) (node (node (node (node (lf 155655) (lf 9060286528) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 102258474139700) (lf 15235113123) (lf 15235113123)) (node (lf 101553901283135817486237712) (lf 1117024657037197384) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 8560036937906308562980) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 702645108243398680) (lf 1302663) (lf 1302663)) (node (lf 3288702989) (lf 1035945568885194804) (lf 3288702989) (lf 3288702989)) (node (lf 8120868889) (lf 7305577260705321746440) (lf 8120868889) (lf 8120868889)) (node (lf 3326223) (lf 8781650074967428808752) (lf 3326223) (lf 3326223))) (node (node (lf 118207768879251) (lf 8265105198911463276568) (lf 118207768879251) (lf 118207768879251)) (node (lf 16644513944) (lf 1008923970718318646) (lf 16644513944) (lf 16644513944)) (node (lf 15772442819) (lf 5682263784414951669772) (lf 15772442819) (lf 15772442819)) (lf 3244369)) (node (node (lf 88521223397517) (lf 1080958476085526572) (lf 88521223397517) (lf 88521223397517)) (node (lf 15302557900) (lf 1117010363385823296) (lf 15302557900) (lf 15302557900)) (node (lf 136905372803303) (lf 1044936278552674324) (lf 136905372803303) (lf 136905372803303)) (lf 3441023))) (node (node (node (lf 872488965) (lf 8456241163) (lf 872488965) (lf 872488965)) (node (lf 127005338427555) (lf 954865381221548084) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107619411) (lf 9150593983432754987092) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 828759099599880230) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 774702707247513624) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 1117015860944044084) (lf 4228243499) (lf 4228243499)) (node (lf 122610245001371) (lf 6051252706886319079432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 1044957171689521246) (lf 3178785) (lf 3178785))) (node (node (lf 2214797333) (lf 918820090991247388) (lf 2214797333) (lf 2214797333)) (node (lf 483373) (lf 1026922976333267002) (lf 483373) (lf 483373)) (node (lf 61029808136231) (lf 6272586616372495335436) (lf 61029808136231) (lf 61029808136231)) (lf 3244383)) (node (node (lf 4228112407) (lf 94562832351276) (lf 4228112407) (lf 4228112407)) (node (lf 4899528713) (lf 1080989262411497536) (lf 4899528713) (lf 4899528713)) (node (lf 129207851638955) (lf 1044936278686892054) (lf 129207851638955) (lf 129207851638955)) (lf 1008892087498440732))) (node (node (node (lf 4899151881) (lf 1008922873824018516) (lf 4899151881) (lf 4899151881)) (node (lf 1333122667527847972) (lf 126450682822708) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 6376054855) (lf 1117010363788755030) (lf 6376054855) (lf 6376054855)) (node (lf 136905708339384) (lf 8191246172719034187814) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12013707411) (lf 837753097467379736) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 102258876825654) (lf 3288719405) (lf 3288719405)) (node (lf 105785658228184424395685918) (lf 7305658325498614562824) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178801) (lf 8560289158177139441734) (lf 3178801) (lf 3178801))) (node (node (lf 828746454143238280) (lf 954848888547180572) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96111964126363120197550110) (lf 116553870278720) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805726941383) (lf 891813890684928012) (lf 135805726941383) (lf 135805726941383)) (lf 3457383)) (node (node (lf 53330676293661) (lf 1008900880974020652) (lf 53330676293661) (lf 53330676293661)) (node (lf 128656552321218) (lf 1117004865827602504) (lf 128656552321218) (lf 128656552321218)) (node (lf 110620845065368920025317422) (lf 7674638252865355120666) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 116553870114827))) (node (node (node (lf 112710479126669) (lf 117656200593419) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167055019) (lf 1026932871938015284) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798001593970114710) (lf 9150639029324633423974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 855785096081817648) (lf 3178761) (lf 3178761))) (node (node (lf 86321931657363) (lf 1116976278525181976) (lf 86321931657363) (lf 86321931657363)) (node (lf 131953275027600) (lf 125351036977206) (lf 131953275027600) (lf 131953275027600)) (node (lf 15101321425) (lf 999900281473581064) (lf 15101321425) (lf 15101321425)) (lf 3547567)) (node (node (lf 120409073868947) (lf 9150539909450900865052) (lf 120409073868947) (lf 120409073868947)) (node (lf 1663171) (lf 112158642372672) (lf 1663171) (lf 1663171)) (node (lf 62129454243913) (lf 828750302298767380) (lf 62129454243913) (lf 62129454243913)) (lf 3359091)) (node (node (lf 8264866511433774596240) (lf 9150548925446248644652) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 6376005711) (lf 1026943867054456904) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792662138960) (lf 7305703374689027883040) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 116557292929078)))) (node (node (node (node (lf 548875) (lf 117656804573248) (lf 548875) (lf 548875)) (node (lf 6778363941) (lf 116553870131252) (lf 6778363941) (lf 6778363941)) (node (lf 132506252353741) (lf 963882478899740748) (lf 132506252353741) (lf 132506252353741)) (node (lf 1666396739890462770) (lf 7305703376888051138596) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 8855139800492854706200) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 117656200593460) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120770585) (lf 8781316786604770230280) (lf 8120770585) (lf 8120770585)) (node (lf 3162391) (lf 999903583229689918) (lf 3162391) (lf 3162391))) (node (node (lf 7895918115861830975622) (lf 8855446045267516456984) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576050203) (lf 1117015860944044086) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339044) (lf 6272559594774731063308) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424597)) (node (node (lf 87971467575444) (lf 94562295398444) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217785703672605851654) (lf 1035947767908483136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 8560181044298291658772) (lf 136355080093924) (lf 136355080093924)) (lf 83571943997464))) (node (node (node (lf 2483134469) (lf 123154362794056) (lf 2483134469) (lf 2483134469)) (node (lf 126455515504774) (lf 1026922976333217844) (lf 126455515504774) (lf 126455515504774)) (node (lf 14295916691) (lf 8855473099850629562452) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 855785095410728998) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 83567715975192) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 1080989262411497524) (lf 7449600047) (lf 7449600047)) (node (lf 122060489179290) (lf 7674566185375712411656) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326241) (lf 8560181067388035842110) (lf 3326241) (lf 3326241))) (node (node (lf 84122774184073) (lf 1008892084880834588) (lf 84122774184073) (lf 84122774184073)) (node (lf 532509) (lf 1116994970222854202) (lf 532509) (lf 532509)) (node (lf 108203214782563847118569510) (lf 7674539165976971395084) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375457)) (node (node (lf 10805829783) (lf 981879282807078956) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874249) (lf 1080990361923141696) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207784521898) (lf 7674737329858134196246) (lf 129207784521898) (lf 129207784521898)) (lf 94562295316491))) (node (node (node (lf 9664798854) (lf 1117009264881107028) (lf 9664798854) (lf 9664798854)) (node (lf 90067113590792198824411146) (lf 8456241204) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 122609976631495) (lf 1117012562812010586) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563509310) (lf 8191291208715307974694) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161207443) (lf 837753097870065688) (lf 14161207443) (lf 14161207443)) (node (lf 4362477613) (lf 981886979388424246) (lf 4362477613) (lf 4362477613)) (node (lf 122610245099679) (lf 828755799051681800) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375413) (lf 8560289163674697580624) (lf 3375413) (lf 3375413))) (node (node (lf 50031738724379) (lf 1026906483658850332) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844126878) (lf 125351037042752) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076870068535266394310) (lf 7674737324360576057356) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457387)) (node (node (lf 87046201075363972919820312) (lf 7896125292435443646508) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1679437) (lf 1035944469373550664) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 1071957876719599642) (lf 132507192090799) (lf 132507192090799)) (lf 123154362794036))) (node (node (node (lf 112160656195725) (lf 1080983764853276683) (lf 112160656195725) (lf 112160656195725)) (node (lf 1053944579064430763) (lf 112158642372660) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5839167513) (lf 9150666053121420951658) (lf 5839167513) (lf 5839167513)) (node (lf 3326217) (lf 999900284157935664) (lf 3326217) (lf 3326217))) (node (node (lf 85772108734610) (lf 963853888912949272) (lf 85772108734610) (lf 85772108734610)) (node (lf 12550824099) (lf 8456241206) (lf 12550824099) (lf 12550824099)) (node (lf 123709957996704) (lf 7674701293364533772296) (lf 123709957996704) (lf 123709957996704)) (lf 3260743)) (node (node (lf 981886983952621714) (lf 94561624293420) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14161600707) (lf 1026937269984591936) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 6494001592850987663380) (lf 66528037642341) (lf 66528037642341)) (lf 3375481)) (node (node (lf 1008894837687255184) (lf 8412724198492798189612) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7449731147) (lf 1117015860944044104) (lf 7449731147) (lf 7449731147)) (node (lf 16175194345) (lf 909828290536620064) (lf 16175194345) (lf 16175194345)) (lf 128649974431755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745286155) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 126450682740788) (lf 125355869642914) (lf 125355869642914)) (node (lf 131956429430988) (lf 9150666036628746534988) (lf 131956429430988) (lf 131956429430988)) (node (lf 1859795) (lf 891813892295540772) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 774702703086764056) (lf 5435957261) (lf 5435957261)) (node (lf 95119165653132) (lf 1053962166686400564) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232909840411) (lf 6493929528659879837704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 999907981276201030) (lf 3293463) (lf 3293463))) (node (node (lf 1253401) (lf 1116976278928293912) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 131949851967542) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241507) (lf 7305577262904345001996) (lf 15638241507) (lf 15638241507)) (lf 3277145)) (node (node (lf 1302559) (lf 1026915279751790636) (lf 1302559) (lf 1302559)) (node (lf 117661100425350) (lf 119855223881792) (lf 117661100425350) (lf 117661100425350)) (node (lf 61030076604459) (lf 828750302432985110) (lf 61030076604459) (lf 61030076604459)) (lf 1116976279532273688))) (node (node (node (lf 581639) (lf 136348502523976) (lf 581639) (lf 581639)) (node (lf 7046750245) (lf 102263037575220) (lf 7046750245) (lf 7046750245)) (node (lf 14698569923) (lf 1117009264277127252) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 999900283486847014) (lf 16577781975) (lf 16577781975))) (node (node (lf 14027202705) (lf 981868287690702872) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 1117019159478976564) (lf 16040468655) (lf 16040468655)) (node (lf 53332690034775) (lf 828752500516749320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 8560226103384309628990) (lf 3408169) (lf 3408169))) (node (node (lf 101715094462601) (lf 1080949679992504348) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 954865384040333370) (lf 1564735) (lf 1564735)) (node (lf 135805726957799) (lf 7674566187574735667212) (lf 135805726957799) (lf 135805726957799)) (lf 3375461)) (node (node (lf 12819095707) (lf 1053936877918748716) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 1117021358502264896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574823) (lf 8191291199919214952470) (lf 69826572574823) (lf 69826572574823)) (lf 963864887317676076))) (node (node (node (lf 352267) (lf 1008923970718318603) (lf 352267) (lf 352267)) (node (lf 96218878664867) (lf 123151745351732) (lf 96218878664867) (lf 96218878664867)) (node (lf 122609976533143) (lf 1035951068054077536) (lf 122609976533143) (lf 122609976533143)) (node (lf 1974497) (lf 8781650069469870669862) (lf 1974497) (lf 1974497))) (node (node (lf 1220629) (lf 918817891968090136) (lf 1220629) (lf 1220629)) (node (lf 62126769446929) (lf 1053944574500094006) (lf 62126769446929) (lf 62126769446929)) (node (lf 123160269340830) (lf 7305703361494888349704) (lf 123160269340830) (lf 123160269340830)) (lf 3359031)) (node (node (lf 87421711769747) (lf 1116978477548437532) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592289) (lf 136347495497792) (lf 4362592289) (lf 4362592289)) (node (lf 9076870068535266164902) (lf 8781559983183671934988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309935)) (node (node (lf 88521357631641) (lf 7896161321232462676012) (lf 88521357631641) (lf 88521357631641)) (node (lf 182524098199564) (lf 116556688949320) (lf 182524098199564) (lf 182524098199564)) (node (lf 131957436268718) (lf 8560226083593100328986) (lf 131957436268718) (lf 131957436268718)) (lf 136348502523956))) (node (node (node (lf 385041) (lf 1035951068658057312) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 1026937269984591924) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120885321) (lf 828739306377019400) (lf 8120885321) (lf 8120885321)) (node (lf 3260685) (lf 8191210149419573297200) (lf 3260685) (lf 3260685))) (node (node (lf 116558702772373) (lf 83571340017688) (lf 116558702772373) (lf 116558702772373)) (node (lf 1387137825643986964) (lf 128649974579254) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181492323) (lf 8191246156226359771144) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 2214830107) (lf 918828887084269612) (lf 2214830107) (lf 2214830107)) (node (lf 14295867587) (lf 1117009263874179136) (lf 14295867587) (lf 14295867587)) (node (lf 8121032805) (lf 8560036929110215540756) (lf 8121032805) (lf 8121032805)) (lf 3473785)) (node (node (lf 11208532131) (lf 8855464070661142249516) (lf 11208532131) (lf 11208532131)) (node (lf 1712209) (lf 1117018059967332424) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 8560145022098342395936) (lf 16175194289) (lf 16175194289)) (lf 102258876825611))))) (node (node (node (node (node (lf 155653) (lf 1053944574500093963) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 9150666019036560490540) (lf 12013854883) (lf 12013854883)) (node (lf 62127843418129) (lf 1080992560946430024) (lf 62127843418129) (lf 62127843418129)) (node (lf 16174948529) (lf 6494001601647080685604) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187975) (lf 125352782102539) (lf 1187975) (lf 1187975)) (node (lf 3020251149) (lf 116556688949300) (lf 3020251149) (lf 3020251149)) (node (lf 6510256153) (lf 6124985639985762959368) (lf 6510256153) (lf 6510256153)) (node (lf 3244303) (lf 8781560002974881234992) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546404981246148614) (lf 8855392002071987912728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515672) (lf 1117004865827602486) (lf 1515672) (lf 1515672)) (node (lf 15772475619) (lf 8560289124092278980616) (lf 15772475619) (lf 15772475619)) (lf 3490125)) (node (node (lf 2214830093) (lf 1026915279751774252) (lf 2214830093) (lf 2214830093)) (node (lf 15302492354) (lf 1035945568885194816) (lf 15302492354) (lf 15302492354)) (node (lf 8121032777) (lf 891813891221798932) (lf 8121032777) (lf 8121032777)) (lf 3359103))) (node (node (node (lf 1597587) (lf 131948912050187) (lf 1597587) (lf 1597587)) (node (lf 3691372583) (lf 102258876825652) (lf 3691372583) (lf 3691372583)) (node (lf 1728595) (lf 8855401042256591503444) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 7674737337554715590692) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 8633850929201975492632) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 1035951066443415604) (lf 4228259887) (lf 4228259887)) (node (lf 12765570287405265141786) (lf 8559964864919107715080) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 999913478834339920) (lf 3277083) (lf 3277083))) (node (node (lf 2214797335) (lf 837755296490618908) (lf 2214797335) (lf 2214797335)) (node (lf 855786745484361882) (lf 963872580610555962) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61029942616135) (lf 8781316788803793485836) (lf 61029942616135) (lf 61029942616135)) (lf 3490139)) (node (node (lf 2080595991) (lf 8264979109117012951084) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 1117015860944044096) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962059) (lf 855785094336987158) (lf 131407411962059) (lf 131407411962059)) (lf 918820090991050763))) (node (node (node (lf 1122313) (lf 1080976068271767563) (lf 1122313) (lf 1122313)) (node (lf 7046832165) (lf 119852807749684) (lf 7046832165) (lf 7046832165)) (node (lf 14295908500) (lf 9150593984532266614870) (lf 14295908500) (lf 14295908500)) (node (lf 16712130745) (lf 8781505954281794551846) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812127763) (lf 1080947480969248792) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 1117024657037197364) (lf 16040452263) (lf 16040452263)) (node (lf 69825364451359) (lf 6494001586253917896712) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244331) (lf 8191291226307494019142) (lf 3244331) (lf 3244331))) (node (node (lf 6789122479188201341064) (lf 9150422815860589019164) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576148527) (lf 1080966173606936634) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608413863) (lf 828755799320117260) (lf 128108608413863) (lf 128108608413863)) (lf 3359079)) (node (node (lf 1318945) (lf 954857684640268332) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 963882476215304264) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076833839) (lf 7674611231267590848538) (lf 61030076833839) (lf 61030076833839)) (lf 4295393291))) (node (node (node (lf 81000834017446539126980612) (lf 1080981565829988363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 136347495497780) (lf 129205167038635) (lf 129205167038635)) (node (lf 1108007568553951382) (lf 9150621013826612281444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 8781559999676346351658) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 1026904284635594776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131953275027628) (lf 117653516058678) (lf 131953275027628) (lf 131953275027628)) (node (lf 53332689952801) (lf 891813890416492552) (lf 53332689952801) (lf 53332689952801)) (lf 3309887)) (node (node (lf 120409073885339) (lf 8855355975473992138780) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 1035940071326974016) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 7305586274501646270484) (lf 57731273498697) (lf 57731273498697)) (lf 3457393)) (node (node (lf 123705863938193) (lf 8043744281021662281772) (lf 123705863938193) (lf 123705863938193)) (node (lf 114362968260748) (lf 117656200593480) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856913457) (lf 7305658338692754096160) (lf 62129856913457) (lf 62129856913457)) (lf 4295409675)))) (node (node (node (node (lf 548871) (lf 112155286831115) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 4295409716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 101553901350691461298487312) (lf 131949851967560) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811091) (lf 8781397866791225835556) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 702645109048705048) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 1053959967663112244) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120967241) (lf 7674512142180183867400) (lf 8120967241) (lf 8120967241)) (node (lf 3178773) (lf 891817192172601406) (lf 3178773) (lf 3178773))) (node (node (lf 118208171548823) (lf 8412679151501408124952) (lf 118208171548823) (lf 118208171548823)) (node (lf 16644513944) (lf 1117010363385823286) (lf 16644513944) (lf 16644513944)) (node (lf 15772442787) (lf 5903624713299868942348) (lf 15772442787) (lf 15772442787)) (lf 3260753)) (node (node (lf 86322065875085) (lf 1116987273641361452) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 117656200593472) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 7674701299961603538964) (lf 136905372803301) (lf 136905372803301)) (lf 3473791))) (node (node (node (lf 1409359877) (lf 116557292929096) (lf 1409359877) (lf 1409359877)) (node (lf 95668720124038) (lf 963872580610506804) (lf 95668720124038) (lf 95668720124038)) (node (lf 14430150867) (lf 1008922873220038740) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 7010555472807673069606) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 83566508015640) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 123153758814260) (lf 7449468971) (lf 7449468971)) (node (lf 120410684874907) (lf 6125039683181291503624) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 1071984267011932264) (lf 3211553) (lf 3211553))) (node (node (lf 1677893641) (lf 954848888547082268) (lf 1677893641) (lf 1677893641)) (node (lf 483357) (lf 1035930175722225722) (lf 483357) (lf 483357)) (node (lf 108203214782563847118798918) (lf 7010456379322219577356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277151)) (node (node (lf 6375596055) (lf 918828887084367916) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 1117018059967332416) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857656139978) (lf 7305766419586253045782) (lf 130857656139978) (lf 130857656139978)) (lf 1116978478555529244))) (node (node (node (lf 79791760533807327459983364) (lf 1026937269984591883) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333122667527847944) (lf 128649974513716) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 6376054807) (lf 9150593986731289870426) (lf 6376054807) (lf 6376054807)) (node (lf 69826438225983) (lf 8560181054193896308774) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 83567179120664) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 102259413696566) (lf 35737416622125) (lf 35737416622125)) (node (lf 123710025195735) (lf 7674593206973476683784) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244337) (lf 8781650087062056714310) (lf 3244337) (lf 3244337))) (node (node (lf 828750302635278472) (lf 963856087936139292) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015844126878) (lf 117653516124224) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805726941351) (lf 936849886958714892) (lf 135805726941351) (lf 135805726941351)) (lf 3359083)) (node (node (lf 53330676293657) (lf 1035922479140896812) (lf 53330676293657) (lf 53330676293657)) (node (lf 128657491853515) (lf 963886874261880904) (lf 128657491853515) (lf 128657491853515)) (node (lf 110621361578709332299202606) (lf 855785094605422618) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 117656804573236))) (node (node (node (lf 112711552868493) (lf 1008926169741606923) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167022243) (lf 1035940071326974004) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510272597) (lf 9150666050922397696102) (lf 6510272597) (lf 6510272597)) (node (lf 3211529) (lf 891813893100847152) (lf 3211529) (lf 3211529))) (node (node (lf 117108257235091) (lf 83571339952152) (lf 117108257235091) (lf 117108257235091)) (node (lf 131953275011216) (lf 126450682822710) (lf 131953275011216) (lf 131953275011216)) (node (lf 123710025113761) (lf 1044936277747367944) (lf 123710025113761) (lf 123710025113761)) (lf 3162439)) (node (node (lf 837756402579759250) (lf 954848891365916700) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1728707) (lf 963886874261880896) (lf 1728707) (lf 1728707)) (node (lf 7584161895) (lf 7305631310497920057364) (lf 7584161895) (lf 7584161895)) (lf 3391859)) (node (node (lf 1008894837821505688) (lf 8412697176895033917484) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7449747535) (lf 1035951066443415624) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792662138928) (lf 8560081971703559094304) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 117656804573238)))) (node (node (node (node (lf 286739) (lf 117653516058635) (lf 286739) (lf 286739)) (node (lf 6778429477) (lf 117653515976756) (lf 6778429477) (lf 6778429477)) (node (lf 123709085556881) (lf 8855446073854818779212) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 7674638258362913259556) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 9150287705672744402968) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 1008926169741606964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12691792315561036808216) (lf 5903633718300100444168) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3211543) (lf 1044939579503476798) (lf 3211543) (lf 3211543))) (node (node (lf 963853893275631750) (lf 9150593950447406153752) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276715) (lf 123153758814262) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603338648727339044) (lf 6493920523659648335884) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490133)) (node (node (lf 87971467575436) (lf 94562832269356) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821735768226848774) (lf 1053962166686400576) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355549880550) (lf 8191291198819703324692) (lf 136355549880550) (lf 136355549880550)) (lf 954846692946640920))) (node (node (node (lf 73735) (lf 123151745351691) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 1035930175722176564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 1035944470984310868) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 891813892429758502) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940553) (lf 918817891967991832) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 1117018059967332404) (lf 11879702699) (lf 11879702699)) (node (lf 120410617757850) (lf 8560009900915381501960) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 8781541996272953114686) (lf 3227943) (lf 3227943))) (node (node (lf 101715094462613) (lf 1026906483658752028) (lf 101715094462613) (lf 101715094462613)) (node (lf 434221) (lf 102263037624378) (lf 434221) (lf 434221)) (node (lf 131407277777123) (lf 8191048000041778364428) (lf 131407277777123) (lf 131407277777123)) (lf 3408225)) (node (node (lf 12819112095) (lf 1008900880973955116) (lf 12819112095) (lf 12819112095)) (node (lf 7047028745) (lf 1117019159478976576) (lf 7047028745) (lf 7047028745)) (node (lf 1957999) (lf 8191246163922941165590) (lf 1957999) (lf 1957999)) (lf 94567060275244))) (node (node (node (lf 10201669766) (lf 116556688949259) (lf 10201669766) (lf 10201669766)) (node (lf 90068884478223274941366282) (lf 112155286896692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 122609976631447) (lf 8855464099248444571744) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884026638398) (lf 8560226090190170095654) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12013756563) (lf 8486340027006813945880) (lf 12013756563) (lf 12013756563)) (node (lf 7583703085) (lf 1008908577555300406) (lf 7583703085) (lf 7583703085)) (node (lf 123160269373654) (lf 7305676339897124077576) (lf 123160269373654) (lf 123160269373654)) (node (lf 3424565) (lf 8781695128555888640080) (lf 3424565) (lf 3424565))) (node (node (lf 85231410240267290920763402) (lf 1035913683047809052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819218590) (lf 126450682888256) (lf 12819218590) (lf 12819218590)) (node (lf 9076870068535266394278) (lf 8191246158425383026700) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506539)) (node (node (lf 87046201075363972919820304) (lf 8265060173910305767468) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388921869) (lf 1053958868151468104) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 7674701303260138422298) (lf 131407411994799) (lf 131407411994799)) (lf 125351036878859))) (node (node (node (lf 112161729937549) (lf 119855223881739) (lf 112161729937549) (lf 112161729937549)) (node (lf 1053944578930204834) (lf 963886874261880884) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6510272585) (lf 1117021358905032810) (lf 6510272585) (lf 6510272585)) (node (lf 3178765) (lf 1044936280431722544) (lf 3178765) (lf 3178765))) (node (node (lf 954848893111279762) (lf 1008889885857742872) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550824083) (lf 123151745351734) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 8560145008904202862600) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 1286173) (lf 837764092583641132) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1035944469373550656) (lf 15235342531) (lf 15235342531)) (node (lf 62129454227529) (lf 828753600833699860) (lf 62129454227529) (lf 62129454227529)) (lf 3408249)) (node (node (lf 1335331) (lf 8486511174787770613804) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 123153758814280) (lf 6375989319) (lf 6375989319)) (node (lf 132507192074449) (lf 1044936279357980704) (lf 132507192074449) (lf 132507192074449)) (lf 131948911968267)))) (node (node (node (node (lf 1204359) (lf 125351036977163) (lf 1204359) (lf 1204359)) (node (lf 15302172834) (lf 128649974431796) (lf 15302172834) (lf 15302172834)) (node (lf 123159329734800) (lf 1080976069211586636) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859763) (lf 936849888569327652) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 774702703623634968) (lf 2214731785) (lf 2214731785)) (node (lf 96768634421388) (lf 1080983764853276724) (lf 96768634421388) (lf 96768634421388)) (node (lf 1558297154224275530) (lf 828744803935240200) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 1044943977549987910) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768341) (lf 774704901304713244) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155454634) (lf 136347898544182) (lf 104466155454634) (lf 104466155454634)) (node (lf 15369789605) (lf 7453151215494289850380) (lf 15369789605) (lf 15369789605)) (lf 3359067)) (node (node (lf 2214846491) (lf 1053936877918666796) (lf 2214846491) (lf 2214846491)) (node (lf 126457193447558) (lf 1026943867054456896) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630363545429098570) (lf 8560009908611962896406) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85770967089180))) (node (node (node (lf 1122439) (lf 9060728904) (lf 1122439) (lf 1122439)) (node (lf 3288653833) (lf 4832362548) (lf 3288653833) (lf 3288653833)) (node (lf 14698569875) (lf 9150566962934502342742) (lf 14698569875) (lf 14698569875)) (node (lf 136356019618006) (lf 1044936279760633894) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 7674638256168252833928) (lf 1008889885857579032) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 126452293746740) (lf 11745452199) (lf 11745452199)) (node (lf 69825498701915) (lf 7305649318299359805448) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424553) (lf 8560289153779092930622) (lf 3424553) (lf 3424553))) (node (node (lf 88520954912905) (lf 1116978477548339228) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356244535) (lf 963872583295090746) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777095) (lf 828752500785184780) (lf 131407277777095) (lf 131407277777095)) (lf 3391845)) (node (node (lf 14966579355) (lf 1080958476085624876) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 128651317035072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856897071) (lf 6272613645666841002010) (lf 62129856897071) (lf 62129856897071)) (lf 1080958477629521964))) (node (node (node (lf 614411) (lf 1026938369496236043) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 125351037042740) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804653068439) (lf 9150639026026098540640) (lf 135804653068439) (lf 135804653068439)) (node (lf 16644964576) (lf 8781695105466144456742) (lf 16644964576) (lf 16644964576))) (node (node (lf 29139004497941) (lf 954846689523925016) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491191824) (lf 1116994970222805046) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610177982622) (lf 7674638242969750470664) (lf 122610177982622) (lf 122610177982622)) (lf 3408183)) (node (node (lf 102815008792731) (lf 85770363207708) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356162593) (lf 8456306752) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 8560289126291302236172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703)) (node (node (lf 123705863954589) (lf 8265096202707324796972) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027432139) (lf 1008923970718318664) (lf 14027432139) (lf 14027432139)) (node (lf 131957436235950) (lf 8781587012478017601562) (lf 131957436235950) (lf 131957436235950)) (lf 136347495333899))) (node (node (node (lf 385035) (lf 1053965465221333003) (lf 385035) (lf 385035)) (node (lf 3288703019) (lf 1035944469373550644) (lf 3288703019) (lf 3288703019)) (node (lf 5839069209) (lf 7305541231908302716936) (lf 5839069209) (lf 5839069209)) (node (lf 3293453) (lf 8560145030894435418160) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 7896125281440327368728) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 131948912115766) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 8560181037701221892104) (lf 15504023779) (lf 15504023779)) (lf 3342667)) (node (node (lf 15944730714125) (lf 954857684640104492) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609411) (lf 116556688949312) (lf 15369609411) (lf 15369609411)) (node (lf 7047258185) (lf 828759098391920660) (lf 7047258185) (lf 7047258185)) (lf 3539321)) (node (node (lf 11476967587) (lf 1026915281496997932) (lf 11476967587) (lf 11476967587)) (node (lf 62127843434573) (lf 1053968763756265544) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 8560181050895361425440) (lf 132507191877809) (lf 132507191877809)) (lf 102263641669690))))) (node (node (node (node (node (lf 286725) (lf 1080966172666970123) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 1080958477025542188) (lf 15235080355) (lf 15235080355)) (node (lf 62128917192777) (lf 1117021358502264904) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367650955440) (lf 828753601907441700) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1302673) (lf 128651317035019) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 981902372551442484) (lf 3288703013) (lf 3288703013)) (node (lf 8120868937) (lf 6493920521460625080328) (lf 8120868937) (lf 8120868937)) (node (lf 3260687) (lf 8191291214212866113584) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279848181766) (lf 9150539907251877609496) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 2031801) (lf 1117009263874179126) (lf 2031801) (lf 2031801)) (node (lf 15504007363) (lf 8781695088973470040072) (lf 15504007363) (lf 15504007363)) (lf 3178833)) (node (node (lf 1946329101) (lf 1035922479140732972) (lf 1946329101) (lf 1946329101)) (node (lf 15302557890) (lf 1053959967663112256) (lf 15302557890) (lf 15302557890)) (node (lf 132506789404901) (lf 936849887495585812) (lf 132506789404901) (lf 132506789404901)) (lf 3383707))) (node (node (node (lf 1597603) (lf 136348502523968) (lf 1597603) (lf 1597603)) (node (lf 6912663591) (lf 102259413696564) (lf 6912663591) (lf 6912663591)) (node (lf 5839167571) (lf 9150548947436481200212) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 8781695104366632828964) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 8855211858086892765208) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 1053965465221333044) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066955) (lf 7305604282303086018568) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 1044949475108126800) (lf 3293467) (lf 3293467))) (node (node (lf 1677910025) (lf 85766202359836) (lf 1677910025) (lf 1677910025)) (node (lf 532539) (lf 981886979388473402) (lf 532539) (lf 532539)) (node (lf 61029942616103) (lf 5682272791614206427148) (lf 61029942616103) (lf 61029942616103)) (lf 3162463)) (node (node (lf 4228112411) (lf 9150422824656682041388) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 123153758814272) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 909828289865531414) (lf 131407411962027) (lf 131407411962027)) (lf 954848891969896476))) (node (node (node (lf 1140924421) (lf 112158642372619) (lf 1140924421) (lf 1140924421)) (node (lf 7046733833) (lf 123151745286196) (lf 7046733833) (lf 7046733833)) (node (lf 1761367) (lf 1008923972731666518) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 7453376409769309945894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 1116976278525083672) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 131949851967540) (lf 16040583343) (lf 16040583343)) (node (lf 105784551419033653416149022) (lf 828753600028393480) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 8560226107782356140102) (lf 3260715) (lf 3260715))) (node (node (lf 720660063086346376) (lf 85766739329052) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705591) (lf 1116994970625966138) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143526599) (lf 7453250294686092181516) (lf 131407143526599) (lf 131407143526599)) (lf 3408231)) (node (node (lf 35736342732825) (lf 963864884029227052) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314768067) (lf 1008918473160097864) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324303) (lf 8191120065332397817882) (lf 69826438324303) (lf 69826438324303)) (lf 9060286516))) (node (node (node (lf 81000834017453136398098442) (lf 1117010364392734806) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816082649251) (lf 8456306740) (lf 102816082649251) (lf 102816082649251)) (node (lf 1108003719927611542) (lf 9150639028225121796196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3449251) (lf 8191291210914331230250) (lf 3449251) (lf 3449251))) (node (node (lf 83418980732527781374738436) (lf 1053925882802470936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961229026328720) (lf 119852807749686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510223393) (lf 909828288926007304) (lf 6510223393) (lf 6510223393)) (lf 3350935)) (node (node (lf 120407194820755) (lf 8486457122796149047324) (lf 120407194820755) (lf 120407194820755)) (node (lf 6644359235) (lf 1080976068271767616) (lf 6644359235) (lf 6644359235)) (node (lf 7047274597) (lf 7305604288900155785236) (lf 7047274597) (lf 7047274597)) (lf 3482023)) (node (node (lf 123705863905425) (lf 8634040091381441675308) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436465227) (lf 1008926169741606984) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 8560036935707285307424) (lf 62129856716849) (lf 62129856716849)) (lf 9060286518)))) (node (node (node (node (lf 155659) (lf 116557292929088) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 4832280628) (lf 1351717) (lf 1351717)) (node (lf 101553901350691461298454544) (lf 136347898544200) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 828755800930730020) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 8264843990133075312664) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 1080981565829988404) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510157849) (lf 8191020976244990836744) (lf 6510157849) (lf 6510157849)) (node (lf 3195157) (lf 909831590682116158) (lf 3195157) (lf 3195157))) (node (node (lf 118208171532435) (lf 9150548914451132366872) (lf 118208171532435) (lf 118208171532435)) (node (lf 16644513944) (lf 117656200593462) (lf 16644513944) (lf 16644513944)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 88521223348365) (lf 94566456131628) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687899719) (lf 1008926169741606976) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664621465828) (lf 7674737328758622568468) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 117656804573256) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 981886979388424244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 8855464092651374805076) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 7305703377987562766374) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 837753097467363352) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 1035953265466703924) (lf 4228243495) (lf 4228243495)) (node (lf 122060489244874) (lf 828750301493461000) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244321) (lf 7674737351848366751806) (lf 3244321) (lf 3244321))) (node (node (lf 2214797321) (lf 963856087936040988) (lf 2214797321) (lf 2214797321)) (node (lf 532533) (lf 1053944574500143162) (lf 532533) (lf 532533)) (node (lf 108203214782563847118798886) (lf 7305604284502109274124) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163)) (node (node (lf 6375858207) (lf 954857684640202796) (lf 6375858207) (lf 6375858207)) (node (lf 7047094345) (lf 125352782102592) (lf 7047094345) (lf 7047094345)) (node (lf 130857656139946) (lf 7674701301061115166742) (lf 130857656139946) (lf 130857656139946)) (lf 94561490010123))) (node (node (node (lf 83572548509830) (lf 1035944471588290644) (lf 83572548509830) (lf 83572548509830)) (node (lf 1333122667527831560) (lf 131948912050228) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5839052823) (lf 1008926171754922074) (lf 5839052823) (lf 5839052823)) (node (lf 1720444884563640414) (lf 8560199068592405823526) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403111059) (lf 1008889885857595416) (lf 10403111059) (lf 10403111059)) (node (lf 4362477615) (lf 954865381221548086) (lf 4362477615) (lf 4362477615)) (node (lf 123710025195679) (lf 8560036922513145774088) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 8191291228506517274698) (lf 3309873) (lf 3309873))) (node (node (lf 828750302635262088) (lf 981870486714056732) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819316910) (lf 119852807815232) (lf 12819316910) (lf 12819316910)) (node (lf 131407143297191) (lf 1044936278015803404) (lf 131407143297191) (lf 131407143297191)) (lf 3391851)) (node (node (lf 87045020344130017658339344) (lf 1116987273641525292) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1053962173263995074) (lf 1008922871206674504) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 110621361574202983892762670) (lf 936849887898239002) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 117653515960331))) (node (node (node (lf 112711552966797) (lf 1026940568519524363) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654370) (lf 1080976068271767604) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5839167561) (lf 1080990362862747750) (lf 5839167561) (lf 5839167561)) (node (lf 3227913) (lf 909828291610361904) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670547) (lf 918817891968155672) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 131948912050230) (lf 1466419) (lf 1466419)) (node (lf 15101321377) (lf 1071957875511640072) (lf 15101321377) (lf 15101321377)) (lf 3211591)) (node (node (lf 981871590655615122) (lf 8855446047466539712540) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1859779) (lf 981901273039798336) (lf 1859779) (lf 1859779)) (node (lf 8121032807) (lf 7674566191972782178324) (lf 8121032807) (lf 8121032807)) (lf 3424627)) (node (node (lf 1008894837821505680) (lf 8855419034664868462636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5302214727) (lf 1053965465221333064) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792661942320) (lf 855785095008075808) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 123154362794038)))) (node (node (node (node (lf 548883) (lf 119852807749643) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 123151745204276) (lf 125905692565667) (lf 125905692565667)) (node (lf 132505178579089) (lf 1008918475173527628) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 8560081973902582349860) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 702645113209454616) (lf 2214731789) (lf 2214731789)) (node (lf 96768634470564) (lf 1026940568519524404) (lf 96768634470564) (lf 96768634470564)) (node (lf 12691900407449651839000) (lf 6051207670890045292552) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3227927) (lf 909835988728627270) (lf 3227927) (lf 3227927))) (node (node (lf 963857191877664902) (lf 1008889887871205400) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015911276699) (lf 125352782102582) (lf 105015911276699) (lf 105015911276699)) (node (lf 195719848542244) (lf 828743704692031500) (lf 195719848542244) (lf 195719848542244)) (lf 3178841)) (node (node (lf 86321998758028) (lf 981879282806997036) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768159698950) (lf 1080983764853276736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880548) (lf 8560226080294565445652) (lf 136355549880548) (lf 136355549880548)) (lf 963853892201398296))) (node (node (node (lf 188423) (lf 126452897726536) (lf 188423) (lf 188423)) (node (lf 3288653861) (lf 1080966172666970164) (lf 3288653861) (lf 3288653861)) (node (lf 14430134467) (lf 9150639019429028773972) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 909828290939273254) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 954846689523826712) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 125352782102580) (lf 11879702695) (lf 11879702695)) (node (lf 999919527894007962) (lf 6125057697579801018376) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 7674755366246876266558) (lf 3260711) (lf 3260711))) (node (node (lf 88520954929289) (lf 1035913683047710748) (lf 88520954929289) (lf 88520954929289)) (node (lf 434205) (lf 1116994970222919738) (lf 434205) (lf 434205)) (node (lf 128108608643271) (lf 8781343810401557757964) (lf 128108608643271) (lf 128108608643271)) (lf 3490145)) (node (node (lf 14966595743) (lf 1026915279751872556) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 126452293746752) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 8560181045397803286550) (lf 62129856929895) (lf 62129856929895)) (lf 94562832187403))) (node (node (node (lf 106507) (lf 981902375571374166) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 116553870278708) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 118211661586583) (lf 8855473106447699329120) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040049) (lf 8781587019075087368230) (lf 2040049) (lf 2040049))) (node (node (lf 14161240211) (lf 837753102030815256) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 1026922976333217846) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008928926708973726) (lf 828759097586614280) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3473717) (lf 8781695136252470034526) (lf 3473717) (lf 3473717))) (node (node (lf 85232590831888008332066826) (lf 1053928081825726492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844126878) (lf 128649974579264) (lf 105015844126878) (lf 105015844126878)) (node (lf 8781695141208057757862) (lf 8560181039900245147660) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162479)) (node (node (lf 87046201075363972919787536) (lf 8855355984270085161004) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 182524299550794) (lf 1080980466318344264) (lf 182524299550794) (lf 182524299550794)) (node (lf 131957436268774) (lf 7674755346455666966554) (lf 131957436268774) (lf 131957436268774)) (lf 126450682724363))) (node (node (node (lf 112161730035853) (lf 1026943869403299936) (lf 112161730035853) (lf 112161730035853)) (node (lf 1053944579064422562) (lf 981901273039798324) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8120967255) (lf 1117024657439916144) (lf 8120967255) (lf 8120967255)) (node (lf 3195149) (lf 1071957878195994672) (lf 3195149) (lf 3195149))) (node (node (lf 116558434312338) (lf 1053925882802536472) (lf 116558434312338) (lf 116558434312338)) (node (lf 102266595197074) (lf 125351037042742) (lf 102266595197074) (lf 102266595197074)) (node (lf 6913040483) (lf 7453376393276635529224) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 18143888236565) (lf 94562295382060) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1053958868151468096) (lf 14161633475) (lf 14161633475)) (node (lf 7584161893) (lf 7305658332095684329492) (lf 7584161893) (lf 7584161893)) (lf 3424633)) (node (node (lf 2885984291) (lf 8855446056262632734764) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 1035953265466703944) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074417) (lf 7674701306558673305632) (lf 132507192074417) (lf 132507192074417)) (lf 9060728886)))) (node (node (node (node (lf 1335431) (lf 126452897726528) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 131948911968308) (lf 125355869642914) (lf 125355869642914)) (node (lf 131955422757008) (lf 1117004866230616140) (lf 131955422757008) (lf 131955422757008)) (node (lf 1728691) (lf 1044936279626416164) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 7822194189957278826520) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 1117012562409111604) (lf 1433647) (lf 1433647)) (node (lf 1558297154224275482) (lf 7305586267904576503816) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 1071965575314260038) (lf 3162395) (lf 3162395))) (node (node (lf 13745439023113) (lf 774704902110019612) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155454618) (lf 102259413745722) (lf 104466155454618) (lf 104466155454618)) (node (lf 15638241445) (lf 7674512144379207122956) (lf 15638241445) (lf 15638241445)) (lf 3391835)) (node (node (lf 2214846487) (lf 1116987273641377836) (lf 2214846487) (lf 2214846487)) (node (lf 126458200121478) (lf 1035951066443415616) (lf 126458200121478) (lf 126458200121478)) (node (lf 1630363545429098538) (lf 828753600967917590) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85765396856843))) (node (node (node (lf 1237127) (lf 8456306699) (lf 1237127) (lf 1237127)) (node (lf 7046832167) (lf 112155286831156) (lf 7046832167) (lf 7046832167)) (node (lf 1744981) (lf 8412724221582542372950) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1071957877524906022) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1026904284635496472) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 1080992560946430004) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701911) (lf 7674584199774221926408) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457321) (lf 8781695118660283990078) (lf 3457321) (lf 3457321))) (node (node (lf 101715631349909) (lf 85770363109404) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823350956091) (lf 1008908579568877626) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407277777063) (lf 828753600296828940) (lf 131407277777063) (lf 131407277777063)) (lf 3424613)) (node (node (lf 12819095703) (lf 1116987273641459756) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385788735498) (lf 1117024657037197376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574799) (lf 7305631313796454940698) (lf 69826572574799) (lf 69826572574799)) (lf 102263641554996))) (node (node (node (lf 1155085) (lf 1035945571099918422) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 126450682888244) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804116066455) (lf 1053965466563592288) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 828759099868315690) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 963853888912883736) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849709) (lf 4832362550) (lf 132503030849709) (lf 132503030849709)) (node (lf 1843297) (lf 8191147077034557440008) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 120407194837147) (lf 1008892084880998428) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362477601) (lf 954875276826345536) (lf 4362477601) (lf 4362477601)) (node (lf 1908841) (lf 8781695091172493295628) (lf 1908841) (lf 1908841)) (lf 3375473)) (node (node (lf 123705863954585) (lf 8634031084182186917932) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724082829) (lf 1053959967663112264) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 6125057710773940551712) (lf 131407344877742) (lf 131407344877742)) (lf 8456142859))) (node (node (node (lf 385055) (lf 1080987063388209163) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 1053958868151468084) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120885273) (lf 7674476113383164837896) (lf 8120885273) (lf 8120885273)) (node (lf 3326221) (lf 7674737344151785357360) (lf 3326221) (lf 3326221))) (node (node (lf 47832447000599) (lf 7896161310237346398232) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578662) (lf 136347495497782) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772459235) (lf 7674755336560062316552) (lf 15772459235) (lf 15772459235)) (lf 3375437)) (node (node (lf 1946378253) (lf 963864884029063212) (lf 1946378253) (lf 1946378253)) (node (lf 15369674947) (lf 981902372551442496) (lf 15369674947) (lf 15369674947)) (node (lf 66528037642313) (lf 7305703368091958116372) (lf 66528037642313) (lf 66528037642313)) (lf 3187075)) (node (node (lf 12013838499) (lf 8855473077860397006892) (lf 12013838499) (lf 12013838499)) (node (lf 53331750395977) (lf 1080990361923141704) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175145169) (lf 8191291205416773091360) (lf 16175145169) (lf 16175145169)) (lf 918836583665713163))))))
set_option maxRecDepth 524288 in
private def p33974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7e3bc86de8d7b1de435e473f8ef21cfa380c7830e011c663b887188d231dc434847398efe3f5a37cc77f0ead1bae3bf86f88dd31bac37447378e721cda392c7390e491c5639c87148e0b1ce4382474d8ece1d4a3a5c7670e951c0e3b387028e831d9c3a046138f0e184a3a2c7870e991cc63c387448dcf1b9c3ae472f8dce1cc2387c6e70e1d1cb6397875a8e371d6439646b18eb21c6a330c7590d61006e3c0801a8c271dac309401b8cc2006a80ec313034e0aac1a54f85818a00dc7c2501b81523e0a116c041045908c60208230845f01041174233808208ca088c03f0221045e01f8116823300fc08c4115807e0452089c03f02250e7e021839e9eff04d47bf501986e23c9211ac0410469405e1638090a02b00fc0d9813902211ade0d9803f02621ada809c12f03a140462858028a01f0f8c20f500d82360c121d0c04307411b8e34b86e2a017136426d9009886a12d2372c72f0dc93e7671b82fd1b4d1bf625f89e48d3f1b9c37e46818efe1a7a32fc0a300ba3e74273865f0d01401e0128388a00b06f47fc5003842a3bca800c1b301213ffe01383889ffb07ec10e46c38d8609627fdc2c10bbd1a1e2b58f4e81071a1c0414f9d87ce3e727fcc0bb01213e567ca80649f4b00fc7d2404f8266013a7fbc5e708153fd61ae81ce9fe7016c7cf4ff18dda19aa7f7cfb703ad3f6e1b28fda9fdb02ec7f546fb8f021bea7f5c2b501213e3617080908de3020c7c681028d0b020c34086850efe1dc433586f1009a00241c84fe9815a3f9e02082b701213e867d081d69fcb069c02c80c505fa3e7a7f1c02b00c93f8601a83a707253f7e383840a8d171a2c0414fdd806a048c0814fdb8b360efa783c4e51e0d3f66337870a9faf1a04041476d8f061db43094fd58c060baa7e9c3e300e53f461f1841c9f9f13942074fcd8bc20baa7e5c60305cd3dee0418f7b03ad3f2634b86a28d931cbc3644fc7843a3f160fe82989eff031c7bf46f78dce1bda7cacf9501053f0e0fe82188d071a0c0414f818626020c7c081549e0f020c2078f070d013f0601a809500c201347dfc66f0cf1094e18982529f7b10ac25d849e9ed301047b44fbb80b6094a7dcc329065e2cba7dbc6970d5d3ed638786e70cfd19f6364872f0cf93ece056829305c53ec6056829300e11996332870e845b0adc11646bf8ece1afa7d7c0870116013a7b4c2b71ed13eb631286409f571e2438fc7830e3d1dde3bc87768d131a2404147118f061c427d4c62f097e194a7d3c1bb06ad3d9e2b18ef28f0b1e1c3c28f669f4b02c409b804e9eff00fc0df81108d87020c7bf86c28d831dfc3604fa383f214ac11446b58ee21ad27d0c6af0cdf1dc43374f9f806e020c7c681089f3b029c04146778f0219da7cdcee70e753e662898f778c263ddc39d4f978f021b0a7cac6810efe19d27c9c5b913fd199604186650d153e4634280829f1f1dc437846638cc6020a367c6cf01051a5e3b886969f1b1a5c3b886848d9f1a1c79881008cc71a2416e86630d9d1a4e3bf86929ee3020c7b8866a9f170b0c7c4c04104591a963ac86a49f0f085461f4f85834a04027c1c03d009d1a863c086a08ddb1dfc3764f818d423dfe3c086828cbf197c7bec6ab03a13dee7b886aa8d6f031c08846998d321d6435b4f798d5a1a3e3c0868e9eef1e1c3b546b98cc61ae27bac7890e9f1e0c3a74f73819e05ca7b8c77f0d013dbe0438f6d81120d5a7b5c04105863da60fd822c80ab00f402a47658f1a17b4334c6690ec93ba6013821886a31894774434f86a2023c1a74207840a081c3104f678c4a194a7b2c2010051086e0fe821a9ec718c432946db8f0e1b6a7b0c1e101e2064a7afc42d1ebb03c42224985865e2612369c7850f0e1b4a7adc2f1044e0bfa3b7c76f0c251c4e3bc87129eb3035c06a86208e3b1e1c38e4f57816e0b8a333c6670dbe0c027aac31f06420bcc13846d58ef21b527a9c20b058209c27a8c2bd04e13d3e32785eb1e9b1e143c3875e9e9700941c14f4983fe07f41914f47863e0c8c0fe8f45857e09c27a1c45b08a603627a0c03d1e7f02cc0274f3d819603ca79dc37107913ce61b883d09e6f0e7468183a919f13cd6011821c9e67196c2cb439d875e0e8c67e439b80860e7431d839a80a300f4058813d00a13cc63ac86989e5f010c1ce8f2d8a6e15043104f2b8382117408c4f29836e1362100c1ff04021882231c63b08c63c9e021839c9e4b010c1cd4f238c721352790c13703d13c7e0db84d69e3b18dc3254f1b87ce103278cc02501f13c5e05881b3026e07aa78ac0b1007a050c02747278efe1c9a07ac131018e03d20f9c085011607ba0f6c1f3010e07b2789c2eb1e23023c0f74f0f8b2e164431b862080a700f405980529e1b00f40294f0b816e0ba2784c0b705d53c1e3bf87069e0b0aec2ee446988d2185c2314f0388463c0604384d89dff1194231863b1df93bde1b58ef69dfb010c1b4839c9df700f405a80529df300f405a80509def0f741e44ef5858209ca779c6410a263bc63ba873d8f061cf2777c3b909453bb606680d703253bae31285590aba157c2da8ee98c8219443b98ee78f0e1e12772c0d702dd3b8e30d86170ab2154c162822c9dc310c421980289dbf0b5c2f8423584060af411a4edd897610ac24e4edb9db611dc23d8b509db72d342468b809db32e2c5d2847516b5) (ReplayFast.packedGroup 6 0x12728c6c06f0531462e16485eca31338a471b859b1c7d461e39f8762a30b089c71e51839cc2353c13f8e74a3030a246a2517f880217aa6d4c0ff1b5145f62fa8422a2f70bdc31051799dce19428bbc5b50ca13bce2bd8ef2a2eb1d0436b5173868e0d428b8c4f90a2545be2c08640a2db0ee42ce516b8aee144a8b4c3b90939459e1dc85a2a2cb10bc25a45358a6a1882333c6670f15458e25e849e9f7f00ac0268fbf0eb534ce0c081771a6545863a9878aa2bf08241058620a2bb18841058322a2b7016c1508688a2b307ec117515789b645560438420a2a70db42168382a2a302ec210514f8a560e528a6c0c50de1452e87083d0a29301741f88738a28f092471e5145824e041a8a1c4e109954506056828f00e944fe0dd831902d944f63168650a27702dc82b5139816e06dc0485137856a0a3489ac1fd04dd1e163c28772a26713e477951318ae61464778cef10c81447601f911ca25f10d485a512d89f2145a88fd11f061944ae2f691298cd21dea88fc1b5223d449e1b283ef075644968448390a247049c68451219f56127a88fc65903e1447602184689b7336dc6dc85271b41446e01583d500c544661d38394a22f126c1dd51158a9e08ba889c1a5018a0552888c2bf0121443e18b834ea21b03040628d0aa2170ae4048510981aa05ca882c2f505e64412378c0370de1441e060817d1f9306940aa8fc902054416021910386d200a2880c0890bb543fe0368298a1fb0a840fb827b04a943ee1fb8525072543e60dc80cf023143de2cf90f58676094418e50f38e4a1e3c391874d0b721674304864e85db02b403a42e585da022417250ef80de0662876d0ed0b0215dc55a50ed958a15ec55950eba1de43b4194832721d543b687690ef064e0ca431c8a430c2e11142368a40a1e301cc14c50efa1da18e430b90ef065e28b432c8a31088a11b451550efa1da43c431c8b250c2e11142368b22a1db18e487690ef066e0cbc4a18b2501e22c8c23690f18cb22ca2877d0ed0c7228b45128333124a03c4515846d0cb228c2876c329065a0c9c31c8927148603c4520846d21d7196452350e9844e38ca873c4f70a25439629787310e753e6627b8f988e6f1cdc3c750e3865e2cb2870c4350961437e064816ca1bb16e432850db857e0d5286cc0af0841435e1b88f26a1ab1444869c73f0ea143460578074a19f0f84866c36b0705432e2178444a1930f1483b44a589821292863c06f218b05940cb50c38b6a193a85bd0b70b4143061b68382a17f10b422250bd84ca0c8a2d0c5b90b4142ee27f85aca1730f1425750b78e8a1bfa85ac165096142ce2818028a16312f425050af857e0d4a856c5030a0200a2855c42f095d3e3616f8f8ca15307940ee8090904309942d747d790420cbc3eb50a789fe1482852c2650639428e3818722a14307f4138509f80ba015c1ec509d80ba016c84d43d988060f6284dc4f90b45426621484a2a12f0afc18c8fa6a12b02ac048509386d60f42848c3b10099413e05c904ea11f06dc05c8090a11b0604030434b854a0d741a5508b8a0a16b2844cff10099421e21a84aea10b06e4067816ca10712a47725081811240b428285daa0ff178c29285caa08b018482281d0a0fb04d4088507b83560bf408050798a3e11141c45077886a13342575075829e0442839c0c9036206240b6507186d2116c7925011836607c27cec50d20210dd62a3854b0c410dce1ba83730c413e0602d82ab1f011b0e02d82ab06261b0a747cf9d1d1d41be278860505da01bc210506d8ea61c8424e506b85763eca834cf490439419e19a80e49fab02ec7ea506587d61ce2831c03f037e0242830c2b905c5417e7df8062a0bb031c09a80f2a0b306cc82c505b8382044282cc13903d1415e0da8090a0ab18141754f7d8d263df279fc03d02763cfa800c03f2001414e32d82eaa0a30ab47c8504f89da07ba826c2b903863fe280bc1c3202d412e2ee85db0a0a16ca824c4e70811411e0638118a08b19dc356504389fe16ca7ebc66f0d221a5c7eb804c8cfb00ac04a867ca0830504182503f804e087281ec4e703a140ee100821ca07312d426e503786d20e0a81ac02707093ede271844d03a23edc081503382061a4c346503188a20422817c7391ef93f7e39c8fdea05b0b1c2ee502b9e920862814c201043d409e0588f82a04b031c0885023858e0d4a810c7070811407e28f83869fcb1c7424e4fe38a3e08727f0c0af1fa53f7605783e300e93f6e1b483868cfb018433e82549faf039c237810286df0dbc1b686209f9f06a439c4fc18c920c1a7d1c2c706a93e5605c841c9e6f0ca40724f2b89e2108a789c0571f29118e231846484a7016c1294ed987d63f3a3c3c05d1fb51e0e1578fe48f0300ec7d1477f80ae3f023bcc55f1e6d1dc605b8f128edf3b6c76c476b80863fe23b3c19f1fb91d761f48fe08eb7015c7f1439d87620e723acc03f1e55013601a804c82ab01640aa406580ae019212ac05b04a9055e02c815682b301640ac439380760e4a030c05700c10ef602e83bc872300ec1c8439780760e5a1cac03b072908a601c8228821300dc0844103806e040a082c0370209041e01b8106820300dc08043bb80ba0eea031c05700c5019e02b80668eaf100c1eb425980b609621dfc05d077d095e02d8256809f00fc02747538ef21dba3a4c7790e91)) (q (ReplayFast.packedGroup 6 0x218c1fd801f1fc60f8c14e87bb0abe1924433881310d23b7c8948fac90bf36443d584b9223a010c020803f007a321c6458c81190a11441d48c910fda47b401e8041190a010c6458021082617d41c28c930b0e217a3f6c085084621642f0848d0fda219a647c04324320eac6475219808600f490c8c8aa42f138c659485f8a56217a908cc9f196211342718858a40700f422583a910b2138c65a517d89e2053482ad21d195d35de0218d77201f0eac1d88e989b23010c01e8d910fa61804740887b0ef233f2740c043007a0eac3bc83a31a053646046808520a921de431857f10cd1eae3d58d9110ed392e164823d1c11364604680430cb636441d58e4b09d63a041da8fd51d95392e02187d3076239fa6c8c3ab0086010411e8e4b09d620ba43bc7ab008600f400f88770ef236444178cfd1fc632f432d87d31b2708dc66d4d91808600f43bc8041003e0e8c6668d031fc632fc32d87d31aff08dc66e47858f0a3eb26bbc043007a359667283a319d121de3d584eb10ed337e021803d19c20ea466d4ca3824a067c0eb4877811a0214021803d003e33ec88e8ca307460ea46808d051fc6196c7ea8813083e218c66f83e305ae0a743dd47d3811a0214175455b8ab61f343e988808f57156c3e688810f561f4e243884a8f57156c3e6888110ee124c3cc80f10f560cdc3e9482f808601044178e4890f70ec41da8ec690ef21dc021803d191621ec647c3b11b1d21ee01e804310ee322c6c8803f1aca02146c98d7709da051c0938d7f0f2e11bc3ca90cb201e323c0218d6710f635b26bfc03d0086322c01f8d65024e13b40a38d6d004242fc2668383201e0f8c6b3887b832221ec68d4d7790ee364c01e8043191601046bb80850846180c11e8d7e9b2700f40218c8b076a364a43bc3ab10ed403e0458085003a05bc0cc8c8f8bfe403a43dc1790f2121de43b86590f9921de90b803d00823214647855b010a487c90d888122fa480c6488c8d0a5215e4211887b242221da8bec55b007a323c90b921f243645f490c521b807e00f490d8146a2fb00f40208c85008600fc8be8c930a5621ec31d855d0c36119a90fc03d0746323427587990926220290bc03d191e485c905803d007e320490d8c83243b04942278796a43713b490cc3a31919485e01e8c8f007e32042ad921719060e8c2278c8d09da216290bc03d007e07140a352158de63e3c7988f91001e040a2adc4df0ab5481e27e8520a3ef186c30a8466999f47dc667455ba40e1f342468481091e214c3cd80f10fb60cdc3d645578ab618542ab52078f9a1234240847510a642fc433501f8042407a8f1c043007a0e8c90383b119c936fe28f91e29a7348546df817d1a7148560c081771a5d481e1d89206a427022c04281f0a423161c31d91e8a41f1894327520d878a16b2903c3a30f9a010c01e848d0902123c273847510ce214c3cd8cb1027e42fa902c365077545360d2914ca407010c01e8c91074a322a8f5c7c706521ff23f6c8630b161fb23e6c7cd008600f490191eb07460ec43248ce4a407010c01e839d23d547b640982d910c538260218041007a332c427ce09048638ba419c639241120be0218041007a0e8c1d88cca8fdf1fbc2368481105d1fbe419846f10b11fae8f687eb24061fbc23a84810fda482442752038cae162490147eb8a46089c3f7847509021fb490487eaa3db47b432b9203803e0874046808505d6480c11c823d240a38528f6c58923d9480e042808d05d600f400f821d2406481465f5203807a08dc9028cdc8f271e4c9059209240d1f3690187cc8f271e649058793241212043ca52018116010c01f84db24021362905d20b241a2164247882ea41b11e423e8832a4171e643c984750f2d4826021803f085a119a903d2070912121441952079096123c41647ef8fde089c43d5205810a195c21147cd8f9a328c32b92049947010c01f803d1946113c67d47cd807e010c2348813065e1f32902c03f008611a404284231b763b141d5844f105d1fb642f82270fd9480e0458043007e136c26c8639240310d423351ff824a32728fed1fd024604a46b151fd9ad6047c6cd51fb84521a640844ecd810a17fc2114e5b9d9a396472585251cb53b368fc8ecb0a4e3b328fcc5290a563b5a40cc819065e1f4a8fbc23719c147d60b28192a3e70bf46fd51f1808601041d682411c91360e6c18c87048235ca8f7c23d047238428f6c7e7044e20da8f5c80b065e1f1a8f4c0430082479e27e8558a3cb010c01e8ce5047a39b28f1c01f043945f6042917ca3c319c437983a707220024026434b83420d2a8efc61b0c3e08328eec0d50196064a8edc54522b1476604485dea3af0f848eac36b0791474e2548172a3a3081c7c451cf893605628e6c1a5018a04228e5c037035a1a228e4c0ab031601c28e3c3790c41471604291c386d600a28e0c131022546fe1548228a37b034c22b811882e312640ba831102a605c465451bb835604228dcc0a91e1946de1978a36a36b46bc31051b3865e287a8d8c195033203240b951af8b4a46b61bc83caa3571d3439151a9808202428d3c775234b1cf428851a388620e128d0c4f90a21467e2bc8510a33706d4888460b897a466c306860b233b16747ba864ea33712f4879918ea333183428b51978e0a1d0a8cac5b9232713e486a859ca32303bc0cc518f897a) (ReplayFast.packedGroup 6 0xf40208c9907460ea46508ca519aa326c6df8237192d135e24c84d68f2b17442ab4791895605ba323c19f01461bc22adcfbb0d92456a0b8c1f3075607cc3d580db008200f41d1844f0f323a0466681710ab6216424681f307461e4443386470fd505c60f987ab0242113c0b88659007a036c01f879b10ce051c0f190bf0f5a214c07187da82e307cc1d1803d0f321eac090844f01b600fc243884902e242fc3ca814703c6203c19987a682e3036c045803f007a00743cb8857028e078c3d4816f02e232a48838c7f23ae33fc24d84ef1a011e663d5812103e6113c06d8cf90f3234a427681e3223a204c19987a89a530214211855b10b2123432b88668ab7010c01f8469217e12e42ad4799808600fc3cb8469097213b43cc4cf98242113c06d8043007e00f40a3879708d212e427587998f321f34246879a98f70a3c17347918f561e4409081f3007e00f41d58c9c8f2335dc01e87910082331c0428c7b084617fc3028ced047e335a63dcd4107a61eac01e879119ee31ec018803f193a03046948caf19f2067c3f784470cf21a5c0814d298f2207cc3d580db007e00f4276814b223a34a26a0c79103e61eac06d8085007e00f4010841d070642fc67c84ed029634a6675844b0f2d33e601e803f0f2232740f987ab01b6051482a4cf7810a337e1f18881083933560468fd4909706b43f6c45102051e461d581f38f2207cc02187ed10960ed47418043008238bc11c8dbf1c25212e3c881f30086010442583b5192708f47264c8b87ba3bdc643d0cb0705212e3f68dbf190d1fb642f804310f60214278860508451e460f980430f221fb46f583b510be37f23f6c1f30f220104021823d1bc91e460f98043007e1e446498c8b0fda067c1d88db28fdb07cc02180410fda07cc3d58129013a00b40218041007e0ecc42581d10d5e1a446438cdf047a368466a8e4c99bf010c01f8e831b46335680f80c1194f10fc0734c8b9916329a425c4df1095329e3c881f30086217c8f88ec6993f0cbc0e74c938f2207cc3d58043008205d40c08c8b1c92354c6498fb104723892649c04300821fb63f68e4899170ec40f947918f22067c01f8043034636d40f984eb007e010c0208da1010a108c2ff82411b6d1e460f980850f22108c64580430bfe1814120823d1d05322e042841d03e6010c3d5804119160f8c6a04c8b807e010c0208da10182021420e83d30252027401681810fde3f5c33c4c879c96010c7048c7d8472384a3c8c791010a0f8c440c65b083d1e460f987ab0252036c01f803d033222040a3879091031eac0f98881030204a406d803f008634a401e84eb1aaa051c88e8c7c910305d44404c7d889a1e5a440c0851fa507ce3d5888103e5212e27291e28fdf06043f7401b80b607e400d47ef812e018a0f9c84b0902121c3f781f3007a010c01f8c9f0242036c045801d028e324c3cb8799194e11a4266816e83e707cc277865910ef447443347ef909610fc021803d090e120401f8c9f0242030463e87ef01b606623f7c877097244743cb81e30fdd21de021803d19f613bc43b4c7d80420e0c0208043007a332c01f8c9f219e0f8c0378cf719f201741ce83e710be336c15180a70de2067c0d28cb12392329a425c03d008600fc64f812101b6022c00e8849109631f46438ca702de062c6454c87807a010c01f8c9f0242036c424884b18fa03040d281030d2a1a846438c9319aa337c42b815323ae33dc8e78cfb09de3c7a66fc043007e11a427781f299ab1ea485f87a6992700f4021803f193e048406d8cb1028e05dc3c84c87807a010c01f8c9f024203040d281030d2a1a844258c7d01b605d40ab91d719ee126c67d8c871917051c3ca90bf0f2d321e04584ef09b1212e01e8043007e327c060884b194e06948198c8e909700c401e8043007e327c060804119960234045801d02de05cc0ba80e70d1a1a44349867920f6040c6788079033e0c640308cb119aa09e413f8f5719b52126021803f2196212423484b9099a1f34425848d10a522063d5803d008600fc64f8ce501b622046438cf902420e74226847b191633ea647c03102fa039a645c03f007a192427781470f35321e440803d008600fc64f844d09d633ea440c03d008600fc64f844d08ea11ec43bc7cd110121a631d846a90c70a24032485f8c021f4a332c665081914b62dd852c905f16ec1a1913c8f77187c30c846a8f571eac6c887bb1aee323c41788631d0212e488e803d0746112c42f920b10b204fc90b485fa23a217a431c043007a1de425c911d007e33e464f8cfd09c2113442c885f89e6192409f886709261e5a417c043075620bc1d887ed847a39fa3ddc7ed07561eac6c887ed10be12e488e80850086010401f88631b420ed422687bb1c99218e6c887ed008600fc431823d1b45218e3d58d910fda217c25c911d010a010c43183b5089a3a0c3ddc5ff0f76107a431c23d0fd9217e3f68d91008601041d591e51c691fb63d584b9223a010c01f803d0fda339464e83a919da45f476647ed90be1eac25c911d008200f4431920b027e21a4225920310b21fb42718cac90d3010c01f803d2421218e3d584b91b2244744318cdf10d2112c32d91ec90d3010c01f803d193e33f422686590cb621da431c65b09724474021803f007a218c66d8c9f089a47b2431c085083e12e488e844b0f77))) (q (q (ReplayFast.packedGroup 6 0xcbc5d65299880e160c2f5529780420f4294ac32f17414a4e1978bbca5230cbc5b9528f865e2e625cac32f17294a362438a66a51718c41a18650a5130c6c310528783b60242942c1e101ed4a0e2438a62a48f491c25e92818e4a1e3c327527f87f617aa93ec63b08c11d0e22087150e85082e10581fd0a4149be49b8333149549b6937926c8eef1ddc3c5527b8906121c5f74bf18906121c5f852798372033c0b752778686287293ac0b9084549ce7c4855ca4e303f4234526f866e0cbc4ad526d927a0ccc5285253a4a64872935d26b0666120c528526b890624f290dd24f243549a62c484fd24a9499e0a8833b0ea60bbc18f52658e9e498e3b085eaa4c3101c2f5525f8c5a16ec327525d89f21da292dc63908c1496605d82eaa4af0ccc52252558c6e154a8c2d1851271494619b9250a4a70cdc1978958a4a30cbc4a7524f866e0cbc4ae524d9ce237a42728e7297ff16e42e18bfe912f038c0708896a38312148e0524b8b72170c55c524988ee12345e652478852463a922c02905ea490e21c8620a48311c4544477984c200a21cec779073948fe2468a56a47b0cdc4a94fa99f52424a91dc337128148e67738f50a46f11dc4a64d8792a6038c6c35235866624ca918c4f9200715ec8014da9898236a2872c71d21313ea68728fa8a4570cbc59950e5878201bc872923502be058c9159231245a01bc14e8c031fd548d60cb8195096210f491b922d016e3fac0ed80f6a45748ac87283c102c612b40af806f246a48de918829ca46b197491682b51fd609dc05b80b322be43bc07b86450c7248ce6d9814ca46307f4910522f860e0532916c01f011a09da915c3c1245648b2515ca2b06520cbc5914a2b94560c9c520522da1ca01bc0cb81950962033491080f703b6489a915c3c121ca01bc0b1815f244e4882914c3271475489e00f81fd1f1a0a72872c06f04ba05940ca84b10c3e0c7c0da83549f5343947d489431f52441a912cf250ab921ee43d8c04a44309dc0468028a2873b9c90c4fa98962187c870831f22863ea432c91e3066e0cbc4ad847112993ea61289221065e0cdc4ab83b712a20cec4ae8959129a3ea47ba85a0a44712042368bdea443195c8f1916b866e0cbc4ad848312a1450e258861f063e0cec8708251076e450c8b586591272486c90e85a10b721d343c686510c4a18bc548521d92760ccc527516b8676478c1db89392436487419991fd22d624bc3a6878d1f51487e2d085b90e9a1e343285143a1c2196c32b91e3243a0ccc8a18932a43b291c2368a42a43724fc1998a528eef1ddc7d651bf8c620d0c8df52198b7644f290bc1b1012148468fe9203866e0cbc4a851fd92660ccc523488f81c2038c44747c782e21f1a869d0d30a2547c6240848317f544c6312913090ef120c2368876a1cb43946c451ed856a0baa8f2c6010a4136264a191069b0f361c6b584e51b1120b60b8882ca3c724b419b832f129524b64968333148124e649c833314994396130816b078200a43d0c7a121c9478623a8c22a3a712042368a58a39f118c3b751c9819203e25f1c481090611b45f151c1890211b447951bf844e1e9a8d3c47711fd1e8619b832f0f41250e19783370652250a8c2c32f066e255a8bec2c10bb545ae49d85a1127d453e312862b1445441e4929106a287120c2368a90924b0ccc1938924a27712042418a64a20f249c1968a24944f28f41938a26a1cb1e7419987c2a1bf06c40f75045812e411283ac1c120e93ede0d18fb69f03069c7c046c3834e1b0a654c0a119511e6e2b0879a83e7158c0f9452d8c5a14b2846c0a123c1420e2b79184a0270274809507f87d6450a82cc3f720fd415605b9010991f030c64748638066218a00dc0390035182e2dc860aa0a706a48e7504f87ee453a819c2b922753f260628fc89f9702ec7e5501f80624232252c42b0949094e15582529db3029476c478787de1e1a3c0c2ad0f011dfe015877e840b081411847eb837a1faa7e9c1bd0f211e6605687988fdf00c43f74f57836647027a9c56121cd3d461a18f629e8f070c7d14f1f836e413a76fc0b720b11d6e04a875a99ab06f466a4ecd837a420a740c5a71ea539fe1b583ca9c9b0f341e5802706ee42d413a4e4b82ca12ca712c1651c2712c430f83229c130b040484dfd865e37ae19487fa8f670cbc19a87b290c301744308edd10e137960b28c7e9b7f07ec7c44769842a45aa382c7050ed136de15b82328d0b1a140018013224936d60fd82309b67045c823814e9b470b042d485d89b43070c26c4d9183f246fa6bbc329064e22c26aad1fd193a47f40928cae980702ec05b84f297fb21ec60185b7181121ee2dd85b917f91de643d87789aa702cc1754d4186460a347a3439d90f60e74681487b875621ea694c5830b022fea67fc5610aea15cc6004cf98a32461c2f64cd581ae474a654c3b109ce103a650c0a900e5325e146851f0435012e025891a98ff10bc2584c7d837a437a433c62106de2166284802890af0da4792485386460d5a427c53d1e4d21261018f509027035c2568172901f213c11e8c7c8fd712ac26c47db8a160f0c2d647ad816e414c0f847ab837e0d523d4c265052d1e9e2dd86510f161b7c3a482ff0c1e14ba3cdc4f721ce16ec8724799851e01c23cbc47308f211fc61541f38c4e13dc8d3864082e307cc0b883ab007e) (ReplayFast.packedGroup 6 0xbcc17a8028a1ff07840cc80a9028d3de6281820c9e4718ac3148ae49d03064c0cb80ab03e1281615a827093ff18a43158b0a93e30c74740862093b3039c7bc81d08f731ee44e1c42f02ca12d43dec3811cfd1ee698087b9070213547918d0525b643fc3de89c313e20ee430583351409270e19a89d88f7b0dfc2169321066a4c7c1dc860b13fe1ef427e863b138543fe87f92949e470dfc26a842d09723c8c3e6844501de00a48fcc2f30a061882765c3b90c151ee63dc930093a711dc248848d11f63d7c5f247b99a0a4c8c96d92950f724c324e1cecb15611ee61c0832f066a26f430583b913b21ee44e191f908ea274a602c40307fe3012991d0ff1a094c8619a848d13914c7e24689c2a59f13ec2e190f7227943fe19790fea5831244246931f1ebe23da94bc5890c954a5632b93109d9f0ffc7675293897e2dfa942c3b9262d47e61bf842d103242fc07791070c7200a41798620a20f13f47934f558e0a17aa76bd12b1f593b2e17a86209cd33c942ac4e59811e070c7aa4c6789fa162463349ff897a182c98b89fe9c9b10ac26090f309393576260864e9a0b0cd419789b498cf49a42ac82c50bb5314621592c0972b38949428e4c956300a4179886695370e3c2964819885a496a3bcc65b15364c8c1e78027252e1de440c92c923092a6e991877910324c945ca8a9b149a2a9c1988989220e2b0c25e918510321de44c493230cae2b0494b817500de463414d85fb05c218049648ab11e1a07d40fd8d5d1cb239a46828ed7056219f25cad3210ef24a4c993806f10324c8c99287790cae4a5c79c8b9518a2317463384bd220e0a6c14c85fb0c024b2460381fb0afa155c72c8ecb23f231aa5cad32710324c8c3bc9297076e189496482f304c20c8c18e815106764a545ca84bd259d4c9e3bc92daa64b0e0440c532390323794990c77923094c7e23b848d17bd1de632b8778a63b4c2452852cf8ca63eac85851cf898212f462247798ef2424a7a2c3231e8a0c7a87fc48d187f0cd44d5491f866a26e248ec61d06391e7623d8c3e8ef31e7440c8e7f263a473c6f283c1123e10bc6f284b1259e1f0c48e81690ef243fa98ec32f1032379498e891ca39f20642178de509620f040b492cf239e202c87f531d903210bc6f284b1078205a496791cf0f8e43fa779c63b0c411e763ce88191bca247c3ce88191bca24723cec79d10323794936479d9cfe206421784b102d23794883879d065e4c723cec79d0f86294c7798a488f3b0ccc3ce8935127e3bce7c684f90c4a0a5c1078ef2a63b493c312923124794b8e2e192e31eea44f298dc48d16954c662bd8ef19de2468298bd2e31eea4c4a98ac91f12394b5e1bb8460923b4b5c48e491f865e0cdc48f498794960cc44c35311865e4c42983d307148d4c4e2e1862d0c9d27c619a89f0a6230cd44df530f866a26d2986c32f26170cd44d9530986622632983c33113054c16522833113014c0e97f9301865e0cd44e052ff931e0cc452948199032424a97ec7210e7e44b297dc36b079d4be61978ba6a5ef037c46452f585de0c8a979c331147d4bc625f864e9ecf13dc3138f66a5b30bc43198612a16742cc2904819a5e2206473f928525b2247c19792f1903239fc94292d912394a1696781651c4a12c430f831f057e0f841388195250a007c8cd52ef937e4bb619a8a50a5d70cbc49a52db865e4b6a974c335136d4b9e4c4833114994b960568606a50b01ac0ca9285032d247e19a891ea32f0f6c8cb8516923b24741988926a38f0ddc8e352e389f6170c2ce52e181760b8a96bc33325ad4b7e19792dd866a26ba96dc33513754b6640c8333066e4b5e19c8976a3fb0cbc499516b866e291a7d4c0af00e5206640c865722d63ea48f1516b903247f432d8fa922d54b561978954a5a713f42c38520a5a324ac1998a3ea3fb20647d4865b23f94b3e21e816b096149de93b8ac2956315ec558526b86e20f2a899c61f063d3ea60b284b106ee0f2a40ccfa91c4a20648494d87836206d41904877843a0a5a416c31d037605ba40ccfa90782384c0b581691b0e196c87f8819105a0f04709816b02d243fc32b8876a1ff3e340148217052d361e8f187a11f52384c0b4865b24d605ac256865707823e3487f8029052e0a6404481ff041e03e41ef90df063a0b1c18386070402157c311918524060cdc1978d872266256a935d1e30cae47f693591fca1ff3e3487f8090a5574aac3ef52cd8d6e11a2965c6370ab94b26770844506d603bc01452c189821272913c5730af2298a883d1072125488622280c92385441e21783c109624b04916910700de058c0af922103fa096c8af9227053a02441cd80b30176300c32e8643258b0e74513d2c5144d441e883842f09624b044a15107885e12c49609106a58f1d4439f91a0a39f10bc25892c1210a0f0432d8657239d4b1619792c386522c7a8e7c943124a473a960c3c102ca1e843bc483d82e220f241dc1711075202e0b8880a907305c441c477982d61de295fc32f257b0ca459852bb804a0f42915c32924554ae601280f6a56f19645604a35864e28d295aca31064e291a959c4f50a214ac651c832714a14abe19792ad86522ca2955c32f16694aa61948b32966b0ca459a52a786522c9a952c51f05394a8e1978b90a5430cbc5cb529f82a2065294ec32f175d4a6e1978bc0975b)) (q (ReplayFast.packedGroup 6 0x4bfa4c4ce5905ae4c143dcd2f526161ee4973833525fd1ee64d68ecb13750b5e3dc89850cae0b5c99687b18cae4dea16bc7b105ae1f3696d898885af1ec49818f45097a1f3416b84f90b720cbc86984290aee43dc38f874f22c6167c0a88251064625cc17786310ed943de3b087890bda0d6432a50d38b720cbc4be90d326d13d1616b8e5926d61ec619882d68dfb0b6437e42d7a6060b5c72c87b11ebe4c2c7a289bb12ee26bc214857709f208544c991710c620bc47bb4f45a5ce12f42dc83350aee0a1c3af8ee7269e28323d8d3031cb23d1444d89b3137612f43d88485135d1ec62dc87b11356434e1bd9261252a43da7a2d2e71cb24c0c98f84bd0f9a434c27c8f45066a28327a2c429087e12f4318934f0f121c7c3b6916305de05447a250d3a1a64b9e19a8a4ca1a716e49b2837b252a43dc930833514790a1e27c85ed04fa0a1c8699200a4c315d493046fd8aee17b216bc2d702a2195c72c930325ce1bf49bdc32f2655267619889ee8dfb0cc437e936b133a0cbc4bf52e7a5ce4cb69bd8a4ea5cf3a2c97389b113664cb44dd52e79d164c7c19a928525ce4cb63178fbd0b724a0298fc33514894bd69808a52933b18bc7de87250f1e3d4432785b913390b5e16b936e93030cbc55b42d79cb2135498182d70cae260419d831f05de0cbc7458335132626c44de89b3137618c498f49819cb2135498182d70cae0cbc4c046fd897a1bf24c0d37b25b63a2c27c85b90caa1e243c5874f2402094419182ef066a264c4d889b30c6210ac3a942d7a65a195c97a833b063e0c8417782f304e20ad4160937f24ee26041a182d6a6ff4a4c5228a4d141a293c521931f89f24d3c2159160a5eb4cb432b92e725ea0cc44c052938c5e18c450a498189f226044b9898b12fe18c49498f50a5eb13e45228a0d149e290c3188f63252716e421587890e9e1db497a92009d1712f494942d7943e16e416b8e8aa40313e42cf4f938b863e4a8aec32f176539660b2920102ca45743dc8e59085e10ec1c35201a40210d49aa52018f723964217843b0711457631c912f086a480425a83c1252a457498f4e5982ca42d472c84daa6fb0cbc5d5537b866a26f29bcd1870be14dde27d86330b6e4cd6113852e9e8b4cd47a25375a1324dce8d5859ca6e3010c048536f8f7226129b6ca5d065e2d4a8b2c16522c94ba69b4936c87af0ee41eb4985930a4ba4524536d987e28f29b5c32f13014c2e9858a44a6d30cbc94c5367a5b64b9a982c32f26094d9696e8a40930b0cc44c25363865e25ea9b0c71d0e754d7e1b983a0a6bb27b41988b90a63b10041eb4bcd858a474247fc8ff179a11e44784473a63a2f7423988f497b3123c5ec53578912296a99cc0b908412e562f68761172a1d7a99bc65726554cbe16a85eca49316e476b4b958e9e3b9c96747b9972a1ee4924531d88de122448548ff88ea123c47f5249a60e4924240932ea5330cc44bc4b95a63a1ee49ab929902ca2e5425c87cd26724cda94ccd05263a0cd4197930125b626cc94c89ad0772182c9adc65713794a664d984bd0f62195c4de85b906fa4a544d590f725314d662dc928aa6af341498e87b90abe16342c48335065e4c0496d89bd135626e42dc84070c5a3d3c25c84bd172a26ca9aace7f0969436e19190db063d4cd60119334a6a71cc43af535183f6156287bc7610ebe1d3c773864f0caa182487b534f8b7218c43274b9582ca2e542595337a19a430425a531da66e4c7499b87b9260e120c92452ffa5fe3b2c4bd534d858a3e22502c1fd14094bd612892f4a66f4cdc988534b8326065c0558074a69310a4777534788064d162dc85eaa687009c1c15337a66e4d0a8b1c42922c54d0e3dc92dea6734ce4290837d1e924c7a616cc2d11f14d062418487091623d299fd31126394cf696f9248985b12142448bf297b730b42468bdaa6770bcc18e47a78c621e9a99cc61d0a063d1299bc4831a094c6e98d8b70a66b03dc99453338c4e2af2924c97d247f0cc4520513b865e2eda5f1cbe314ca2aac2408a8297c72f8c89d923e97c7296c2438a78952b2ba48418b9e91f3245447c8481120d270e54a87c69067270c5f1924910654c8e94a831c84cf007c10682670121270e999932313854cce6108c2b08f62f3a991c471090e2f72633cf250aad2a56197880a93872fcc2378c449067309c23a8bd88f734ccc1bf87b9085a20cc31c91f9263d1ee61c093330cae106c4e187b909aa2a54633932d14aa3b3c0788f61088a054421293230e6a13a40e2819900ea43e487f4a558806101c52a53338f724ccc7af9307265e123424788c69ec303c47b08075032d4cce3dc93072666123423a8a90a6672994998c47714b14bce198897292f74bcc4bd532f92f20cc451e528592fe0cc45214ecf9d9e22cc23c8a589d9f123c23a88b898cf4cb49428ecf0c6e3ce46334ecf94de2a7455f8a6307723b3a996d32d154212ec5495285951e29bc54e8abf158e2ae425d9284a65b12fc25e8a86952b2a545448a69154e2ab45548e4d87723932995c98b0662293a994ce81063e4c9e0da8192a64b16042c28a62a6471c7c9918331149a28fc7778a44a64726244bd8eef13014c8694a831e91e7124423b848d11e54c7e94a802902c23d12986d30d08fe124c5ee530d91ea11ec4854df9a61a3ae42738df8a61b138c2708df6a52b) (q (ReplayFast.packedGroup 6 0x207e06681968fef06dc26d47e38cfa13fc14880210fc31884065875781aa065a311c1e1250d008633e8e13226e098c399851f004200a401e8041011647a48578637060e1cd42a6d3851c56090466b402189fe384c33e825f0b5244dc14887330a3e083c2da859900420df41b687bf0c4615348e846d3836e064a311c37f06da0da41b1802102ea09e42ac86230c6e18ec18387c31cc220cc85481990eae12bc06d84b9266e1b4c3f04757804242a40ca91b1037a00843ab47e19cc20ca459c8b470afe2d123e1cea31d3a39d46a78ea707de02641ea82868f7f1efc20d84eb095d0a1e1de828700cd1efe20d841f010e46c23abd0a909e51cce33e825f0bb919f670984ff0b664dec290836b042e19f42e885d3045e195c3ab83c90bf60a643998069005202440b1843d0962134c0db936e8e671ccc183832f104e1f8c841881e8eaf17ec8c64735807e3a5471e8dab05fa1f843f1833f0fed1cce3df83270f8519f627f937b0a42085c2d9836b0cfa0edc2da8e1327120f149c1865d0e6a1774782902d0e66023416282990052017c0b184b10972284451b8f55257e0cbc8df86310c9e1e2438083290eae2c828dfc56d15d91b4e369864e9eab4a6c197856d176d28de1978b9f0ada2e8a508d2af14220cbc8df8f5515c22d9451b8b20a37f2bbc5d98b31146f0d1c9c74a11865e2f047aa8b6a8e6b13fc31b85d523d2188401480cb23ba03540cb84b1036e4252399c67d09fe16cc9bd8521042e4e2432e836b27060f141db85b51c261774782902d011a023c16282990052017c0b184b10972136c31c862123ba071495a91bf27164e3451b873309d2100c2b68a6c8e671cd439987011dce0f649458a10946f0c9c51b538d949e15b4525538b957a15b456351bfa7164e349c88f55142246fc5365391946e2ae450f833f271f089c721538d949e3d5451f538b94e63d54563538986d60f248eb918d05760bac04280b7005243bc0648194a6f7147c14b85f726f54e0606884669eab100c7aa83d88d8707e4361467d89fe16cc709865b26f64e0433e51b1a152024403491b0a70f10f425853338c823eb4999527f83c649fc279538180de46341e282bb05d6021c0f291b0a6f70a6c14b806925630aec175467d9c260d3c32d865909fe16cc0ba8599042e0c1c28f836b07924e0c9bd93810baa3e2433e922b9cc24afc2c0922a9cc339842c092b09cc328dc1938a4e8cfb09e471e8e611d2a39d40fc82af0526354c6a7867d19d94e0e30b843d005202348f485dca7030b2414c806909fe16cc32c82170a3e0dac1e4830726f617547c4938127064e1611f8249198d4e0e71e823d19d94e0601e8efb2152024426784f2a6ff28341a38a24a6f7196c2ee808d0052058c25884cd09de4dbe31e91dd0c414cde19482fb05e20cbc5654e1389fe09942d7933702ca384c7a38320a6d7070c1aa5337a66e13fc1329369a3aa16ca9b3ca6f07fe298a9adc34313194cde27f82650b6616bc037918d07860a6c15d85fb042e0bac04280b7005205840ca532d8856128a3bbc777241d4cae191831d02ba3e8a5cdc6c10d552a86034829893cb2e6c1978aa088fb2a4c533847d1191228e4f289c908fa228a98fc43b07954b7e2dc8f4e85cf0ad4173428185ae196c1405003951e11ec5314281a6ce13e496f8281263e262c8018a06a63f13e4995931f26054cae4e0900312ed4c7e2dc85731dae4c461ac8350938f15cc1a1835085034c0c14083352655227e45b849314ad227644f84870916227244fc9c50926227a450d311138e124c450531188f611fc44e48b9866a22e24edc9db090e11c44e349db93b611ec4e24c239846121c2388bde98472f5423d8c22a6172d2c23d8b6c8f8f0cd43e353098c76155282dc46720b6118297ec32f135530fe1978c3e963718943158b1a8f6b05c43da4da982ca12d2504c5e70cc927ae97e8eee933f02240438354915327ac504899f1b5222a2983cac50aea2992982c4f90b394bfe65d8e07047a384297ac2b906a94bbe9bd932ca5db133489752638e7a498a973c1e3223d4b7e8d5933ea47f18bc3188b0ca357196416b51218c5e130421591210c9d279e214842b184d277e20a809092fb46ac77748ab868626b216bc2d726dd22962dc84070aea3d3a42cc50710b10b5e3e682d712fa11dc248848311560cd44f388a51ebe277a455c2d712fa13e445590038c4a400a7f2c63b10cd22ae16b849108ee25f47f28335247e3d7c45552db8e1e1aca91fc32f13610a062dc828092fb0b5c23b8491090648fc4bf897d1ebe226291fc2d7092248fc9428f5f066222c2942c477250948fe16b8483247d4a3e9478a9ea58f017c1ed526185e218c43a94fab886e141c779498d897a458c7d58f628ceb3ed420442818ae60a0216bc2d70cea0cc416b92ec8ceb4c444c642878dd619d2140c2870ec21cf43a79171050248028bcd2df12f943de9639200a1a707e42adc2a10ab53f963e6933d09063f9416b931126113f9699e848305ae4bba7a2c48b08e2242a72cc901184211f45e74d059fca1cea5b8d1790ebd1c6e041871b098d26b6317842b0982448432947cd9a0a4c1a16bc2d71a0a1f324c4c32f16e11f3616b93068f7316e42bb864f1f3645c23d8c213042a263a16bc2d70f620b5c99b833526b50b5e16b8e590f72262419887cd065e) (ReplayFast.packedGroup 6 0x22a41c0837f00ea021404380ad15ba181c01181fb0ba21ef448d81731ec24472454cc3d1147012c2c392d3179e3f748e0838106fe01d40428087015a2b74303802303fe17443de891b09b205cc9a58f6108860c3c7f28119114623cc4544bcf8096161c96991b900de01a410b841d179e0dfc56e804325892f3e0258587179d274e2c3825a8ffb1ff44e94acd867e2b324d2c08d0bbd012e4d2804b04f23f748dc8c2b070201d4056860723b213fc4df852123ae08640fd90cb01e244761878cf6a1d300b40264c2b934a012c13c90e9015a01d41be8279185543a64d2804b04f23f7430390cf137e09e48ec807506fa30ae7938fdd185543465339083865e2d724d2c60113493a4e060819f0de1269632d851f009609e48dc83071d260e0403a808913493a4e61e804a91e723cc9864e9194820ca45914c3d8662420a3f1c0d30c41012e0258fdd0fc602b403a837d187a3a42500c58514013a4679391b9073a3a02747c3a507663392740d2fd12f130f630087e380963f743f18607187a0f848d78521043207ec8dc830719ef153491f4a018ae2280261ec04b0fc63f7432d8607237226fc8ec807507020df479389cf073a27e64e58483138926fe27f85b31f8614823f1c04b0a3e1f8c1f0807501120c1c11991b90115269e4df8327134d1f8e32d87e313c70e048e049cf939e27e424089e2982f07040a647e38be6012c3da851f237201d404480870fc60dfc48d8add004605cc7b0830f134b08cc045c08b25fd1f8e03a8089010e0d4c86891b90706009c1178c1717b62f8c18387e326f6138419489a4982f46e48058c17166b227447c408ba5522cd2025c04b0522147404590cf0f7a19f633e85ae985b13542178c3c96270da4230408b80960a4482182930a3e085c616837f01163b840468cf70bbe181a045c65b01163d745894dcd9cfa33d411e8e4298b30cbc549408b95ba1114045911d031a402a627c2c5045d30b6025851f0cb62f3e034806f185923c662788f109222f3a627c48b090623d261ec4d5096a057c26d4c2d883a0e0c1b48c2ba3724b1260bc18b031a313a3b7c32f14cd1a1697c8aac809747ac02587bd219d012e32d804b1cc20dfc342876f0c0214842818b13a4162b7248dc42f096a0634865476f809639841bf86010a421854281920915b91b4e3698e80809701bc94380690096096e20e8606809747ac14b922d1cc20dfc34292870096096c56e404b8abe17fc14b82770096246c3b784430c7a457a3b7c23521960c3c26a834f266e1dbc98d87591d25246e11a91b9069e0c3485f818f12361f8c98d9336923712e423e891b255a291a48dcadb0eb22c4c8748c5888fb11f43ac891b13a72ccc1a38af092371ddc960848d0b862d523accadb0ff911f674884e71bdd012e13b804b0ede0cbc23e404b804608d403791b9085a0d3c186915f088a06340c78759061a1f8c95f89d309c6303c0258cae8eb310b425a8759182e274c607848f1235305e58a8c171d1d2f6625f8c3c91f330b447c8bd918551a1634282971b9a03c430085210c3611128f2c56f106d056e014809103b6056c0c94dd382c612d26e6c685052e01bc1c1850123c9317e5d085c3173d1a168f5922d00d246e434280f1088a03c4770825b0122076c627c307029d305e62f8c170772313a342c235051e47ac037928700d246e41c18f4b004e0da41b68277011e0a7c15f865b083a2f6c34284b5095e062c0c684db1b9a284256dcfad0f0a1dcc19f83431dce2b6c9898ad89b9b11740a3468582e6136408d936f1066111c18386851b9a19346e94685a6f60fac0d4931b1c7e3a7c6778e7700720e8c04f8684a6f73aa43268e90a6df0c1c3f151eba50e13fc85d85af04c647aa99bce3f1c4208dc73b531b8c9a386473582371c654afe59f832915594aa61218237198d47ae86792c902e247aa943d287255217ec14b52a9858209dc2f9820aa50f13fc2f98520a3bb056c07581db03210086010865723b9474e8e98a7508ea295a91fcced1cea08f471e51dd8cfa098c8ee922b86fe47be4e18add9dc22b7401451dd8042398632d91c09cb306640cb81db02e52f6e7308e5917b5470684191bf865e2f8a857c06f07c92b4619f834315a1420e7758b5b16f612045d24eeba636121c2418b509cc3303c61d848118c13966243848317e90a1e0f184f2804319f412f84ff0042148414385890bb911ce2398e5891af0cf446b48ffa38223fa60ec4bb12212cd671591ef19ad284617b836e850f19f412f85a9004213fc2908a11166a0a1a5a2c03b0d092cd67a5843315bb03bc2224a37946e0cbc1938a38946f4aa45284a1180de0a747ea83e4904f2c8c1a38ae2850f384c33e825f04c613fc01085210bba14f429f853b050d1ff61a1833f15b91f8e67591ef1c751f865cc84bd17491f0e60683ff18391cce59a8a528a971b7c3c5428785ee0dbc014883b02e2202c41e8eeb067e1ff2010c0210cfa0a4427f82870e6618dc2a547bf8196033431047578c4a48fa143c2871c2648aa143c021050e19f43df829109fe191418280eb0eae035c0cb4757860a03ac3ab86208f7f0c1c143454b904e1f82143c021003a19f41488e13226e16a412f81750b3209e42ee87e30c2e14ec2a58ea31a9e39d474e809907de0d9414387c307a61efa3f1c67d00420a443f1882781ae))))) (q (q (q (ReplayFast.packedGroup 6 0x35b629485271d85359e68d8d6d02f2359a634d3dd18d1266e80f85f092e725cc50c8211133525ce10a821312e54f762b7857b0b02318a634d3dd18d215b463253dd8ace15dc63653db8afa31a29ecc02f00994f5e16385daa3ff04bc8ff53d5804603ca9e9c02b00c14f460628102a79713fc9e553cf8f7e03ca9e6c0c502ad09a62ea82690b5d4f2e98d8ff8a793457c13753c7895647529e2c2030a7e08ba9e1c4c7017e4f0624c816ea77f0a947bd53bd8a7218829ddc66103ad4ee62278494a76f0d941f78392a76b00ac02653b3810e107a9d8c0d302314ebe0de816ca75b070408b53ab804a0e12508c027004a28427f7c19f1fde0402808c0b1202140f6052903ca75313f42c48520a74f080c15e8f88a74b0adc175480b819e202a9d1c0b103e14e861b883a0a73f16ec90c856d05b21d92824c3a320914e761fc85cea7370f1425a5399858a08ca7ffcfff043d4e5e3df80f6a72b18e432553938a0e0e642ac51ad8c3646b425a5161a2c2194a9c8c61f0c321192394c4c702ae1a84394538f8b72498c8b851878bd6461c288538d8e961e329c5c3c7095d3f5e21c84668a2713e43a0874d1fae144a932d2650b3943661ef90d8a71300fc99080cf00514c2e24d8dc2a54b14ac2938e9c8e231cf4388851905f21102333c6310cce3d8a93dc26b04ba0b5a7fbc0a71fed490e2a28efc84b700b40618177013a055c12d804ca47f06b422692c0a42b0fbc1b28390a427030c0ce8156a3cb138c0d19012a39f033c7e95031835a40c28e0c5a922f944ce27f85aea2531414410512582ca44ca846c3b70b5941be2d483caa03f44a43204fd7a402083c12882969f2b2084132891c8f3718b43cd4f6187d24232626c11d18992496197892490c702644314f57812e407a730c0c71ead39660908fd68d9f00dc3674d41815e41ba62fc037242931360cf92c0985b048c84683a71e621d9c00b80052249308e02c914c91971cf428c48a984ba0c8241ec2bb227120ee61184cd24f62f542468c288fcf12f47b147ad811e176a3c9cf2708cd1cd630b861901b10d4e054807484b71a843364171885211020adc33f119500860e18352803f39841c0801f00424b4c10b922b1cc1012e217843302e5008632d801f1cc2012c61688390fce0c1c1a78231004220ec0b891e50e69008600f804b06fe30b441c802901de065c0b1815b05320a7412d879300423bdc303415b803e0dfc0258c2d107200a40778197033206c417082df02b61eb241cc503042e14823f3c01f1c261f9c730804b06fe20f414c825d107120f670982df10720a6c10b88a89073098441c88a28fcf20f441d817123ca1f9a616c60125492f661058276968f06c40b94add83322b6e0ca80c901ed2a568e78bd91899282e5a38bc293c70cbc54149759c6608e4671425ba26e09dc04482c104b520e684b8355036a065241bc3270686282a3f3c1710fce20dc41c48a9a52a00a40b08d40914700a40b093208f6b0cbc5094793804242ea23ec1b521b5007e23e8e6125a613f402592f904323f0c986801f270a1ef432d8c2d05ae4cfc9c488f301e2396223ec65b08f91d6619389748a9b4c2c2388487169911f64f19303267e15343da9213238210bc865837f01e2228c85584b50972062423e86150a061e4c56e447da19603c4187847d0a4208640fd875911522b6a3acca95091a124446c447d8abe17fc3bb8785067611f43ac8c5e91470dfc1e5454da67e1ed48e088a3219603c402a830f06fe10bc02588f31ec206548708f950972134c0f88089016e08cc91f86070b6a15343bb523f8a3e022a7b0c7eb25fe118a794cf0d028d1ed6909804b23824cfc1bf87b5032a065c7b088f31e4e3ca496647b586fe1ed456e802302e606c40dc81bd1dfa0664234923ea427278c025921302ca4e2a909c19505ae228c1b5838324863d84909538b85ae47544515389885a3f929c3c0f1219530b621790ab1fca30b29c2c5d10b5d22a619888a8a4870dfc9219295257e0594191524384da2b728c0c63b2485383e72f91811c1d4e0e26c87eb1403070c18f48a9940222a24c8c343067e2642804d00909b612ca9bdc32916494dbe19e8a22a6d3155c9849018a66f18141f2532b82c64e1a633d30918cd4c6e15a82bb0b5d4bce19792f2a627021c20e480b8372044a3f3c83d101620ec0b8835106861f9a986c1ff04314bfe0dc92fd819e044297cc02304314b9638e90b0a58b040c0078738a583030408152bf89fe4da2956c2bf04ed4aa62cd8254a50f0ddc1e447338e660cbc914467d89fe19f291fc0f111e5482e5ad832f14c920de2e18836a413236419788b2a3d7021c26e51e9858608ba3e3c2c70bbd1ed63e387b4987b11448a64b47968e0cf458e4c2b878e42ea5e7c43d02c6274e1e584b4934b186430f846092370244269808582be12c2025c04b0cb639841c0837f010a161c48d89a505ae3f7403a85d125c92696969865b00d20a44149932b13a5246e30c91e925290216730837f0702012c32d891b05ae01d40428087252a26941e488a2934b059486d48a3914642ea48dc04b1c2601a4730837f0702196c48d8bcf05220a4c12d932b134a4a525e7c91b1cc20dfc290850323dd246e0258e6106fe147c300829704c247ba454c56f1399228e2f989be8097196c025858725a646e445182791fba) (ReplayFast.packedGroup 6 0x1b9c35085cb0b9a166c3268d1d1a42137424c84ab1a1644345edc31302b100460d5803705fa003c7c88f9f0d6a0054114400f801e00448fd483b853e0adc15c8d111a3207e417e82290d3247322e3cd2501120fb41fb83f907e6347c68d8d211a3a4fa479c90bf099a108c32b8bdb0b8e20ec6038c5d090230da3f1c0d10fc51b3605d8d1f010e0f9c1f483eb07da347468d8d211a4a116c36693a09e0f0fac78353418492348a81cc1c30b5240e297bcf6b1a1d4b9e85f8382a58b1c2c3838697258947ce2a28f26a39f00f48dec0b30121443e0d082a50e71422602d82ab1f213fb615182a91a2a3fb4689508183f6011a83fc1c10225416604485dca0ab0a7c15082a3054e344c68893c51a494056058824318f13f7e08c8d089fb302cc68a80271e4e15141228d229f7f193483f4f3f814e17a42074edf9b7e343a424cf151a2d09f611e8c7904fa1b2e77d8d1e84fb14ac1fb80a70bce08f463c8d171e2a34346bd83a30e163e3c1c9839506ca09f42258d1d0d96348237cc3dd1cfd1bd62558f388da3116c87c46cd823246f406883748d9707140cf819d1a12198e6858199239d09f61b28d1d00260d8c16e8d23054e179c05383e900761a2c3448fdf0e1e1b9c36483d304fa172c291852b1a22198c69091d5094e41e468790fd046a344a331c0a70bce138420743678486343a13ec36506ce006400980a707d200ec1ed86ff0e8a168c13e8663064e156a16ec2a70bce029c1f4803b074a092411f824518f2345c6888d0f1e2a3dac6868d1903420b7487d836300260d943458fdf1a3a1b9c1e990590b320f2a16ec6cb0d9a0914687824918f2345c78a8d0d047e34447b58d190342179c05382a705ba09e41f4803b0dea3e3c3968f9120b2016c2cc88491a251b36124823f048a31e468b8d111a1e3c547b58d0d06ba3462365c3a5054e0fa436686cb0da23e3c37c870f21f641647fb836306ca16641e983cb1a39377e1d183ab1a3e3be463c4d9b827632de1d58c7896870b1c65b87c6807f0fa41fb8d1f1a4a405c8d784172101006e00d8d0d202a04e40678d0b034e34644cf911e803706740d181a11a16348468c90f908aa117400d93791a21006e87c845b212e344c68d92ff027631e41d584470236006c7a38d248037006c82780092111006e1fb852b00b60ac401f8039072608f411c86ef1f1e3454687801b1f222d0c09c8d0d033a068c0d08d0b1a42346406790f908ba1154100910f008f0dbc014401b813a011c686801b017e40525a1d2ff1a1606740d38d0d1a3202dc76f92e720a92d0679f8d16965b3e0c09d8d16963304dc7c14b1785263f7229ac53b0a6923e6034819891e323e44789341092612344804aeb973a120c5b94a259aee0cac1988a2495b32cb45a1833d16312b5e58b8baf067a2d024d4c9a915d60d1c59549a986860cfc56b49a3965a0d0c19f8ad8932326444c989a3068e27024c8c99113420cf44d448d788a6116410348d182b6235c476415b82b62342505ccaf024e366a3fec7fd14153676574834716513586093812d025e3582484c8971211360e22f8620893b10ac24e4d77865e0cd419489a2915f35dc469832f115d041e0cf844f020d35ee1f484e70746103a6b9c18f01f1359e04a8fbe998b02841d8840f1fb20132205cfb50815330e3788c5f1977005c1c8423b8476387c71e823919d908ee6618241047632ea661ce07048e331a4b3cdb7274e4e1249fc32303760c720efc1df09e52246448896701c224da0adc15b1199225e44b92f7127d32b611d8241198532ae6568ddf048232aa660cd9d23e6379a656c247047632b265bc61d0b4e214a648c20f0f512b5619f834315a92cf66c18b3d192208f46bd4c8581aa05b259ecd73047e321259dccc1198a359c65b8cc1198a359c65c4acd86862b32584cb0916760cf45be4b0f967a2c3c19e8b8c998b330412282470476331265bc23f196d50365aa832f14bd087e1c38027043d502e0138386a6e710b4779449d87724dcc24e4d73848209246b954099f121552702c6190c3a154a6b3c2410492091c7024d399a72359aa03c17903a15016013802505ed48b614d829d245a3faa9d7c4b5275e12baa01c28f05720c8c0dd8090a32b0f941db9194a8034ffc1309322a7ff00a40b59320a7fb009413282f520860c8c0b583c8a7f709943d493f9853602b403953f7858e16ba9facfe70aa94fce0608104a7e30f8403949839546084c4c153efa07e0e1a4f9c215042227ca7f8cff124294fb619788ea9eef3ddc28853eb80da0a728f8c1ab25812fae544832f17012f465f591f117a12f5e5e8857317ad25ae4b580e112794c262cb9308a7d314142d753358c664cd2289c2c90a254f9e1308322a6f30b0c8e84e31a6f21462705c3c51c9528060de8a00999f10d49434cc19c16333c6604e0b9c1608f411c8e169c17382c1218e30a7cb13940ea53e3806a027c1508082a41f12f490749d98182067c4ec4d05885213e428883b91a0945a62159168a7c30994190831d0c3a03547e985b2a70b14149c253df8bee368a9eec0c9019a12c2768c5611d8716ec3168f4e976f17448454b2d976e2cb41a38aec9d830684052868a9c9f0b0413b4e479c8e387c73a82371c79391e7238245047638aa723ce11047e381a6b6cd6d1c9e3b042958ed09adb35b472385251ca1)) (q (ReplayFast.packedGroup 6 0x7e47c0833904a50efe01c807d0b320efc24c91af0c42169c2d251af88ba13728a5c11703ce033c68580590102069c1588d110072009406880d3003a01f404884190d161a7c3c186a5067602fc0118d212296347424d90530626344c81c85a70b3218841df83651a36117c1d0514b9a161b0c6c1c4b107a11b0e01c85990b5216963618d128833106469083f507e2346c68e83a10b4a360a20cc07d1e86346c1f48d1f08320fbc68e44198bba105c20c91af0c42117426d4f4388b60e823c1c11703ce033c68581a70562344401c805901a60344040802501061e0c6908f4307d20f9c68d8d1d08b60dd49d04f438562344400e807d0122347c7fc80b51bbf34546cdc23d18f11e0e1fa8d1b0e5b0dd479341e7803a01f40f34117803a01f408b81e78126024208bcd25019e342c0d382b11a2200e402c808103ce173c7c88f8f022e111c08586c71a36377c82746c7804a3c9a08bc0cf1a16016404081a70562344401c85cf0d121cb401287831a42045c29583a11a35045e326808100fa4e742cc86c7022d1e0e2e780250742346c68b82b11a2214ac01c80cf1a16016404081a71f2219bc7c793ad023604ec6cd878318f1173e06880cf07f20fdc1f98d211a3634747a193a083cf34941588d110072033c012807d229618ec08b86c703ce0fdca0741e78b32148c6928d0b034e0164040868901061cb435286610b9e1934690811b034e02fc00e807d0122137426d849909be079c0ac8d0d067e075a363c0cf1a16069c19d82b11a2200e406880232072344c0fc83130d8e094c68b8279027631e411c92f91a1d452e69280cf1a16069c19d82b11a2200e402c80d301a2020405f80250046188428290391a2607e418986c704b2166c68e914b01061a940ac941389320f428a5c0d1019e00941fc83f71a42346c7a18f248d8f016404080bf0d8e3e5c352868302b20fdc1f984991a363ce468e5039863e09da2a4c5490aa21882040c29f00463e2404042b180463e22138d0531a39020614f801d004601f468882b105460aa46928d151a2602041388f8d0bb5020668882a91a260abc68c914b0632009400e929505623494011807d0b4e02046908fed0872491422e80d89fdb40e421e84dc810334441548d13056234942d48d1d0b320abc68c914b0632342c18882a31a2a00748198d0d1fda347c040807f017e0094272849b20a61aa434f872f077e131c1b28447281f3c9468d514b9a2201f414f82af069a34627f6c07d1fd916962d2914a9e0f068c78353c387da0fdc68f876b1a354aa65ee9090a29b34640d5801b1a11197e2268125007201740d183eb09ce2f7403e82a30cbe1a2c8a686f102ea1cbc9e18d0aa37b111c24c84c6a21b0b1c01e807d237941ee15d80909fdf0274097804c9f6f0e342da80bb0aae180c7954f6d855a4aa262fcc5f07211fb61b488491a1a3c9c792844708b634243f68d110a9e15146928d231f5e1b2c1f68f6c9f5f01f414f82a71f5d3db60cf803717ba139c2f183af258a103a3f6cf2508b6342422984471e4e148c03e8efb1a3e1fb45ee817b1a4614f47978d250562308c0088d0b1a320c5c7b68f0c9f5f473c68a47ed9df6347c1f68d25109e05ec69144119e8e34620bdc23f00a63452083c6b91b2101f603e8c79010e3c3203ec07d283a0ec468f407da81e3444a0e8d1f00fa0fac69081c31a32070468482fd036e34340de910d020e346c1f38d1d06e20fb46928bdd09ce049483d8fef0d3a504c38785e108220f4c9358f3b0ba2134c1d0407da83a347c5ee94171a1a01f468c81bf0376070c6848d0b221a3484092817b1f6d01f6a0e8d1f17ba1fb403e94171a1a503c688803903360abc0418661284634240e08d2109ca3c1c2f094131f5e075aa09c087011e0d74a095423a81e344401c941d1a3e2f7403e819b055e3e4435a82fd0452005409286ce80fb507468f8bdd281e344402c807d1a1606e40dd81bd1a123464690844d0021505ea0e8d1f17ba503c688819b109206cc0d881b518f23424685910d1a32016415782fd282e1b3a5eec0a1014a508a3f6c523020e3bf468d4783809a00241c94107a83a347c0838d09036634340e08d2109ca13cc7d783a3089623d40868bdc820f507468f83e9281e344422781071a1a21240d881b518f2342c68c80a10f05041ea0e8d1f033602942738125020e1a5c357903d0666075a083c125281e344408387ed284d5076a0e9418a85708f4688541da81e3444a158d23011e08f4a0e542ba81e09046885429a2be09daa13c2fd1a315096051809f284734344248c788fdb066c0df81bb0386342488687ed1a4150866848849283f0494686540f810e3c34a07541d9faa3452a0dc3f71a49503e0478233281e348c63c8087011e3e240fd8d0f0486345468b82eb0b160c1aa07d40f18f1506677d8c789f5f505c63c811b1f5d505e891812f03663432a0ac4510729504e1758d14a82307ec7f1540fa81e023c7c4540f83f6091c68753c5837e04628fdc44f1a11456e7b48d0e8dcf02dc80045cd81623c322e5c5230b96347c15e8d1300b60adc68a82c51a4a00dc14f808922b61ce439686ab0dce17342e785e10b36473668e8c5d87ba107a373c08f0c9a348426d84df09da34341ae812503ad172e15e8d1300b60adc68a82c51a4a00dc14f808f014e0fb42f3868b0d06) (q (ReplayFast.packedGroup 6 0x152437887670236034a192c03f1a16040468d849909561e1c68e42718202346c02491fa84b3188429c8d2284a712ac77b400f8046003c6888f8b1a32003c68882531a2a50940248d09035a040425c803f1a16035c01182311f1221a42e5400f8092342400782fd06963462007c2591a2a040468d82711a4a14ac19280491a1206b42288081017e079c0078f9e8697096468a81011a3609c4692852b0b8e0c960808d1b0092342405f82b50572344c68c82fd064a40c2138c2591a2a012468481ad0202346c228803f1a16020405f807d0576079c0ac86f11f3e09c408d82fd1a1a346405b834d02c207a20acc03f1a160094011805b00ba344c0ac8d1c84e3096468a82bb03ce012468481ad0202346c2288081017e1bc47cf812305fa31e48868d1884b3012468481ad0202346c2288081017e509411e8c79109234341388d2504b20c4e09286f084b3008c02d805d1a26347412c82778b52393a138c10104fa346a12cc03f1a16040468d80491a1202fc18883191a320bf481886e3069505662d4827702d60f4201fc1011a360124684808100b20e5c68882591a2a509401f8d2107ea30f408d823d01a7015463c403f8626346412c8d1501a6007403e8271077e34941cb804902a21cd40808d1b004a05641f783e91a3a347c01f85590bea470434c41598626346412c8d1501a6007403e94250122012468481a500b2054401b8081017e009434186a106ae0c4494a815901b2126421c91ea8627096468a83971a22012468482fd062509661df8d25072e34440248d09034a01640808d1b010202fc00e807d0576079c04891cf016e02ec63c8d0d1a3e048c1f48c3d0d9e096469042719a2a012468483971a22173c17e8d1901a60544012801d00fa1a640248d0900fa054439a83bf1a4a345406985cf072e344417e8d190d72348400e8091284a06940408059006e1a9c34186a1017e01f48ec83570b520c4413846b9803a0244012802323b22d0c1ab9295248a3fb419146a7809234241cb8d110b9e0bf468c8d1501a60efc69281510202346c012801d00fa0fbc0488d1d23b216a434cc357252a214a2e7cd150627034ca1283971a22173c0808d1b003a01f41f480911a3e02d46cd40d3a84a0efc69283971a2201240a887351a1206940808d1b017e01f416382c11a32344c17e831301a6173c0ac83f5093234847eb84dc877f0e5c68881011a360efc344c27d1a290efe1df81011a360e5c688852b0092342415a8d13089e20ea1dfc1e7009234241cb8d11077e0bf468c85c780fa0d521dfc1010b8e346a1cbc11700463e2c2918d19077e348c29c853f072d171e1fb85c68b9f040468d85c78092342402c81a5017e02042278f9e872f040468d8d2507ee012468481a500b200dc04080bf004a01f41298d15284a4e9c341868b1a261a8437b831302b212642d783d11a3a0d9482983971a42152622384dc877f012408081510abe0efc16282b0877f1cd470285530c360362080c0491a1204042a48d1105fa34641df8c7900fa0d5415c823d1a2915261df8c790d8e008c2a2822d1a46092468a4411847e34421dfc3bf009200943f68f25073610e423243bf8092508212cc2fd082104160248d09003a01f482680bb1a323f9c17e8d108203041468f9419020234540128f27047a34442a293408203041468f80251e4e3c9400e807d020202ec3b5907b1fd6171a082c0251e4e148c79280491a1202045ee85491a42169c63c83bf020a448c1d88d150d363cc412c86b90ce2344402680070451169e424941f0fd90efe1df942a8a932f740128f270a463c9421c84470092342404080bf035a0fac7cf8059001e342c68880d50a910efe12492431a450966011807d02020adc12c41058092342405f844722460412080c0491a1202fc0128101056e0ae415a8d111a32344c7928f27088e148c8dd83258d323642080c0491a12020405f8025003a01f4048876b239e024c05b8d1f18f23434091819f02021b3c7988059000619c4685804d01aa035c1d98f2f1a4509669e191151a49094e15b82b0822f008c11840d38d4e1b9436481f905fa094c169901c8093045c04480491a4a0aec68a82c51a2208f41df40498b4e045c0678d0b00b2034c06880810d12345415b8d1104b201245a08c790482348c1928f2d1a350c96688803907ee1a0c5ee809d1a3e3edc686404984b2045c3448d15056e344401c80cf1a160ae468c82b51a260c4c06883250b4e016404085cf0d061b1c68d852b1682345c63c809d0092343409c88d484b3033c68581170d12345415c8d19056a344c18982b71a2207e42d38081017e00947cb86a104b205642cc859b09320f4468e46898d1234443618c790046034406982491a4608c42a1c54327791b0e08b808916591a2608b8089047a3c3463c45a7822e033c685801d033a069c6868d19109240cc1618c792856345208bc01d00fa024408b899f1a310efe5968c78822f045c1588d1101a603441df85351a46169603e823f0482345420cd1cf18f10efe00e807d01221e0c352811703ce033c68581a706760ac468880d301a202fc012802308320efc68e86c320720f44689849917b50efe012811722963d0c68d81e7019e342c02c8081034e0ac4688803901a2034c00e807d01221064345869f0d121b2419d80bf00460d941df90391a26) (ReplayFast.packedGroup 6 0x34240218093002231e401a8d190356041468a80bb016e347c686812302f6344417e82410472348c0248d0e82f7041468a8d19002231e47b48d0f005e010c0078d09016e343409180bb1a3e06ac0498035274e344c844866f255104160088c79048608f40828d0f03f63442084c0891f1104160218089002231e411e8f891a21012601f87391f221b3c33586b5000a00540268229074e0ac201fc05b192e344a007c043002231e401f80b71a1a04bc007401b89ca132a007c03f0092003c6888db70c7605ea007c043007e02dc6868049001e346c22d8d21034602ec68f83eb09ce004463c83b118060414049803515ea20d41128738801f04143768043007e02dc68680bb1a3e01242238093002231e400783a707d2413c90a83951a4a347429185291a464f7c68982a9168a068c00d810882f704143768043007e02ec68f8049088e02240088c791b6e148c8e884571a361b3488c41058086004463c803f02f6344433580bb1a3e0ec4082915a82f71c5c021803f016e343405d8d1f0092111c049801118f2090411c8d231a1e345c1d8812f09ce125421f8c970a3e344c7ed82a91a360fa400d8b44807f34540bd8d1500860224008803f18f10126007807d0231010e021804902f734440088d9a8093010c0088c792682010c0088c790486504468740439a2a09146918049008634442a28db680870b7468f8d150092010c03e817b07da41ec692417b9a2a0914691817b04fa34920bdcd1502f60c4c68982a905ba347c5ee801118f200d4192805b1f221ad46c8868b0e5e0124021800f00fa024415c8d1905fa342408c844708b63efc69043259a2e0b7468f8bdd1a2a0124021807d22164532189c01118f208e46878d15048a325c69142dd9a2a091469186030846345c32c83068093091469182dd0c0601249d28d108093091469182dd0c06473468d824505ba012469283f71a46180c0bd836506260e4c3778f9705d60b9415a82791a2607e47b64313802232da16ecd1b1a3e0fa40088c79074e2f740bd82451a4600d4007807d1fce344416e83131a260bac13e8d170572349468c914d21123e3c35a83950f02111c17e8fde862701f43e98fea85bb09143008d22857b4e9c7b4829a82f70914691827d1a4a05ec688852b0563346c2918efc84fb17dc958427185764dc2122c01118f20904123915b1a2105ee03e8fe6802301f401e817b1a4a004413e801102f609c469240118022348c04480b31a2a0ac468882451dbd0ac60088d230112169213ed07b1a2909c60088d23007a01f404882c5082105ee0088d23007a003c0bd85270a4a344468d82710022348c0bd85251a36149c68885231e1a02247ec822e82f71b2c15887d702f6346c0088d23074a178c5ee83f7007621246868d7b0e161c3c7c78393072a0d942278d1d1a1209f47d7868a856305ec68d80111a460b7468a80b30b6a01f47f3855682f70044691803d001e05ec68a823f048a3444138cd0f03f6440a0bdc0111a4601f40598fe702f63442008c0111a4a09c40838d1a84e3014c68a90551df6347c5ee88491a1a09c4684825987d2067c09283a3089e09640098cc28023014c68a90551df6347c5ee88491a1a09c4684819f006e0fb42f380111a3604946bd844f2589096609283a304b1004677d8d1f07da014c68a905517ba09c468492431a220ac402d805d00b2344c68e8d0b2032435c22385230022425c68c42b184e2342415885a71a410ac677d8d1f17ba0fb41388d09006e014c68a9055109234340cf868b0e5e490c68885e709ca19941e982b11a3a40648de8f3a8563014c68a8efb1a3e09c468488490cbe343213ecd0d034606743318d2084e3345c09d805484b3067c2278c5e83cf3e3c225839082b3046c088411786d20e8446b8230821341d46904105805e3fbc6868243016e3452024c049016a31e40828d151a4650ac044853f0465012608280491a2902060d08080809301f408480491a21042616291a8820f0da442741059a460aec7ea4101875a43ea046c1a3229102061ae81d6803b31e400e80811a2a0104688808d0b4a217c691401d80fa0074069c2bb1ff10206020942a803b31e468a823d1a2231e400e803f9b7e0d9a00ec2c52855003e03e801d004a040468d803f1a16003c1fb83f507de0fa46928d211a3a347c25583c90fd6277c16282bb1a223454024cefb1b35003e0838d2501a634440078d21003a01246868849107a377a024c105020e34940ac81e704e201246848081017e067c1894107801e348408281e704e200fc68581011a360124684801d00fa041c68a90051a3e04246868c2d08310426082800f1a42007408391391a29041e0808d1b01a609f4688410584e2034c68881011a3601246848081020a045c692852b0022346415c8688820b09c40698d11001e34840808d1b0092342405f807917ba509468f8d15020a0aec15a81091a4a344c34d852b020d045e13880d31a2201246848081017e0b1c1608d191a2606ac17e8ff281a7040468d80491a12113c0698d0d109231e408b85230092342401b82b1056e3454a128081057a344c02d82c31a3206ac7c88f8f007e342c06b80d50202346c2e583950c760eb412c40d38562003c69082bd1a260b14692805b01020adc68a94250092342401b82c31a3206ac345869f064a3e4434b80bf00fa)))) (q (q (ReplayFast.packedGroup 6 0x3f4c93c921b22423d0e232892e9e272084132831d1de724fc7d14ccfa5a20cbc6674edf8a1a098c2d74e8184ca0a6272cd1f30a8a009c7868089045d393e02c8fce9c1b1134553408d87ce029404690209c0306ec18b8c849bbf021c211451589ee085428a4dad890e120c4e54d9b89c61384700410982123c326c8c43508c935ee75692a51c792a4e15f93f691272a4c2388a8481c70e4c44980e31189358e1a7929521b535562278e349123016c1508f908d971b2c4ee4869912221a2692c2652265348e66a8c7d08893486225844d1b59347e30c861d0aa934761e2908a8a2b159c28a4d1b8b2a429a68cc62d097a194a68bcd191a2e4d5c53c4d19916622f424088b69a2f123c2428a569a2b4c6c92c4d13880617c259ccacd16713206313856f0c8125ae04d896a92db0c1c0a44909824a320244bcf19028d037644b890912da03745424a7d95024e7c53e4b538af616145a94d119e4e47da687c5d52115343628f8fda92d70f541f38f12920f10b477f40df920e25ac06f80dd1505241e483889501c6231a685d36f1475036606c885898ef31dc16c8bc29a13025c0324d07a44e4c1a668cb750b862dda667c33712910abe15782ab1c51244e48988e90396224a661c43521c242142314cb7846a08bc162913295af2eac1978ab2935326a456b4cad81a24f1231ac7570c6a2c7264ec32f1185325e5a6832f14b131e6260868498a72a546294c7581da00a255fc19d157d096e0ce825a98e70fd4a0a4259814a0962638c0a51af531b631792f098d7016c9f14c6187da3fda62fc23d228d313e1f79204944b09e45124c3d81760072134c50904d130b604a93b4984f04dc8084c218c764e4a5eec121247d2f6e0bb921296e3063c2d345c78312171a5a2c1b91ee52d0e01e8f6484cf0bcc1334b4181823962596c37125ad2b0e31b9224958314048834abf812e501a553c1a527a12a362c892cb0b2d29fe13f93d294c3319c7934a4d86d60f841c24a1d83764442505c4ab07a1262616085a9214125f61618232921f0da41c246c78d8e0a72479c6df05fd230e4be8a8d11e62a9c530848f0902243c461497d91e62a9c23a8a6092d318dc93491e7240e0b146df493980d202f2487ca7f1ebe24e2481c56124be13dc8d2878892034ec4823844491e74adc4798ac291ff44ac32048f38cb62afc2c088f309721e1493b8a4c91e72874526865b157e0b6432c8ac10b022b0c312916f0ef619a42f883fb0efa1ba41a1836111af071427948d58ca23d342f748d389ee4cd2468d1e9046a0c72448c89118da170c63948918b7216ec635486998e231dc2db8c7490bf18ec23348538c72333c31048498b72498c8d0483b8b6616b416085dc906b2dc42f542e98b760ba2239c8ff08e51fb621790bf099a41dc1b586f908c61adc27947d389fa3bca3cbc0b703e10dcea0283728f0f119c063905a8f0708cc3c0c2c306391dae2b693768ecf09b410641239bc6367c0918cc68e6b450c39d46ef85b239d22cec3b912fa1672372c20f1ecd1b8e21690bf070a00941b4846108ce070483e46cb8d963a02367c43521711b361c684668d9712048bc460989ea18248bb85ae8d8f3f1c11046c39f3a16ca35cc3e918591ad60cf81d08d4f04ac81e425b8252096a34fc53f27311a6e95c83868d33017c13f8e0e8d130dcc79246638046009c85983868cbf224432f80df01c6230232fc90301ba29f22fec5b9240117de19e834716b917d61f891168b9f3fec3e3831c8b9703240b745c7819206c40b745a7815601ca2d2cad115c9155e2d991d70535152654a8c6084eb009c137827505821f6a29cc57306a1132e22d90868833099414d4411880617aa123c2471cba389c11c8d06848f32b466882471c190efe2e891288743174c04843978c4a27921c9c39301be038449d439392d2037454043678f2e0d9c245849118410d9e3cb8c450f2e1214613434b86962454483846d121d0d5e1ab8d63025a32721abc127024232221a5c34b1e8a24021a5c483234d0c9662785ae86270e3c29942fd877243cc25042e98ac213dc8c340418082420216ec0bb08450ac68ff8a0a84fb185c31d827d1eba23ca154c3c70b5909f613e84710547262453c419182c20c8c148819084fb18ec5f54245860211347b14229876e42ba112ca0109b505ee0e184da82b709942d94117878a16ca082c3eb035e1ce203ec2c720ad012608d80fb1aa9010e0ad88d106860d1c469401d857617f41744011814a4192007cd17001e004400e803f828e0c1200ec043016e345400e82a51a320a8c688901525ed007600e8d15002231e411e8d11003a345401f801118f201241b3401d807e007468d8043011201f405d93c31a3e34940828d110b4a348c29e85f71e09041600e8d1b07d60fb46908d250a9e045a00ec01107d20fdc68f801d1a4901260fd80430112004463c822f009234541248d2323b614fca0d8d1a8093010c044807d01764f0c68f8d2507d2153c68d403f809200fc688800f1a12010c0498089002231e41198f6b1a1e090c1238d151a4602ec05b85451a3e343468d91fb185900fe0078d090086024c044801118f200d411e85a5047234546918d0f017602dc68f8d0d0246067c01f87391f2219ac7c781050012001436786f1044e111c3ae88571a35041602180930022424463c4049801e) (ReplayFast.packedGroup 6 0x3ee668784b697ef15ec2c28bf69e873bec0a64d079e1a05325f8c08709b52f962e8850510424c525f0cfb911852f5e770844506f631d2283c5090a0d2f4626a84db037a12d2283c61b0a0e2c0663a844494bb15ec52e4aff8c7e16142bd8bd095fb122c24388b295f7124c5f24af9a0c6053252fc1c30121283e19983371491272656f8995865e283a388c4371fc9129625e8de5139112867fb936d15f21c449b690d1132a18ac5138fad15f61dd438f8a5f16b22d3c51e833513562bf419d84a509422d5a252cfad0eea1cf492e44a184ca2474190831d076e054430f84a1094a3d7425c8b4d25fe4e42388d36d21a22654513871115f62f5c2b98bf108e24bb45f04afb82ca18ac7d687750e9e2bec5ac8a3d066a26ac57e833b1fb20c841db825104ca426c5ab4afd9f5a1dcc7738351243243742da8b5522522d5a57dc7731dce1dd43a781651ea212e485a8e251c9609441db909b13863272388c71115f3341c1978fec8e233eb43ba8a5f169e2d2c51e84290e21297e7a18fad0ee63b9c94585b5068618ac41790dd065e297c94c49d9823a276252fca5f15ef44a4461499595ee2bfc57e8a271602189456f8331132a2be498888fe95f316d42dd85b915f244a457d510d88d2118c1cc90d68ccf01bc0ca40ff81fe13043334b39a74e4da2289c5b90a252b362ea80908bef2b3456f8acd0bee2c7a566cb39067a2b345804bf78ade2fda885cee108893c460448f10a20f432c2228433168f2d1c0cb4a6594ca22cc23f8a58978b11fc5e24a1194220e12881d33114b543ee0df846aa1e70a5c14d90e1815a0baa737c1bb264d270e4e18e6e9a77270c69d4e099386382285cc9c3242d3b764e18edc9a1f270c68740d99386036269ec9c31a793d964e18f6498eb270c63a4d639386358a48dc9c3123528764e18a1c8d87270c36146639386198a42cc9c310b13f964e18fe48743270c1d040479386011a069c9c301a501f64e1807ca167270ca0150ad93865002854c9c327fd42564e190aca123270c922508f93864f2a840c9c3264520f64e1883c9147270c45146239386188a4efc9c313bd41f64e191b0a0f7270c94a507593864c82558c9c3156141964e190b2a0af270c910505593864b22829c9c32385219e4e18866a09f270c8cd4feb93863faa826c9c3227140ce4e19110a063270c8194f8d93863e32810c9c3212940764e190a8a02f270c84750159386405a808c9c3209902464e180908053270c0144ee193863b82771c9c31dc540161978a5a9ff33e744104ff79252251e4a38337147924a6197833312510396351869101c93fce037829a8a2719a428985ec95ff2bf42b98afe9fdb2d642b98b5a9fcf0ee48c94fdf93864e6c0b583c506321b0a48ec265123a056a7ecd1251b513f5e30f8da89f9f270c687938b00513efe7ce86209f6f0bd40794f9d93863e7240fc26100de0db44e188a300520c6440f4de79386389485a82611a1d2d1e5a381989aff270c740826502b616c430e893f01a532fe4e1806f1f6a0b7c17090ef242e065a65ac02304c22d1a657c0b723d9044e06381128fc71f8c08947a7995e33ac2728ce883b333346bf8cbe83a7089c2b687a680f3076403c81d2995732ac6f08cb50472379a75ac3e907213ac624c83c89c8b3afc72285291d6936c67588db09f6b01bc14e4faf80f201327cfc1a303a13e062da88349ee716dc2f54ed389ee15842884e6f8c3e343c72cc26d0645381613290bd064218740e18fa3104131962178ee49803188418d93c897f72fec632857d18012fee2b8856717f5380e28f8596979b187430c861f0ab22f347024d6f8ed64d4c2f64d3da3f2491269dc7bf08863d924f9c50303f614824c1c9f31305003e007817d02f235ba007c00f02ee34ea694c59b1cdd302e6a781811be92fe6605857b1a5216145fc4c0b9a7a4f6c6054d3d8aee34a22a8ce0309ce3b4a13dc087204900f61b4803d1e4d042613d8d3c807b015472c8109007a0da47b385511e4a10b47b580ed040e00a27b5d0bf1ecf481c1c3410983f604227a6d2c314793d165ac8f43865e298a698c05700ba34c2789c4a7250d0236272808c8ddf16043774a07940e0b4c5e0439587ee0e52598c5b9183d01961f383d508123ed40324367868e2cc21a5c36706953ac6226844f1d613b763108d0f887a10ec01440d98c36036249bc471151d24ce5bc832f1501249689983ca8f430fb42f3840e8dcb343c41d45d3924e249498a82650ba624fc17982f50dca056c3d091c28ba7249c49293150dca20842e9815b04ca1e841aa831d06420bd4179816f078e4ffa2e9c5d50ba624cc90e46e5a62a249c49282650c3a141418e893f12660d5490e82c70cae24dc9368933243a4c54493892504ca1e848998821126a187449f86e51f1a1ea2648c2c9192124ce49385e1126e15b449984f505b23b742f687630e924cd44914edd8b76486a499c927124a4c5441085b5126e487476e8935126617b43b0873d1ea6083c78287a89267249498a815b0f420b243d4820f1ece49b47898933078e4a5276ed315124e249490e8d250b6a0b642f6875f1dce486c945892292674c544928f130c32187c41085b502b609947a283211e8e0b1c199832f1262248c1db921b0f564a2c3c4871f0cb224cc76e8f429e8b0ccc1978931124a0bd430c861f02a2)) (q (ReplayFast.packedGroup 6 0x170c99a49598c56256452e86410ee63b9c4948b21065e48749ac921a9643222c2a6895912523d7c547ca8f065e18ac52e86410ee63b9c946935925052a3e3158a5d0c821dcc773832f12664d645424981865e18ac32087731dce1dd439e91a113024d6455949818c5619043ba873d23422602494c65b12512566547895915d7478c2438ff6951f24a44ac862b1116297431f8a89003e295e3208a5d151e295c5be848716b92a3e5bc848716b1295e3b98ee70ef619a42dc8a57269d2a26494888b14ba18ac32d8ef1175e2eac32085b90ef61ddc3348a57897249fa4acc9290a9a222c7af862b14ba333c90d8ff70cb6256480f8eda9253295c53288e5091a24a2532ca5714b323742468ff694af222c2a68f5f14ae18fc8df4a57911615347af8eea93a73bc4575492f86522c82449d2a7148911c6238848708f629d2238ca5908e2295a2a6c9d30a9a222c544892f151218ac52e86410ee63b9c53284710cb6224c547492f91ce0ccc7fb847b125d2a26881848d08f62a222cdcce719de166c6695005a372014c14e4f29a3de165441c4a6594ca196c5408893a6b2224a532d1af14ea11dc53c496d81e225b24e9c32f0a9b15344e991e308e234424e9c9d314ca153452e8ff7070218ac320877b0cd2333c90d89591db716e48bf4b9d88562d3a4e9c65b13a529962a68a6496ab13e47bb49d38a9a274c19b923724052d3619b894a93a7291c23b8a4291fb078c87791a31eb9153676d888b0a9a239e0f180f1032643e487f8f28919b10bc4e9488b9116239c249888b11860cbc5ab888b91fa222c46648fd9116124c4e448db94860cd44d848d991fa11ec477488b91b623644454a6594ba23b63158ef123d1239619991fc91bb45ac4a848d991b2236c46e48b7916e120c45e48dd8c56297432087731dce18fc1979319117e007c46291771191236e52e88d911b62374245862b0c821dcc773832f150a0d0c86e865b15012376248848b065e29e246dc4930c56297446c86410ee63b9c46d8a2711ba124c32d88e522320cbc533924b25152396249863f065e299246ec4910926401246dca5d11b2236c249922091b7124431586410eea1cf419791a11545236646e8b4d0c5629745aa865b11d219043bd866911ca0e0446d88ed0b7245fc46c4b5591c6123446c48e59de223925a6cb4d0922124c3158a5d16a2196c320862b0ee63b9c5ac85f721ba2d725a6c8dd0922124c23f862b14ba2e74320877b0e962d4432d8b59169a1dac88c8b54973b48843158a4724622e72910c65b0941239e64e88e6a42f098484048cd919a0cbc45649f9a5e627e4506488da4762832445c88b1119484e27e9372a40b071c5fb489986620cbc44c520191360cd445849e985a627a28ffc2d5136147ee87791f79f6a32bc7f9488b865e222a446c88d066e22c28f9c227149547b682990ae91170ccc445518b842a084c4bb49d5a3160a5a482c333065e248a1c9c40713a9038e0718393120925664ac8337149d3dce2038f72a3d348f452451db80d20242490c33306622482688ca43066e25325fdcee104c2477a5fbc959039a25ba3d0c4fd1a21128631f84a08c6b2fdc5fd40a7814e1e82314c6290c6929fe04a8a7e80370fac00d4dad814a36b24eec0a513b91ae604e86b8a273110c89c41df89a2077a785c2b91e152f3e0128bce9a63016469842458c5e0912394c1a90e512d060168b40a21f16244b4491b886a246a0c8c2f503211a661648698a093028c88740118346004200dc1a3003536b61f4904893bb068c9f249cf93ba273a596c639165927e619a899293bb27e46d6848d13b9227644e833111bb2374245848711b1237646e84931695237e24988de867326bc19c894aa39f18841b784430705237e23d88dea39b0e642ae4fe59dca436a5a9c02507322d4a4c3c47116ed25b60f1896c923f3f9448f898694f74a4453d51c3a36e4af452751b7864e46da8decb9d065e2a8a7f6cfed16560ca45244c6d8b7231b24b6c96d21f2064a176c29305d946ee9c08620a363285c2418a12a35f120c92051a98c7e43b28d3c48315014696937833725a9466e49f8c650645464e0a780c7029936966d2812719c5461e2b99252941f283c97589529a3f06ec7d14ad98c3e18648e88d1e941741ec3bc8a0b15b145e60fd8296a1c74cec43b4a35946a292a7dcc32921c505a60b48fb8a0c705a483184b30c3e2802831c16909693b8e7c6828d127d2b6650090da9347268c56c4b53886e416a512c1c3037e11a23accd77144a1d644bb4affa6a23b8a52ecaff22f2418c52e855f107248aa52ec58516a60cbc52e51798b0a4ba288cc4fd0c7634f6216837f1a793a3e1499118875b3a3c67483ad1d31449663a90be95ff2bfc89251778686437257fcaff0c7e007c831c5851fed30be831895e82cf343c0b384b495ff18fc8bb8aff094215fc2438c2ea2ef18fc2bc84a115ff196c57f516f90b215528adc0c720fd453603683e4a24b4c941979124a29713f48f3914986d239a2892c5852249451e68784aea2873b845805139819a03da895c089084144962c08b58864b08d41924a2d94860c9c5165123a6f6290a88ccfe10c0d445e30e9116a0cb0df48325117a61a148288ac14b0b9a0522688c5011a21444620b8090a0c70cdc52d4fed864e0cbc5194fe5865e261a03bc0770179) (q (ReplayFast.packedGroup 6 0x124453c4eb3878a382c0b290632015390e94385b29aaf43244514d43a5fe044417a831e97cb350c2958d56929f3acc2958e428a7314e48c38d8908ee2f9429c8563234914e64658477129e14e46c450b384ca1ea420c8c5320f642cc8404539a4364c54929826518a6403c29c833b228d403e98a85b50b7644a48d24941866e0cbc4a04923941a0ccc491494fa62a196c881900f065e4c5432d91031196403c6c4920308ee453419d921b0f0a12f44a7514d84ca314c8a3d07b2149403e8a786410ee63b9c6c4921b08ee451c2e98477148a403c506514788ee174c523510388ee232c98a8afd1b1143ee13289a6a19309b484049a18c4a18ac4d0914ea17744448a649a1866a26827efc5b522512bf61e2815b123a186c7ef495d84ca44a42ea89a69197232c19788cb08ee174e19985d2919715ec4ae83371196294a4aec95d0af6232e775820f1f5a232c3ba449d8982127254dc5bb0ecd14b692f844b0a59234e27b8a9a913f2bf444f47678ace234a285c50d0ecd09ae285826a8c53111c3144c538a16314a783c0a51e0d42ce05690b2a11b0f240ad501f842a232a807c7e7241e0cec2da8f94941316ec8bf49fb8af616044fd49db854e2822238c9db066a11c2601c2eb23d6300a794cf5f2629330e8299146997b0dfc79440658136019257dc327147d24468bf931d0b6a423247dc91108fe11ec47d491195f62442407c80f198632f25e2c0f9029d236646c849317893dee13691ee9cbf4cac7e7492188ee24847bd85f30c7e397c5474ae59c4e08dc72e492192422b92547c63f0cb924862f9863f08ee0c1c8538a8f1c262482572c4770c7e17cc7bd84ff214e2a3c18382e5011616547a5934323723c34058905300522b9404490bb06da14ec60081949ef717cc31f801e9cbf429c1bf84ff151e222c7bd82e526360bac72f81e500d246440144921869e401449089749f4f053c8c980f89ef70c2c02a808a9de3100452a8a5a9dbb0ffc4b245f38c7e11dc98a8eeb1dba3bc41c090a7219217cc32e4edd88ee429c31f8eeb06fa13fc98a8ef1078a483408b82630052343c25a80d51dba14d431e4ef188ee4c5427f8d890aaf09942ab438f868e17dc1c789a2852b46e402982949dd711dc98a93fb1b113b6e31d90909d5b053c0a581b30231397e131867c9c8314f479d90ba8be717cc30090bb219e0a72490c9210bed388e15c82ea9c330b94045497592ea38626ced259095a42ba6c9d01b1e820a626b2cee524f21192661c80f1b26332a5cccb6917760ee45cc4c31986215dc61c4b338b6e0ee49324b0fa74e4fa206cc61d01b1256e587934a928b25144ad832d16652a4e30a8617152623aa4b1c4070802258a56ac263159d25161998327128925c62d785b10a160f22475cfa7004212c2154cf9d055200a219ec33d15aa36720e3c1c711d607344b848eb91d6071c4ad4c19980e2f2c1dc8be8982f4bfc86d81bf063d304e2da919c966342844d3c31d127e0d5244acb311831072e0e5889486570cac4d34b47982e48ca587cb0f168d2cfe6fa81251b552c562668fce961f01d4043817286570cac1988b3295a306d49d148f38a4e149472042758a1609d4629433d967e2e9c19e8b14868f0d1c58745a58c621944479878a868f16941a38ad1164909ae1358c52961330e42dc8c3a959f4fe414b4a65899a330a490c7fd090e209e5848827067e0d0c56749158b6629942d6433992420ce20e3c1c9038e2e920e5c915039623aa581cc1316060d0c5b04d298c32187c0e190fa98a70f0c2d94a9589b612c22a4ca950a92314c25d8c4a99eb3bf41ce4cd38786410a667c4290c25166e2cd9188988321a47564c2988360eb2606c3991799302697f819497ff1414388d1810e2200a25fed1d510752f7e282937297ab00941c34baf8292406a59cc5d1176e2ce49c242399c46390c11c8cf4951f4e9c34f913291ab16e446a490d951e331a43dc90d10f52bfe0938d9e95d72bac29385291d3d2bae71a85251c7d2b968299042951f38d41d38e38951317742d74a65858209ba52ccf0514af3e742d7421f8a3e087a50ac0971ef528167038d3f050638a22cdca05047a166a502ce5f1a5239da4e9c28d140924365fe890c930f02740eb49298c36185c57f43ad875a24a24c0c5b9106925b68078d6492b30e0420d492999da3a9c1d38e9c921b2ffc60645d98576176247ece9f1c7e14a475648ed91da2f7c5ea846d17dd23b6476922308de3102476d1e1185121ee43d8c0891cf124c23d890c919b03c447e488d885e23343dac36b096915360b1802888ef153423b89c9090e1ed2445cf5f11cd1ed63da8ae288ef222c2a68477111a18fc7af896c911b241444644778a9a23b448288ed0a9a11dc19791b088ef23b44458f5f0a9a0cbc50a8477142d23b62a6888b141a48ec574848315c63d7c23b8ae488831834220454d91da15348c248ed91da153464e48ed8a9a23b44458f5f16ee121c5ab48ed8a9a2e1c23b8ba1111618fc4b689868a9b15344ac88ed070224a454748ed9252153452e898091bb46e4663454d92b223741c08aeb1116256446e854d14ba29941c0862b14ad237652e8a8911d9153632d854d12b20e0431f801f11b9253e19b894e91bb237424191e28a9b2974445854d13a6196c52c49d38c563d7c32d89d296b31cf48d04b2189f6) (ReplayFast.packedGroup 6 0x10bc30f861b0baa11f40d8816f0c462b0c93d87808bab196432b8431085e187c77085d50f5a3e8c7f290db210232d416b45d58baa478230bc2d313dd0a1e2188433085a187c30d86170cb207b432b9107032e05740f887970112324c21882869927176c16b8ac300820a725adc4310c2e10b430d85891cd210cc30f8041275124966078b5b067e2cda3cac36b07921e5449286570c0e007c1b5906f210236224f4c217005124964f484ad0cb61fac1b58925216a42b498a4925992644dc1b585fb1249324e1b590a7079527a664989e90a41324e27f91ac93d317ec1b583cb09fe16bc83a91368f2b196c37c90a723aa27a4866842f18fe1e540fd90568f2b1be41b584ff214e4754866842f13d231fc66c839b0f2a358431ec6570c7909061208c9319fa08fc6654c938492324a120ce8319b609047174d618df213fc85391d5219a10bc4f48c7f19b218649898639003e358401181fd063a05b26b0c6f923aa433421789e920ae31fa66cc6210402035482949e98cb6107405a90a723aa0dac27f8cd90cb6136c4f490cd219634ec30c921322b2475486690cb219a33642fc836b09fe195c84785af041631d488e4cd9a3aa12ac0db85f91ac133266e68cc9049209047164cc999b208fc6644d61811e429c1b584ff0b5e41d489a8291032a3622699c0c706de3d92690d18b149208444db4cbb88ce11a421a8f0097ef0a6c14e82b51aa507265fb81c9240a2e8a5dbcbb708ed256e86584450866256a139c2d704e52ede5db850f04d640d482a4caf88a63cba1afccaf06be0d646fd4caf9bda0d6c73e4ca5a17a18740ad48b7878a22dc70590630c3613ac8df4c9589f23bbc2ce87210e461cfc38185110bc60f5a641cd2504ca314c840907b058e43ea4f0c0f103c60662484c45908a6080204cc099112123a607d8d6a914f0c5c88443f58d261bb422883f51976212a44dc8e9114e226a175c08f05d504866b08909024204ac64a49099ac2242464148a785b20b4c45348e391c60b6416a89ae91c727841698b78919f245c467834311c523a616a82d311d1326e6908db085d7021c1754c9999e20e8c67949d793ae47fc5c44c218f2e023c7844b3d967a3084090812d193608fc64c4c21824204b4652447d88fa0c7a604d1c7079127a6044841c93af0b644f4439387260ffc20089f687270e4c4eb4c038702248232fce3507ea38ea06ec0e301ba16ec32f4bb584c23de259cc29b195e0a72007c00f1b82003c6998d68966b20e4014495f92be258c4b747db84021f6a56ec37f22852b6e2b58a08957713fc5444a95a2220f92547c4ff24191a1e2dd8686864b07ec1924979842a084c4bc498b85b20b4c4c549fb842a230a3b2c5610eca44f239ac7351da5278e1bd91ee93433e6c7694967976a0cbc55d48a193c62dea44ecbbf065e2b123edd15f159d1a262178a948ba32b342aa452da496230a285c07d14ad11c61318e5e88c7098499d44178e8e1e24296426b8a72105c135850f08c6181459a44638c7e0c1c20b826b0a7211dc2878b350bf63b7c3008f8d12ce0b8403791ed043a47747c1823a882f09ac23b863f0a1e105c2af848b0c69105e29c847704d6118c31f84170eb2142c30285f908e20c347c18ced1cea18fc186850f0442090c70f447188263acc77b84708a1709ac2ff84628917141459c44718b5a16c493d862322ee3e72231c57b04d6196c3ac863f0a7211dc135850f08c611c42c993850ba249ec3ed8287091511c6231850f044218fc183853908ee09ac3ac8eb31c3e260c238889d06f6355a231c50f044218fc183853908ee09ac3ac8eb308c6164c70f898308e2355c11080270fb608c42fd8e4688e33a9c4cf8da120c23aac30384e500fa37d2231c505270a17448c3927b0c450a1e83d8f7b134d09ae23b85390a1e2a3c135806f050e13c4877819501923e7468a8b34850f464c85783c5050e3cd410e8f9d04c63b7c0ff8463231a4c6c6018bdf1e09118e0378add203a4c6c8a34287a15e0f1403781e3050e3cd410e81951dbe07fc0de81731e8e4292135ca8f0a7218fc1358463082a22840788f5f1eba10cc78683071d59118e287826b0a722a3c231863f1ebe4e1c7ae828723d6128430b861f1e1a0c1c344896c84eb43b419a89fa84d72274547826b0af6143c31f859705ca0c1c1108e751c3e1054786824319d909ae23b863f0a1e142c13a87db18a609ac2ee93a70b2e3084238450b8a7211dc547828703c6143c110875922ee355c83d8a0100520d54161850a917301bc56d90ee9143143c54784a108f6124c29c84f109d622844838fdd1811118e28784a1092611ec2bc837b151e11dc29c89a10c821dd439e88a1217e10b445c86b709de118a45cc37b09e647bc8d7802309a247f41f0819502e6468c83d8bde914322e445051fda56646fa8f4c2631fe5478613689a6a34741ec8d1816121b546fe1f285ad0b6601ac70451b182c20c8a8d7c3c5099e0f9403580910dca186c7ce81632735468e7ce8a79205a355a1e1c3c30051464e03791f71fe63ed4877819504be098c92c80c905d647141f24a359f7228d28c8c7cd09064cf28c3ca7922ef05840758192a2d709b4544514fa57605ca8a3d18d1f6a098c10e5103a07e3d9259ad18d1f6a07f410e4a798fb616bc1368028916f0f146d4448b8c7e2cd419a88b70916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38e471d83eb0cca003469f80a9015a02ac7159107198e378c1fb8e390cca024c09786e7806a1c2c383866f0022000c026468b8cca0fdc71c8093081e029c79f85e11c7e38f429e9058801b0fdc71c8e3b07d619940498057001a367c01b81ad0e721a2c383872f08120f4c1ea8e371e76126422684c6801b0fdc71c8e3b07d6024c044800d1bc602c43738cc71c5600d48288e4f20c2370a883c0a721f73cfc71f81071c7941866638e2b0cca0fdc71c8c5f20c230b4339870f21e3029c7be506182364bfa828c66507ee38e438380a718be3df60838e3e9063331c01580351c56015c1fb8e3907d61994049808907aa0194204827904fe1c1c0458e291c9e041489a8dc3063238ca006c05707ee38e471d83eb0cca022441884471efa1bac00880350002003466380b31c56406471b83d500ca0ef413c828904fe166470390a11c513df633283f71c72024c383840907aa3de680c8e36906338ec0d1805707ee38e41f58665012620c439c871b0e0e126420483d307aa4142418c1c50cca0fdc27988308ccb0fdc71c83b107460ebc6638e351c7a02cc05480b106d2041c7158d3f1bc63c9471f85e709ce111c15386651c763de40d18f2f20c2115c01b8d9e8ccb0fdc71c83b1198e02cc71583a31c6a0ebc71e81071c7e0a9c1f683691e4a111c0588de309ce02a469f80570bce024c04390711b3e00dc092819f0cca3df481783d5215b35d4847c7911c6d3de61fb8e390762331c1d18e3506d241ec0588de309ce13cc7bc833d1c6541861fb8e3907d6015c04986650e360f4c1ea849920a33cec71b4f7d83023df46264f79810e022483d834c87f30dac83783cb070a38a42cc851f21fa381a1fbc093015e02d469f8cc700560fdc71f83f91ef23e6c0264f7987ee38fc05a8cc71f363de2813c21b1c513e6e1da83ab1c7a041c71a4f7987ee38fc05c8de31ef2068c0d08e3b1e8e38ca7bcc3f71c7e02d40578d3f0172378c05d8e2b01263de47cd90268f2305d40bc8dc301921e42813c66d0cee19bc66380350df23bdc2d48e29112229fc32f81790956370a7f2cd6710c609e413f8e07131326247144f9b87ee38fc05a80bb06e2213c67b4f799c6e3e6c7bc8e348e5b032c066872c9f3719ac37683f71c7e02d46638035015e34fc02b80b91bc602ec71583ef276e41242918e330bf240b27bcc3f71c7e02d466380bb1c56041c62f43f9816a331c05c812f1bc50fde05d8e2b054e02d46638035015e34fc01580570172378c04983f91c6a0fdc1d58fef0cd61bb439c81a3033a067c71d8dc31b3e022c0678f79088e117422a839106c63d927bcc0b50172021c6d94e83822635d26b2c7ef1ae90fe642b836907363bf405d8e2b054e16d405a8cc7015e34fc02b80b91bc604bc1fc90711b3e35941f98e3707ba3bdc37c84cd0a0a106c2aa85870709359622383690c8e022c05f890900510fe605a8cc70172378c0978447017638ac1538035015e34fc02b8093010e38ec27183f9034640bc38d817502f212646b28dc29c5b378c6638123025240946ba4e2393e64d3270bc7070d56027c27381d705b232a26e9c06f232a0fec4244d9d82ca09947114cb79a1e374c0144b3b9d660b5a489d17d0aa911c623882968f2f070426d45d984420b9470b4247848e176459d41c98392244a1e8c3d121de199c064879707a243bc33380c90a9a38bc1e890ef0cce03247da8cb706fa00a41308f78996f3ed415a83d10cce43bc0648cb71c5e3a0c0b28d9d285132de1e890ef0cce03247418cb71c5a3ed4832864300a60df401482610406425c23b87fd060e25d27bcc2eb02e538b61e890ef0cce03242a64cb787a243bc33380c90f2f3fcc2a6c37d13d10f461e8867d0a9a0f4427f8e830f7e03ac3cb8e2d060a0a3481380ef0046147c4788637196e33da741c37d13d247a4014454d86fa1e5c717854d0cb91e5e1e8867d04be40722a6c06f032e0f441c08e2f09fe196474180cf01ae03542e686210c7219140a5847287a301bc1e881db0f2e0f941be8f79032e3e6c10b89e902c215327cdccbf23ed3de61e8837d01d62cd47bc8f7b8b1a007a7bcc3d106fa03ac74147979ef2195c3cb4f79803e1e5e1e881e324e90f461e88797004e0094780c4f123d91e5e1e884f100de0f943cb83d09c5b38bc8fb479783ca077484984ef2656379c4f4922c87a338bc32e8e2f0f2e0df41e84797a15e02e471643d19c5e3a0c3cb83d09d0727a48fb479780de058c21e932b032e1fdc0db80cb0c721e5c310851d1f6938be32b801e8a9b453c1be854c9c5b108c8574e25a63643c2711ce051c49382e79a85fb1ff137b612e82989b9b4294132861d15111c5631884bd25bd110628b87150881357631785b91ab935a604e902e963b18cc3168b1c993335a464c4dc189560f226d8c8bf11920ba44624da180b641426b4c3b107563aba2e2c5c50779358624c84d499fb030c24d872899b705e46a74c0d86fa2482388cc0d0e21334e0e19032999718dc94b4cb5a74e44ca649c4ff04ca2084669908120f625748164ac38856130483649efa07e0f222abc4ff1c2609942ab811727f5152e31882ff0a963d8a3d6c42d0c7211141bf8f270f0d0b1627e85890c6e39a46df82c51e4a49a23c0d03f2119175652e9248850f267c71141b18362441c6c441b1850e19642188433085a) (ReplayFast.packedGroup 6 0x378c1fb8e39015a38ac04388571c6a020471f82a704b236cc6cf408187ee38e442b8e3507d2026469f807f198e02ac6f180ad1c56004c33280811fde000c62f817f1c6605ec32d811282ff04bc01a81a12092385a040c3f71c72215c71a83e9013234fc03f8cc70156378c09784e7015a38ac0098665012619c433986610e1e3cfc6548e3d0bc2044c0408e328227021c8f5902d27ae14d481184a9138502660bf8013011202646f1904d1c5601fc66386650226359c13c828904fe381c714821b0a3e317a0d4c3e71c6d044e00980890132378c826807f198e021c08d8aff025a35d408980c708ba11541b78f65011505fe00980890132378c8268e2b00fe331c33283f71c720f4c1ea8e3706d637046e181a9051605fc3bf41a980fe331c08d8aff025a09ec6ba409980fe331c01580130cca0fdc71c84e71fde04bc33686710ce619dc330870f157e370c0d483d307aa02620d4c66507ee38e404980870fde018c2048d7507ce423a0c2c7911ae901fe03f8e35016638ac009866507ee38e41b48f271e4a32bc2298e3d06ea17a43038f4480ff02a469f80570162378c0598e2b00260fdc71c809300fe0f4c1ea8e3706d63c4c73f91d51b8212646e18179033a06145ed81571aea02fc0628fbf1b3e1174099907e830b0fa401d84e70d521a94340870f01061aac63882d103a901fe1fb8e3907d202c46f180a91a7e004c33280871b5a1c2c3848f8f0df619dc3f78d7500fe00241c88447089e367c099811280ff02a469f80b11bc61fbc6ba8093010e018c03f817502f212640acc5cb1b8504a66e18099a78e38da03fc093010e1fbc0318c4f2159006e223921480270fdc71c8e3b09c2004a00cc4e11c75004e1fb8e391c76199403f8e35002634fc0948de3016202dc6638e2b0056006471b88310596019200cc0b1198e02dc715801b07ee38e41f58665012600642048709011619dc3ad827904fe262200cc0b71c5602c4663805700760fdc71c83eb0cca024c04383d3030a38a41b591d505420f2c2cc80190d8a3e5c364866f0d06472c61681a91b3e046c97e8dc2803309fc150836b0076095487e81f50032381c829843d02b202640d481ad1b86033c6cf41599f1e0e4462f844708a241e47308d9e8253006c02b803b07ee38e41f586650126068c0948f0700223e443418707011a3e5c2048cc707a60f540598e371c5617a41fc8e3c8253006c1fb8e3907d619940948cc7016638ac15282a11c6638a40ac870b0e123e3c37d867703ce38dc1b283d5242a17d41dd84511b8612646cf83191689079e04980890b5206144318e0703fa428413b827906323df4033418587a60dac83741598cca0fdc71c80930812103c79f83d307aa178471e853b1c6d04a600d83f71c720fac33280930056023433c870b08120f4c1ea8e3706d641bc7148285030a0182046c02b0cca19bc7f7401b80760fdc71c83eb0cca024c71f81591c5602dc0598de3198e006c71b836507aa1024046870b0e120e5437d85c4803738fc0ac8e2b0166331c05b8de3007619941fb8e39010e079c2de8ed90e161c1c33783950e4e30b42e4801b0236048c09484471d0516f60ac8e2b016e378c0d180b3198e0fdc71c83eb0cca024c2de85c1072a1c2c395840909920f4c345c49923a90e5633280871f1e19bc1ca8c73185a111c6cf811b02523a0a0f3ccc70056378c02b83f71c721994008866b1fdd056602b803b07ee38e41f586650126021c15385e7014e3c1c38587071bc619bc39c8e4f016206b46e18cc71b3e30b40678158802701fc71a8e3b002638ec71b83650156378c0d180ad1c5600ec1fb8e3907d61994049868b1c52079c448468b815a02a4044808b0522428410d851f137d004e0558de3034602b4715803b07ee38e41f586650126004c33586730cde1bb438788910d1610240538e2906c60f4c8378e3e802702ac6f181a3015a38ac01d83f71c720fac3328093002610242078f3f014e0f4c2f08e3d1c7e14ec71488910e5a3e3c345453ba0de368c29d91c68e5b02ac6f180a9198e1994373c0091fdd1a2e33283f71c7202b471580a71c7e0fac049840f0bc202a4663875d0a464162009c0ab1bc602a4663803b07ee38e41f5866501261c2c3838f8f0d1600443738e4f0026046c0918dc30722111c405468b815a38ac0548cc707ee38e415382a11c7e38a42d483e10796009c1b182770eba148c2e7407f9c7641443968e3706e201fc69f80ad1c560a9c1508e3f1c520f84837407f9c760fdc71c83eb00fe19e433f866f0e1e1a2c71580b701663594663407f9c7641443968e3706e201fc66380b3016238ac6f182a7054238fc714906f0b520f4c79c88630fde381c6ba93dd03fa00a203fc72d1c6e418471580b700fd41861b882a7054238fc714906f07a60b2c3ad407f8e5a38dc03f83f71c720fac33280931bc6359433586710ce61c9c330870f0812103c1e98f3b0932131c26484470b824e8471f8375095a47947bec1791b8535966f1802b0cca3fba396c3f71c720fac33290610e161c2433786770e5a38ac05680b7016634fc6f18cc700563fba396c3f71c720a9c1508e3f1c523df469f83d510c6381c0fe810718be331c058872d1aca378a396c3690e5a00a27bec2c901523df467b50618cca0fdc71c809308120f5469f80ad1c560a9c87d505187ee)) (q (ReplayFast.packedGroup 6 0x44e0018c2d0ce21ac433586930102125471b84e709c2378c71d8e611b8201fc6cf41058896113c71d915b1b3d02b66aa8d9e806700cc000841c814f3c3466340998476180c045408d82663be2040c3ab00c901fe5538dc280cb3fc4616403386f600cc07683d307c60f7471b806500cf000478640659a7e000c0008cc700ca38d41d5836507de30b433586ed0dd60e4462784470896126426a8e3a80cb3bf41cd84230bfe17e48b7403380023be421185ff0c0a33da017c0511bc5004e32b8f4480230aec80040038006378c08d80011f06331c57f812d0101003604d840b00c5001e1f683eb1c7e20f471d4003823600040978f83198d0006043802f000234fc0548033000234fc0548cc7015a38ac0018e3b005e378c1fb8e390cca024c0068e29000e0a44045400d806a068c27283eb00b60a846358f070cc20b640eb4007800234fc0548cc7006a02b471580031c7600bc6f181a307ee38e427283eb0026187430c861f01260224104826f18020c546e18e3300b20d749df4001800638ec0178de303460fdc71c84e507d619940498057001a102438487070e1a19dc330800713ba0744031811b000200ac0088cc71e8238ac1668066800f01946ba802f1bc6001c043817502f20562032c3f71c72000c71d802f1bc613941f58665012600c40c0800d0cea018a006c00707ee38e41e983d523aa38da003c0030026187c24c84b1000e05d41fb8e39000638ec1f58013010e0354700816d1c660c6c0d78e29001a34fc05480ad0156331c7158de318d613941ae8661130e00ce08d8e2c801b004c00381751c0238cc06a808702da0c6c71480031c7606bc1fb8e3907d6024c0068e2b016e02cc6f18cc7006a0234844400d8026001c0ba80d5010e05b418d8e291c0238cc15780031c7606bc1fb8e3901260b2413f8033198e02c46f184e5001a0d740c081d71aea046c7db403387ee38e4009861d0c32187c0228035005625ac03f4007800e378c017c0b1016e00ba003c3f71c72000c71d83eb0026024c04384e50346001c71980331b3e0194263872f0d6604940e840658006113471d4007800638ec1fb8e39000e34fc00689dd06ba38ac05991e5198d00360018e3b03460fdc71c84e500ae0fac33280930d561acc393870f09923b64204864d0bc20f5471f91011c6e16a4157800d0e7200ec71a400787ee38e40018e3b07d6004c0498087015202b40558cc71c56378c01a84e5000e00cc719835d054a2774355810509e6206a019c0d1034632b42238111098e046c39786b303a1001e1fb8e39000638ec0558de309ca02b471580a90cca024c6cf81230d6a1abc35586b30cde0fd438780a721e238d2001c1d5198e02a469f80b31c56004c00181131bc60a2c33283f71c72024c04384e7006605d40bc81851b8638dc04c8c8507ce0194188831b0002001c2ad8e2880670a140ea8cc7015234fc00980030226378c14583f71c7240f4359870f03ce00cc1b4836b1c6a38dc1ea8dac83cf0fdc71c82850226378c0098003051640f4356867709ce075466380a91a7e02cc7158093208a018c0f383d506d638da145c1a1033e38cc6568d9e806702a469f80130c32187c01980311c0e35d40658b42850b044c6f180030026187430c8087023604943f18d9e83ab044c6f1800307ee38e40ea8d9f04ee09ee42b8e34830b06040c24277889e1ae212dc25b1b8507560098003010e034408c41138006004c30e8619010e02c46638113011241347158087204234fc0588cc70026186430f866507ee38e4616866b0d8207541e983d51c6e0dac6e083cb1b8616640f3877f02fa35d406580291eca082470390fd1c51079e009808904f20a2413f8e071c5207fc83d826e83ab1994616866d0cee00ac00986190c3e024c0448d6710c6018c13c827f0132381c0ba8e291b8607fc814826f02fa41ec1bf8f191ae9044e08d87e315fd0266009861d0c32187c044827904fe044a001c3f71c72000c1f48e35013238cc1b480130cca41ec2fb4113980238a2053ccc70cca30b469f80ad19ed02661fb8e3900060fb47a38e3e81031adc6ba4003933e02240018de301624134017407f9c6e3364045402f998e38ac0098c5f011607fc7f140039c6600bc66380b31c560d7415281a1000634fc33283f71c72021c273807f023604ac0928d75204a367a03fc05710122852017c1a1000634fc02b8447002619941fb8e39012600d401584e7025e00bc7f7866b0ce21a4c39c8661055e0d0455f9013228a370c0ba8d9f06364212001c66507ee38e404980a9015a02ac6638e2b1bc60d740d0802f000605fa017c4e7025e3e847f740138cca0fdc71c8093002601fc66380991a7e02b40558e2b1bc6139c0978081022600bc0538fef1c6619c41ae81a12775044e1f683e907ce38fc71a8e3708a611641f091b4814f020404c8d3f00fe331c0558de3025e0fdc71c84e7015a38ac3328093005e3fbc66286730bc2179c2f4870f1c7e38f4204902d07a6454c29a402f8102111c04c8d3f0156378c03f8cc700260fdc71c802d005e35d470380a71c7e044c71a86b91b3e117422a8d328227026469f80ad00fe041c67b40a7800a00240018081088e01fc66380991a7e02ac6f1812f07ee38e427380ad1c56004c33282a7014e191c3858d9f1f1e116c1c88e34810301fc04c8d3f0156) (q (ReplayFast.packedGroup 6 0x172c03f40f5819a331c1b480011f0604cc017802b01f200cc79284eb120d0336017802b0066033471c865901f20674209838101e906760198001110103360668d3f005e0da40158033012a0f4c1ea8e3720a63cec77e80f9206a3c9488c8a64812b000c1d88c2d0ce61c3c33886610cda19dc04a802b0066137c20483eb07da0f9c71d8e3f1c6e3f4c7f28dc31c562afc0038de2819b00ac001800100e201cc7f083e107a638e471b83e700ce331c05083b1008a1c2c384866f0df64f640268e0700123ec414883bd19ee041c2cd402f86d2000c00080bf018e03246cf8dc3034a00bc69f818502061a7438780a7008b00ac7f08e39000201cc01984df01420ec4062402f86d2031c6cf80c91b86069406680cb017e00cc26f8003030a040c34b8f310d5e19c455f8de300a2331c61683b51e5e38f2015c02b1a7e063c6f1818d1b8606740ba8033000200bc1f18063008a06a677d8cc6808b38d426f8003013a074435786610cde011470383ab27b101167ee8b17052213ac7158e290cbe31aa017c001014e00ac69f818f1bc606346e1819d0066137c00181751c7202940e886b30e1e1abc3378045005e4f64703865b0cb203141768e0319ed03161e983e103521022017c3b11c7100ae019817509be00bc66380c51bc600ac71c83b1025302540018c2d025219c471d86611f3d00ae1718dc3018a378c0178cc7006602540ba84df0006000401580631c6a0eac616866d0ce219dc33081d123ca068471d8e33143a40441a0ce2914fe38aa031c659121e007c20f402b805602541e9806309d619ec71d866123c90b8e062805f253d03160178175006606240ee8dc3018a1adc6cf41eb9c720ec466340c58006069406284ed1c76383434a86a1279a126424d8ef71c6d031606281a5198e025401a8057000638e4171869303d6040c1f483e7088e3de471a42e39c72331c001866b076230b20f5c1a500061a4c34087391f0a444c14f834506220d34719402f805e0d0471c803305c6000402f817509be000c0e284f3032a07ac71a83a307d20d240278d9e8693067c35a844f04de1aaa0f5d07103d603c47c1434180660b8c000817509be000c0468ef900a2367c0788de30d6a1abc34b83411c6a0da40f5818500fd0d060468d9f02ea000c01984df05c601446f186b50d5a19dc3578697033e00042278103000a018c1e9888085c7026c04b8e391bc6078c77c42cd985a025482f42cb8d560b3c0eb42a1853e0242145c3d51a7d0a166a98e2a84df1bb43498391002e040a0bfc0a500060004038807307a60f8471b805d07ce102438587090cde1bec7f793d90012381c1de8fb105224624715901502fe38ca094c0a5000600ac616866d0ce219dc330806322362afc1e98128841338f41c68cc700063e3c3378c2d009a34fc0048cf704761d748358aea824b3ecc11d40f58b2e2fe471e40338002082471a80f5006638ec225826e806700cc07a8473041238d40928e390746325c22787971b3d049626d87f703823d0a07ac447050a082471a80330006019c66383ab05420f4c1458f31059638e41f482cd0142378c07a86f70ce630b46b98d3e81eb0f4c1048e350066000c90a83911c6e0024867804d1a7e19b409286771b86018c553817501ea367a166c3e9075636b43858f8f0cde1b9c1c842cb80060f8c1ee8d3f010238da150c2091c6a0eac019800300020e0c1b58e370102485469f86f316e201cc0c686611bc605d46e1819d207a107471c4285841238d40198003019a031c0648f4b1b3e370c1e981a5050a111c553869d0d2e3cc438786af08ce18e45f1828b198e01446f18dad1c720f8c69f8179012e327a145c67100060eac7b08c2d1c720f8c69f4285818e367c1048e350002113c137cc970756029a104c0331fb6082407c80cb1dfa13f48c087bf0c6e20ca104c0331fb60da41c183d104124be41374277a31223da137c0331fb62b047ed87bf0a42150477e420980663f6c1b48383212a0f441048e071dfa332c4e7821117c508261b480011a1a3c3467b82e3057629820f5c0c91a0e03da092c0c9031203e2019c003006638e40f3812511ea03c46174185888e3c92092c1251c6a0da422180331c72019c66380a1030a367c0f380030002139c2708de31c7606dc7938f250736111c1048dc3154e3cc43388c2d27b234fc703818f121244940f54209831203245588c7c83cf00040eac3b1014d06160198e39000206141d8804f198d06160198e39024a38d48388e3b09c2000c47a80f10266075466381852031075671b8e3b21562f9c93c930a830b00cc71c83b1024a38d421f8003088e116c71d84e111ea1254098871914b6378c35781a3065e261a092c0331c7206140ea8125088e00cc71c83a3071a367c23484b903ce331c0288de309ce096452d8bf515ea0d24178854a83cf000c7b082771e62378c55385c71b8507560928447006638e41f4838d000600040ea8d9f08d2134c048829f04b2378c0288cc70142308c6e1818921bd07560198e39030b00040c284e709c2378c71d81b7026207c20c2c125088e00cc71c83a3087e000c47a849502661ac47b08cc6824b00cc71c83a3192e112c2278e3b1b3e07048234123889e04140998d9e8227000c61686710ce6198438781130896113c71d8d9f1cc2378c2738abf1b5a370c1ea8dc11c6d) (ReplayFast.packedGroup 6 0x13c71981ab19ee001c7f590891c51013e8188cf6803b006c02f8d3f003a0f84051401d80be34fc00093f100fe38ec71a844b0cbe006c6ba801d1b86030c02f8d3f02ea0f840278e3909c21a2c394407f80be34fc1f0801d00be34fc00d8001022601cc0c981b709de136a00ec05f1a7e007471d84ab23ad00760428e3900be34fc1db801b1aea000c270801d014e026c0c58de303460dac05281d10d5e1a5c5ee8d9f0372033c1f08001012201fc1e5409b80be34fc1db8085013638e2053c0851c72017c69f8175076e026e00e83e11941007666380a10039021602f8d3f076e00041ef82531c7602140ba8ca1198e007404e8de309e2437a042c09b095a017c69f8253014e02147f040a78002017c69f80911fc2026c02f8d3f04a638ec1ef83b703164cac6f181a306d60f2c03f8cc7013a007203fc599053e0d4c014827904be07d476f8e2904aa2e6c03f409b80be475c69f409586e240641cd80951fa636440b7409586e20e6c86b90190046035c06a846517fe1bd202fc01b009e017a046c0011631017e00d8d75030e002a00ece37011a38e42708cc707620fac001801b1aea00b402686730e1e10241e9866b0d262f746cf80350002475424c90cb003a024414f8e4f1b86033c9a19052803b006c6ba81b30372096c6f140179fe20132008c00b0352002c00d8d750062000c00082cd185a1dfc1e9866b0cda09e437686810d1e004471580171b86323c21f8fff003a006c6ba80c30002026c89b82b5062202440cd8154802f38ac13c801b1aea000c02f80951c7e026c4878e3502020d8c00b8ca70711026e71f855f0a3a44cc37c8e37013638d41b48a6081370d9408040958002007202fce2b04f2006c6ba80030436274c0fe851d20ce006c6ba80bf0182414c6cf85ad0372034a006d0530b59002e033800b001a33da008c279024500360058e2b00ce331c02f80030a3e07ac3bf827904fe409a005c06703d6019c0538279198e017c00d8d75012a030c6e180c11b3e002c05f800d1c72026c018800300020b3461683d307aa19bc71b836b20a637040fe8e3b1c520fac0828de300223c2c71f8e33035e368202fc067001a017c053ccc7000607ac3bf40959c72006c6ba8031000602541b580a700ce331c1668c2d07a619b434780cd01cd048e13f8fc31c51017e13c805f0002022c1738a0481470dac05140cd887e0e0a053c3a3019a38d204ac003003635d40188e391c6e0f5404a8067198d02561d882cc801b178471c801b1aea00c400080951c6e0f541f381d50019025609183690bc238e400d8d750062033404a8e3b07d600341e980a3990e3cea04ac123019a38e400d8001012a378c2738129198e3e0c0518148812b048c06683690002029c00d8d750062000c61682cd07a63cec6e08499012a370a091c5e11c72026c00d8d75006238d41d183e9001a0f4c1ea8e3706d6048c6f1813d1e261114866413d9c7238d41f483a30bc2000c0008e3b09c233142078cc70e0e0fd458c8d9e82470fa400d8d7500620e8c00683d51c6e0f4c04d800309ce31c4386866103a22afc0d18dc31b8238ea089c01b217e00041f0807506d60e2403991d50796246c12f867c820b006c6ba818109ca04a2066c36b2032033400d92e6819b00041ee8f0d03d5028e22d9018812b006c6ba817d018619ac33686810cee055c00d8d7502fa00040d38e33209e40c41a0408d8036013a03fc00305760b1c71580451c65013e1b58c8a808b028c7fa403389323bda017c001081e3cfc2f18e2b04e238fa015c01b1aea000c0e081b7037a367c6f18dc302ee1ad200dc02b0066000c0178e35003638e47f08d3f008a38dc0278cc70102111c22581051c7613b45a3404f809e00bc71a80451c6e0fbc015801b1c723f8469f803309be000c04680511b3e378c22780970692325c0bc907708d213440ac404f805e38d400d8e39075606a2022c01b1c7200bc71a8efb198e0eac00d8e391df6331c0158fe11a7e00bc71a8003185a19ac33886930cc21ac4022843f01f2031c0648d9f1b86113c5534045805600cc26f8003277212546cf84470896031c7308e3b1fa6033200dc02f1c6a00ac001800107d20e8c00d870b0e0e19bc03f8e3727e234fc6168cc7009e3e0c09e8d9f1bc6113c0cf826e803700bc71a801b008a0e8c1f4803309be025466380a1081203d61e98382819b370c55f8de2812b00bc71a83a307d200cc26f80030002013c7c1813d1b3e378c2278259033e0294638865b053e09bc3558ca305a20a12022c3a307d200041b58e3700fe1c2c053803309be0284022828b081101fe1d1802b0066137c0018f8f0cde4854223844b089e048c71d8d9f198e39846168de302fe34fa00dce3507460fa4015803309be000403f802506d60dec71b80731a7e026c1ea80950812331c38580cd1f1e006a03fc43f1c6a0e8c01984df000601fc0668cc7014203d4385866f0e3208249ec84971c0e18fc28f8f3281eb02841d183e90066137c02284091a7e0f4c08940cd9c6a0e8c0918c9680ff10fc71a83a307d20fec01984df0006111c24a87170e321bb438592151c6e0334266807e819b4b34279407f8792475c1e98d3f01361022017c02b0066137c001800106d200bc0668cc71f06014407c8133087e367c0c280f51c7213cc0f38495192e1c5c0ef84cd0d26)))) (q (q (ReplayFast.packedGroup 6 0x1c71c80151b3e337c69f83b5003635d40608067198e000c616866b0d26040c8f881ad1c6638ec8088cf6802b004477e88571c7a0da40338cc70016378c0d99071076a4e5400a801701a633da00bce331c7638fc633864d0a0a11dc607401580ce002c0278de2800f38f400d8d7500ce331c01680110016378c00e8e3700060f9c05083b3009a19cc38780071b3e06cc8388019005d001e0018067198e38f41d9801b1aea00b4050804d0cd61a4c33783fb0016378c0008aa71b86001c85c40118016378c0088017002a04dc77c40159c6a331c1d5801b1aea005c00a8031003a38dc71a800b1bc6000c03292151a7e1bdc33990e9013e35047154017802e002c6f18011011a243200bc00b1bc638e400880450142005a022c01d1c6e00c471a92150dee19cc0058de30022006c6ba800321d2005e7d28cc6802b00c40088e350016378c00e8e37003635d400180151c72011478b8cc7121a00b40508016808b002c6f180110366000426f8f21002a38e400e8e371c6a0fbc663890d007500560058de3000200440d981e90016378c01880111c6a007471b8003026e331c04080148077002c6f1801d1c6e006c6ba8003005a028402686730e1e10241e983d50b4e34fa018c4471c6a112c71d80310016378c00881b3003a4ec487c84b5089638ec22384d48063002c2778de280570c64956401180ce367c71a801d1c6e006c6ba8003198e00b4056802b00224852015ccc7075638d2008c6f30dee3cc43398faf2581002e00180010022068c0158e39001602942728d3f00760f4c039817503a21abc0188011005638e427280a5001634fc000803b07a601cc0ba80750972071400e801b1aea0da407a8385087e42ac0c980451b3e276401688dc808b2d14067907b23de27a45da403b8056002c69f803b006a237201dc011005638e427280a5003a38dc1f881a300ba006c6ba80030076060c817403b8056002c69f80111c721394052801d1c6e0fc40d1801b0006000414f803b1b3e011401880631c7e0a9c1568e2b1c5201843cc85e102ea103496d81d0806300ac71c8e350746007471b83651f1e00ac71c80311d69018e1b48efd020e3c9431d85470122115c310810f1ed641ec0ff82f6808b00ac0058d3f002238e427280a5034612e400e8e37003635d400180010d5e1c2c0e881d71e3605d40bb82d100e2370c715828f0526033c93c8cc323be12ba01dc29f000200ec7158fcd0089018614f802b001634fc00082ad18f638a2022c01b1aea00ac0088e3909ca029400e8e3707e21034385869717b900ee00d8d75018200440158e3909ca029400e8e3707e2068c02e800313b638fc01d840d0e161a5c626884b088e09ea01dc01b1aea0304008802b1c72139405281a3000617a41688e3d03ae041c3578e350d2e212a018c44b002100ae00881a3003635d4001802b0062367c01d8c4d0d2e1abc022829f00f6073c1678e2b0c0a4962022c0110062367c01d801b1aea030400e8e3707e2068c02e80030de2191c04e8e2b00a6331a01dc44708a209ea018c02b1df6331c0188dc3037200d400e8e3700220fc40d1805d0006000427182a11ad100c6663809d003635d401680350056007471b801107e2068c02e800309362f6c35286810cf6020c355829f039e0b3c7158fd525c2049413c80611a7d00ae00d8d7502ea060400acfe11a7d00460e2801d1c6e006c6ba8e3b00220fbc1f383f31c6a38e471f802b002a331c0168fef0cd61a4c83883691b3e06146264015838a38ec00e8e3700220fbc71a83e71c72006c00a402b80363e6c6638015810a3be2008ce3b038a005471f80111f36331c0158e390016026c69f402b802a38fc0088f9b0351004600a8e3f002238cc0d08e3b003a38dc02e801b1aea00040338cc7005a02747f7803b0cda19c415282af0cee19847158e09006200ac69f84e7051e3f7471c40318342006c6ba80030302002c7ab804504f230f47154015802238cc0d0801d1c6e017400d8d750566005469f8031012e002c03181a9007700d401d4063803635d400a8d3f0302025c0088e330566068471d801d1c6e01740318cc7006a0eac7c88e35168241c46cf4063802a34fc77d800a802b38ec0e28001002a018c663809b0145018e00083b1075638e471a8fe107c6018c20e4015802238cc15981a1003a38dc02e801b1aea00546638035005a027401dcf711fdd00560088e33056638ec0e2801b0002005471a803b00fe028e71c83e309d6107203fc1a1003a38dc02e8003000202942738ec1205e1c3c0ba80c500e500568388bae802301fc0d48e3b038600048198e29003a38dc02e801b1aea000c04e801107563e6c71a8e3f10ae41c415684471d26367a008c09d003635d40168e3b0386000403f90331c523fbc3368677002a34fc0c0806114fe09e45028e2b00220ae47e58e3c802b19b4347866b0d82006c6ba802d038600048198e29003a38dc0018fdd1fc2405452f827902ea38fc8c4829f1eda095c00a8f3680ff38ec00e8e37003635d400180011c72002c05284e71a7e405471f807f198e00b41d88fef198a19ac33985e70d821c3c71580c500ea450417682791c52381c0fb8f6c80ff002c03f409b80360e8c80d8e35010b41c40a4407fa37234fa005c01b1aea0604005405f8b523bd2003c08f1c72331c05080350002) (ReplayFast.packedGroup 6 0x5fe45b8eb282cf008c0b3406380c62b120bec1bb114d05e627b8f7682ef13f441c87111db505be179887682b34abc08741579622316c1a18b9e82ab13fc0ad905319064ff20a5c4fb22d904a633487030e82144427a8910821f043c551814b1186044c5548aad0b72291c16c85770bda285c3af8ee726b1043e0878aa502262aa40a588c3148e0b6455685d51556162431b84fd0b7204a45348a5b1de2106c2c18e891daa0bac00185da8297291c47292b5025229a40a58aa3021e2a9428287cd02262aa4523882102b616d41db857705b217b467c8761041e1c0496384188297291c3e68e13024504f69ac928b026f3f7c46141298252044c554858314b504a65568a4702262aa43e68129118623941e88dd3154504a609485b502262aa452387cd11ca0f448c98aa3041e0b6467c4129821e2a943e69129256904962c3848a8227195c5f18657148e044c551801f11c9044e32b8aab021e2a945238bb711c9043e087856f155615b432b8aa8821f148c5238aad021e2aac99987731dce285c9458f510b6a12e40898123864e0332089c7cd08ee099469288211546186c29c826b216a25c2087caad148e195c554810f105e285a087c78d0cd2195c5548aad148e1f344d08aa314b6282453483d12469041e16f8dec820b3b34944406780ce155a080c859122503d61be8b3481a715dc10a851922ea0bea067d15f05350336518832f165102b62dd85691dad028e5f28d5e809f2a7c54880ad14e101369f68045809a231c0518045009b033c0698639009a10b402788c5119203d445a8403019a22fc4598101118218b434384b9097a206423288bb21ae132a080c305199503d602680d3009e23144648381116622fc20380cc814f15d42dd88d326a617aa051c04f014e2312026c89f009a345a022c8c7008a028c45f404f9166013c246865b1179039e27b85611da61cf420b40d38cb23b3c45e40cf8cb222f2066c6591166143c31c85e1019a106c371838506d201544b640cd8a1e17841bd88b30aea36c442488c111862f7c83d88ae809b196446340458c7e11dc4648045115e231c458804d03e62302026c265077e4fa446285b5009903165ac8760817f4c6c87040a7814e22ca056d1691185029e056877b0cd2029a056c57f1f5a2322053c8b5080215fc2f882d91161028e1c0889e814310bc860409f8b862c849c6928a8137301c60c92e3181d02363fe808c812f374466d8df4811b3a341d58ce2810b39dc710824319dd01b65758d7a8023196c0088b3b262900be3d889fd04222ada008c02f20c6025c0b5806d1f1a0a5c2a6806d005e196c0429063011a3e3414b806f012e3b345e880110c7640ea008c6570cb62bf4036802f010a418c046847712ce3e3414b806f012e3b345e88307043a36d400081ff1212173c2c9801080db00bc042906300da09740484097896a187c9f38d0e805f023425583c50cae025c2fd82df1f1a18040e18a0109a60c8456c8307274e11dc9d0802f0001025e04b83c1011a12ac04c8f4920a5026614b82610051025e04683c10956008c17a90a91402358a046cafd0ef2392c25984af010a196c03690df215610d4831865723920c1c9d881490695021683183e5266e37b4888408382ca16e42fe930504a20edc03fcfd7064501ee566912880eb089c50f40658c7e346a031d1c300c6019403a88c309fe4bbc0ad8c9323a901d62cc847680c7494c8e180631552018454092ed126d019e27f815b042e4ff41e3802880cb18fc55991a90062293c50f8b1b08ee190456387750ee60d0c39e8ee70a22470c132860880c7469c030d00300c62acc03080651ebe232a032c8c509263d12031c06300c2248427e9003217e18ec1bf8d3a80c70184031892120060dfc5318493118a449410b92ee80c72ae40f98ab280c30e041358ab2809f195c463404d918e271c4564045913222c201dc5b705b235ba018c2e5044200c4977804505aa00ea022c03125de261499f8045065e44c44e04045844200c41728977131600ee1838e1080634bbc69082d925de4cfc018803b133618ac4b9403ba67e00c49778985008a013401d87b11f5a3b5c92485bb0ef616d44fd891f0d7e14149848223049a0ec44bc404d865e3482022d33f130a11ec4bc403b842625fa018c275267d00be0088966803b35c46be82431911006e6cd85508033189c58e40179caa3b542958ec6802b395c2948ec880234a9447e400b8ffa37ba003c9e905ad000e04482bb27e900060088369030a000400c8017002a38e400e8e370022001c0838e3f07e60da40338cc700060ec40058e3b09c22f1c47a803b1ebe03d2005c0151c72019c66383b10002006400883690036000c22d8453029623bc22280f4800300640338cc7002a38e4050801d1c6e004400381071c7e0fcc1b4801b1aea00b40058de3000600041e983b1009a19cc3878c61081238ac2708e3b036e116c793814b1fd6422c13b4019802a38e40338cc70762325a00bc017002a00741f2801b09be005471c801d1c6e004400381071c7e0fcc0058de31aea00640ba818b09de370c67e8e3a8033137c0338cc7076200ea00bc011000e041c71f8369003a006c7928efd20ee42fc32c80f51a1a0e2c4908e4125a6225460d40158002004442b80070016378c00d90bf1a1a3cac0338098800f019c66380011c7a)) (q (ReplayFast.packedGroup 6 0x17402b83d904b61bfc972887082a73e740ad4123819a195c02c805d00b6048c43e887f110621b42d085b90eaa4484392885b213203cc151412380de016402e80570542048c31c80f302a6222443a885507b2428c84c415382a621c412d887282a7017402d84bd1cc60c6c18c826106de228a06ac05900ba015c444887510d60f648518fbc819b195c03787eb019a0b3415080d5079e2cb4091c123033a20aa091c153024620920a9c05d00ae0f6412d86ff0e3a2182091c05910e61fd4455886481ab0a840b282a6819b035414887eb0cae43640c5818d00d201bc0668123265605940af84ad1cbe3e7452b81ff04022b3442986430c8a1f5c87c801b029215c46c9815282470354148867d00de0b3c95587eb05c60164091881d100621bc42e833f13590b8e5a28f3b0c721eec60441238522048c3eb86370a0a390c66c4123841e048c169c29310190b3e037827502c2414a0cec32f0fbd048e02e805709ee465a066c0d5052219f43f5865700d201bc40d887f110621e4091886d04ea0c9c066815d02c201ec01487d7165a067442d41239036059409142638246206a0e5c06902ba058413287a900f6296206ac2cf0fd6195c037836b01aa0a5c0e58e5f0791072e034806f03963b7c0af8acd1e0903560c58263051e16ac0148eed01aa188432186370c8a08d472342cf8cae01bc16682a1054e059497d42cd80ba016c40d887d10fe220c15dc5a10e9a1e349ac87f085670a84153c2a7055f2094156c327100d0a9e1538805064e208a153c25b25550a8602e880d108a211c421860b10820594149c3270ffd09f619b87a484b7017402b805b216e0f620f9c50f08ee09ac12d93ab206a0a9c513848d0a1e11dc12d826b206a4eac15381f3019a09f41938b9e84fb143c31f847704b60a4c29c826b001a0a8481a93ab054e289c2bc89ff0c821dd439e919f09ea09f48bd425b84b614e4149826b055a26d44cc89cb0c5615e432081f30ef627d43348bb713ee0e4c16c85f0855b096c14989f90a72143c156848d094226ac4e88bb7068627342b18784855b12e429c848d144e12944e842a7a0a60a96132891d194a347c2d842a1886610bc218827500510a4e14982a308ee096c28781f3090e272c2508bed077e289a149c483091a11dc12d850f0942289c4e281f3077e2f4a13dc3291485096e12d827b05263d7c19a810f09220112149c279066a4a14087427b84f2464212dc2792629084e199879e82a70d3c2fb8da52411026e158825a811b002c85f800d07020dfc32d808d09fe026c9fe80cb230229945fe409b93d22b54014408da17e10b40a9808d09e61adc77f408d82a600341c087ed08ee196c1bf90bf001610b47d493b3120e09ec2e580c7204a04d4109927d0526259c83a808d0135084e1bf8381001610b477e845f0fa61f6c1094153801a0e043f6865b06fe42fc005842d0972134427585cb02a63c9c22c84fd0fb61efc014415388ee054c14990751289054e23b8ca11ac641d43fe8c99166e2f2c5f48f4512c2303c603815305f90a4e4cf8a2520664bd414c427b816a107a12dc96d2411003613d800ba17e3d7c00680f300a2096c00582930bee124c0214293869e0c3467188af1b4a04bc35b8dee80170c34457834f0ffa338c6d2812f0d6e002a12dc42d01de00347af827106d2416c30c831f144a436a028c0511f0602a40ca40f39ebe42fc21686390f0e0da4077800d005209c47b2915f1fe628449d487ac801b3d7c21692ff217e03bc0c6800d0c72119c1b480291eca033a006d0bf031a03bc216800d0c7621649b980f305ee07fc067423b88ee28da079c63b1ebe2d4c83d400d8476003485f81891ebe4bfc079825b0b1e31a459f92091e823bf4234839d09d60b7212dc00d197903ce85f823b01e600340c6825b053a097e10b922a84b7175c2c78c6908ee310211dcf5f061503ce07990bf01de3e74006823b04ca098c17b802904b62c547d58bfc84773d7c97f90bf01de3e740c6842d053216cc52b931b20aa443468f933b09a2097a079c65d001b42fc0c680ef1ebe10b407982e105be0af47c18657003e17ec300823b08ee3e7452b8263001908ee182823b051a087488181ff0c76269c31a834f0ffa3a52079d0bf031a0a74077827f0052195c7af80f3207d0a2e81d8296850b293414d427f9f8a0a72005c34f001509ee93682778a72283a13ac0270397143413181ca84e300a483d93e681e7007c079425f899a41f212dc37b0051072e1e485b281bf037c6b541c7838e072a12bc3d11b11095623182d684a718ec5a942438eae18a462542239a02394c11e8e8684374e9c6db8296842741ec17b407580ea2ae2102c235040a1e0a108c4351dc901c614b8070841310e48dd41f7842a0bec36b86d90e8211020fac05503d70e7c1ce41e985e218cc36d873125b20c0c298842501fa1b320f3c2270f35077e2b085651e89075e62c8b8c83ab4db4246879d26d9026e492809a83a30b5416c89ba839f090c70d41c585b20b4c4fb41b9885a1e1a0d6c32f021d06ae27f85af15764164712407f82ca01fa0d4cbad1569069e1be903e834b05846298f9d2102347c2d741a185b2344a01dc56d007506762608902830f10bc8b290b502ca061c1b583cb1c0a4d2a0cdcb390331061e8638b3a830b196419e41838d3e388a0c0c56b1ee5) (q (ReplayFast.packedGroup 6 0x44a474842ad95fa34744138f80854f2b8c3188b4b05062de4203857509f222942dc871524ca12e425f8b6f076e421c5b642a196960a0c5bc86590546101c2c1858915c62df431882a116ee4b7c4c08715097212fc4138b6f16da05dc89783388543162431b82a10306479c81b8a41066a26bc1e88c8312960cb459142a189fa32d42aa428f88ee29041948b23051e4cf2149cebd0523138c6fd4283a6ca196c5be82a3050612e425e8b6f14820ca45918de716990a0e32b8b7b16fa0a0c5ba856f0eee1e142da8cd106763e54748428f9c26478a141ca4105062ddc74883bf25b90a0e2cc865708ee2dea13ed1f3141909be69d852084c7095c3ac425995f628a2126c48d05450086010902e8437008438d42138a3e38720fbca0705aa0b644e041c7a0b2175c2ee8c5d0dc906b652a9366835708540fb860f0c221d0c28b419f9b6a086a0ced3e912cd058e31c843708cd048e1b38bc082074a8c54b40ff8c2e2e5a04bd2a11539025612a88a281270b5416c89b280f34e5432b8590806f383c34c82831c2100261b883790ab900168dc8d4f1e1a021c04980b5016602c47538e7500f2015408d8123026603fc0108df51b56067c01b84e71a9e00140ba80970b96025424c8ea307ce0f5400486ad0e121a0c65182d11e35002637d8677077600246844005833e411435a80050d5e1a5c42b84470205048e786805500f202c46fa80b3016a46e46c58123181605246a78d8b1eae19ec3308ea70d4e068c8388eaa80f33a7402a8f0d016a3a9c1f480b11bea02cc73a80932372046c27383a300f204cc6d5844f04b2067c13782ca80f337d42738e751a9e362c0918c0b1eae19ec33f86610e1e01e416c8c70824739d46a780ff84f20a248c18fc31c3d03ce31d91e681bf0afc8278af881ab0f448c68e0b1fe5033632d88f080bb0c3c07d81ed038e037a02dc5771ba501662b68b9480af2c843a3874b0e9e1e3496740398a92396c4b34035807200d4126402180ae1dd401080590c5619042c2883f004203cc02b877500b218ac320858501fe32043eb850502461e2494583310b6a20843db405980ae1dd40d587f880af048c0b181ad00ae03fc06a802101e60cbc02c85390faa13fc033837f2119016606a871f00b1015e0b180d501fe0084091805b1c26015c135884c80b7048c06a80ff01e6008464185390199015e09180ff01aa0994010863f00ae016c709806f00ba27841868d4482c7035438080ff02c6084c1318d9d033a09f43e4426384261c040ce82d28427084c06a41638e3e10fc0b1405d81e600840f980cc80b303fc02c805d001636743e7932d0fa1096e83d8e590051084e07f8afd024506b6079832f0f95035606a80f282c703cc197816283570084312802114ba19020cec05d00ae0f6a0b1c05900ba058a0c6c265190606aa0b1c7cb21321f42079c7c50f66008423b80f3103a058c19b87a282c7384c6f540f380421f94315847701e6209402c805d0a7215cc32087750e3e058c6ce88172132128c408842b00162052079c65b01e603fe23b802081e7008407981f3103903ce3e280ff0f460ca43fd8e130f65008601080f30f4603fe19b87c481e700841978212804300843ee8021065e20a2010c659004100ae17880fe8043008401580d586621ecc3d7402b80421ecc3e24021824603cc01080d5005613640c6402b8cae00ac02c805700b6057469582652125063601080f301aa195c015805900ae016c0c68d2b1a6a199c0cb826504ba470479c8d371a5e0d5486d86b71a5a1eec693864d08a221aa0c6c0d5031a0c6497a918c831b118c0b0802101e603548f6865707ba00ae1e8805d00ae016c1f28d471a6235fc130825d0056176c6a88d5b1e0635643268889110e20fc442909d09f215d486a40d581e6008402e805700b606346a38d31063209940ae8d510cae015c02e805b1a8e45f426c8d5b1ab2193406a8888831b03cc01083cd083209d4709821c81e7008409181651b3a03cc0b28d31031a43140b28d31032a016402d80571a56097431192b9079506360b283d107820e1c079c0f302bf065463f81b70d11048e6fe87c5064e1f02010c6570041033619787d4804301bc010812301aa0334131805d00ae0a8437f82a681ab016402e888310ea211c06a909f01e61bfc8728854819b0334010812300d201bc0af81ad1035057e02c805b02be42f4652826505ea436452b8dc50642142c80a8dbd09ca371a0afc05d031a210430588428247016402e887f104a222443990b1097a1c943c78f510fe90086066812300de06740108825055a03340378d9d179e09c421d87b4804301bc02c805d00b6057c0b1825b0526375c6e28dd505220a3c15f802111d611c498f429388060a4a12dc06f04b6100c423833f0ffd096e02c805d00b6375c6e2828f2382372c6ee85e51b9e19246ed419da1b2455480441638ff60ca43e2415f9b3a379c25c815f101a208c12d882a82bf067402e805b02be210c3f486310686487a0afd09f04b61bfc91c87f28247017402d881b10fe220c1318d9d057621f2066c657019a048c0b2826302be058c157816500de0aca157c0691f3a16b470485b28247195c037805d00ae048c13182a10dfe0abc153c3d905a50a861508817064e2002150c71d00b2017485892aa824703340ae816102a61364091418d80b2) (ReplayFast.packedGroup 6 0xe5c320877d0dd20c9c3b98ee713360fec56983431ea20d8425c88d6859b2e4c8948892833b16d42dd819c8567100400940ff95ce2a6c5c94093812603fa157c56d00ad0a86150833724ad0a86928893085071434011826d05e606dc08b882c850311dc1328321216610640e58eea84b3374c14042258546223c0874113865e044a09ecb09186d004e1128659002604f44a341df89fa18dc1bf8d3d058904f600981df044a18dc51e813d054209649b6858909fa0dfc1948b1f1a7a47bc4f9914a84b3289c0ef8013027a0a8456f8a3d05e22d743188b51044a195c7a2825916ae0b5c27c85b90016325c25f8c6d233a1e241db876d22ca2e7212cc1df002604f41508a3d16a230fc005895d192e187c7ae8479241104f60098a3d15be2d445ae81df027a09649b68c3f05e218c415782830ea20acc5a784290c261cec10a85168567089432b8d9d1e8a020c5ab42af8c6230fc141873f24c208548cc428389ea13e45ab8d9d2252056c5a785b5076e491a12cc13d002610fc51e8b5d187e089432b8f4507a2384c16690c1219a36a209ec0131e9904de25e828280271dbc19789950c620d0c0ef822525d2289c7fb825926da004c197813d0aee1e343348513026e1bf212cc2250cae0f447098f45035a230c12bc2d911a9077ea068ff713920abc7a282b321a2095c0ef825916ad095e112865904ad0b463a882cf88524982166cb57169e2d447658b4884af0abc20d8f4505660b3412b82cf17de30145e442cd844a0acc29182af10f6175c7548649059a3b52167c9c9055e00ec7a242cd855e15b47a241df9e8a434497483d126da077c6e942b38566299c15990828597384c0c642b3855e3d142dd92e9056648643c48a271fee1cf4709936d1ea632443b242b3a5d20cec51390a5123a0bd41799052855f195c11242838852458212cc34303a5095e5a4840316a109367cb8fba844b3fdc12692e9144e384c9058225094106b60d6810e849b11dc90540d584ca035211dc0cd1072055402e4225a6da07be32d81f280cb3f0c03241b785e639620b4c3291595053e243824c82130964197892e806f0cc44cb40179c1e00dc0848d48802b005400b414d800a0eb20a2cc75219503ce64d82a70506391206bca930f2901b62808b3480bb00e411d4015802a149c2928e4880730334036805d0072187c30c861d05ea03d469e903720b500e601c8a0100ba01b4066883902ee23447c68657061e015467b405d8cb600e411280390cb6135403680cd1072187417a852108ee05ec82989e91fb20dfc32b805c80db00e406b816900d9035e32b80d7003e3c7a06bc65701ae06dc066865b003e3e340f7860702ee476206bc1b70cb62fc471781ee80db00e432d806d09aa004432d84d5014239fc5e8406d8072033432b80d72372014c0368299060e116c0bb8ffb1e86181a036c0cd01e6195c23b83071e1a259c8ec806c81af033432b8839060e33dc0a6814f05be05141bf801f1e3100e601c80cd1072035c0bb823081af00e4066883901ae4b4c290861b0c2a140412b82df0a02185430d81451e4e11aa12bc2971e4e097423581458f564e2206bc039019a05dc06b8089011e09740838145034e38bc0394145819a41ec4f490811ac6173c0b08e8e81af033401c80d702ee195c0a280cd060e11dc4b38f2700da47647868cf6828b0c1c23b8967019a0dfc0d390370bbe01b206bc0cd10720b7c14689a70c3e186458989a70c3a18648484039819a196c01c852102d2035c8a586190c6e215c183800108ee3b8c0a28cf7047e173477d8e711cda49341d28bf2828b001467b40d78072196c0a280d706fe195c41940d7819a148483a907b13d2035c31e8620828b11dc066839f007214843bc88390cb6267c3e38f0d04ae05141aa92f5020e3f443034257933e196c012837f034e4f1420e86570c0e007c02e9031112d05a606688390462033441c8f8b274e0c748408369179905160b4907b0cae051201cc61d09fa185430d8779019a20e432d85cf26be195c2578038828b173c01cc47711a200e2066c51f019903ee00893830ef10336157825705660f442c6865b06fa0e04802907b0576033407c80c7245e03ea066c2af07021634066865b055e0f4412b82b306fa41ec15d90050022051493c8146828b196c15783d104ae0acc1be907b057640142c68323063e097418387ab02890aee78890b908f90ace17093ea84af095c157c58d12423dec93642ad84ca433482142a7970a0cbc545428f8f1a19a437e428391e6253a094c32f014f04a45bd865905062de457182a116ea18cc5a582a3080e28ac0538b6d054e12e43438b7c814f2d2c1418b790546101c1478b7305422dd40538b7c854f478c5a5828316f20a8c203828f16e60a845ba912f16de2df425e8ed0851f0a845ba8ae3044e0a3c5af82a116ea2d2c1418b7916fa2b6c3b187490dbe2b8c31984010d0e12e42dd856b062614bc2998b6d0c1e0e349388302851f4d941e891e2825304a41478b7282532d2c141812916f10a861418b79054e2dcc5a582a116f604a62bf8ae30c5609ac5af86410ef604a423b42a785420a3c5bd42a1a6ca0a845b9865905462df41538b7715c618c45a5828316f2101c2ba82af055a0e2a157c2a116e619641518b7d054e2ddc571863116960a0c5bc84070aea2dbc25e8f4f0b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x19c8e185950ddd05a623b80ff00c213fc06b818d07a22484192863f060e00040f98227003e05a413e41f388ee03fc03084ff01ae06341e88921064a18fc18380010cfa0a3400f834f134639ac11f851f1d2903fe00f875880cb12f4151401f80c2063406b84770c7e384c00f80ff00ca2aec89982c7210107168dc80531f8d063613b8d8908ee4c5406b863f0476063208bc1c51369035e06b8060817b0b9405e40ff9dd2303206bc0130b0a11dc07f81170a0a18fc18380d7000a33dc6768d1507623a9a06bc51f01ad07be89d8abc83bf1b3c01040bf852e02fc14d41d58806470a0e8cff3037b09844f141a3895e00820c1cc7f004106061138c3480e301c414e417f9d1208f472a416788de004a0add1f50041054e0b08152828b381465290bd1e762692092c443070d02860e88a028107051c090889a80ff049432b8d1114860ca4592807f170602845c38b8902b62d842bb925d0e761d145c685b901063f9c01040a191b6056c0928659170209ec59282651b3a09d4521807f17062e2446d815b16c221dc050857705921d84689407f91b601fc6888e13224501fe688912302b62d845c481451702100c5c381250026059c15384fb0ad606042db8b330ec24994010874f076e167c128807e82cf4ea40ef9037221d056e46d815b17060f44688415b94862e340928329066a0cdc0508b25136225343b0806f0cb2195c5c08b890aee374c0ad8b871d160994740890305920a9c2f685b527d1051632c81259716049400981451715028639e80a10a2a0a9a0adc01102fe2e2412c8b868143056c5c580a10aee195c5c440a182ce2e0410a8329164a1c7c39e9171066a2e1c4d883bf04ca14145c485b3171a1da41db860d066e463c050894c82cf056c32c8b8a82b708541948b250e7a143c2bd9171066a2e1c4d883bf04ca44a45c48b8d1e4616d41a888ff06760b24871414f869e03cc1a3833d134612ec72d4149884a127a06fc0df04190496030814901ae049423b84ff262a362410b815b27fa414a0a6c013035a0cdc4b18edd12dd052603080d70a3e05241bf812500ce222c20d8f5f0c7e004c7928585060e05320a4c14901ae086403080d70a3e18fc186806703f601541728cf68293018412f80d6824b0e0403040d780c22484601812507a2035c00941258be60182033c0670026196c0a7406780c2019c28f8c0280cf01840338117824a11da033c0610c7e045c601847707023f0c95f830700cd045e030863f014b007c11d8d8880c30294030826b0715035e243933c80c302940f9853908ee0184078811680c3029413580d700c24d8c03080a504d614e400588d880c3004c052857902923eb43ba873d0ef619a438080d703e6144427a8477065e196c4888060829323ec052853900164c0a06bc01301ae051624380a681af0294009853901ae03c40a2849324010516052853901ae03c4009800b11bd035e05281f30a7211dc06b81179eba27840f188cd0c3629347ee81930b66442c279826d19a9035e00990bf11bd02964c28a0f014a002c00988e7119a0752052c013090e29ea050cd9d0041019e08b84ff00263bf4033820b107226fc89980a10f2a0292050c1170142035c25880670416347c89940d780ce082c89990a7107226fc08b80a1040213fc77e84ab1e92035c00980a5838e416478683ac80cf045c05080670026029427f802920a63f3c154837f208612d441d85f9037a196c00f83a117a24ebc89f815b063627c422e8cf5016203e40a488f080cf045c0508067096212bc01190571e95019e85392f9022e02847a5806702ce008c0128efd0026060c0d18145160207d20d1c013224a133402a8c288307019c1a7879482cf009401184b5196e348a08bc4ff214e0df41e28a8f022e0b040fe8d0f00524e6c0b3816b1c12245485d883a828b05149ee844480cf2bf4033414589d6455a081c357115d03fe0c18b0e814b196478e80130cae429c27f8efd064a03fc08180a51e1a0e72052c65709fe429c0449059157620ec6158a8f03fa02941c1410389fe106c0e38a8e81ff004c02a8cf705ba0eb2052c3c70289027e244801280430294009802111c2027c2478b8e804302940108659171e004c15080ff1ebe120405340ff814a008432c8b8f002611d45bf40ad8902004a052c32f014a2a1c00980210cb211d408740a580260cbc01082a1015a3d7c05240ad865e0084022865900260cbc247810e814b29dc32c8481021d027e32c8020812f16e44614093851e4a2a01bc567013d00d62478012804300d41508021006e09e400f935c806f00d401b92a30042007c1504037812600dc01a928f08ee0a8454b8e13145d024e193803500420a8400f8b90806f00d401082a1003e27b201ad28f03de0082018ce13007100869478477006200841508a45066a26cc70988928043279401882a1064e00845698e13006d008604982d9251e16047d6877d0dd21dec35f80350ee63b9c31282a102ea0d0c9458f5106c216fc2e081a313361394052821b08fe0082049c031172e26741508e13238500c604b81030062024c947826b0ae60e5c32089e50ef61d2c16c8ae7153603fc16685050b6a0d448b9833b164e1e041404031a51e040c2b9928f02060e5c47f85b50062279405682cd251e2794056839711fe16d419782d322522a62169d28f03e6) (ReplayFast.packedGroup 6 0x3ee32b800d229a0954089806f020e0ce407d877905ea1fac8f690170ccd0ce6037810707a22a540ae81970cce188c34d41138cae00348a68112854301bc0b281970cce078c2779139004100ae15082a9041a00ac147433387ae1c149a2432d850216e410643199a9a39c41448e1c862f3a9424d8dce862713f431b837f0abe25a479290bf1a76481a097c1f1025e256415582a518c50c364cf842285ef0184222412f8cb20aac1a4412799ce04bc0938df31cc2369a171c4291929004e1d1801285bf0e9c00942cd8756004a15fc3af00250ab61d48012855715c400942a58afa004a13ec407002509ee1d8801284ef0ed4009427589321372135c49909b1096624c83cc82e712640b940218962008211dc4b3004108a625a802084370f1401041f3894e00820f5c3c7004106be267802082d705ac010416582ca00820c6c4350041000e0478002828b0cbc2e941378c663d6a092c36d0249039e09c911e819b403c6c44097997e47ea031c475002500e604b8063068a00e40a28344814b0fec1144097868a039c15080cd0042178405281a9028a04f404b90ed1fcd039e0f985e1014a06a41a28145026e04f2066c0cd0542039c57e834481cf033415081f30bc202940d4813d031a04f406682a103e602940d482e704b215d400940cd89320f4c07380cd0689039e1a281f3069216ec05281a919fe0a841718145027a039c17489030e6a43dc20183fd080a06bc155821a819b02940d482a10bc2033411d8012819b16d48948096814b07cc0668345014a018c1358145012e09dc0a2813d00c60a8413a883902ee0b340f58e4d004107ae68781eb26a909d631880630542157c0098401106a0d0c13e426b86920d142f082cb027a09f401d8276829713ec316814b077210a43a8937524ce4b8a0cec55f0ada05dc1a4404f8cb6013a066c3d10199063613d832d031a43b46e9413785ce43b412c403985ce09f40f9800d0cb6043c0898275033a3f640108039064205449ad8276807300340ce8fd9004209f432d811304ea0954087813d007206a427c81f324f609dc3188343026e2634177815120710676006865b04aa04f401c81a909f207cc1db8a0b0ef20de41b884b90fd64c5c18f83210692186493d827724e618c4609414584ca0514031800d05ce3e54190815d1f1a2a841d0414585ce06740a283b702a632920cec27d03e61d8470981a904ca067437e41459c2609ac010871f03e63144166800b04ea42640a881b7028a0874859426b9b3a0b9a11dc57503e645fc3af8ee704fa4a2c13b41f18b06004a0f5c16505cd0736225844d1b7106d673c8dc9093639ea0afc1eb0025035667a8012819b0634199827c80bb46e402a8133033100462a2808a801b0044006865b02250036008805d001a033441c815480bb196c02e899f02f603540398d9d23aa0a9206ac011036a01740838419134e187418b85b318fe08ec4f7405d81aa0b9a008c1cd05ce36740da81cd270a0d2402e8557035213dc14b82df0022196c19d81870d86269c97a8f3b1a52057a0e6c1b500ba0a5c16f81cd134e4bd48828d28839b06d402e829705be196c0e689a702f6187c18b8779096d073632d81b5067600e409e81a909f2057c02e829705be269a0afc2ef02be07320bec3ff0025017600881b50cb60cec02e82ad039a4e141a481a909ee083c316817d065e145c173873b1b3a3b9c17b865282fb13dc087851705ce1cec6ce8ee71a32008202ec03905ce01740b2906880bb0044107813d007206a4010817d02a20cfc02e842913d505f60da817d0645061e17a91b082fb00e4179821c82bf0084189830304864582008c011036a196c0af82e70cce46340be8605030d06d617381f10632057c0da41f184ca00e432d804f071506d633382e682bf06d497a834505ce07c415f8107052e08ec0af41f18cb606d4311899f03e1017602e828c839b07cc0c7c32f042d061e06a80fb215d057e0c5906882270b9c027c00b009e01bc1a2801109aa1de499b827f13c5013e1a2826b009e017619782a0809f09ac005805d0352044c09e84f9009e0cbc166404f8486013c0b28de5030e4e1c0af817b031e01341868321039a37bc8a083591bd1013e09e8021062610ac1dc906d065e0bbc027426b8016090c09e805d035213e410b827d04be01fc178826b00420ce4561426b82ca2232027c021027a013c0f982a10e461c9431783b90e9a1e3c32990f50b4504f664e826a803f007c09e41a9803e06a20cec01f0339013600f804c8487007c121404f803e013a1a4c01f12cd0d1600f8a368657007c1954341803e227219fc01f11410ce600f8b98864b007c6184313803e1522187c01f18ed0c2e00f88688607007c4f342f7803e1f82176c01f267d0b9e00f926c85c7007c3ec42e1803e312216ac01f16190b4e00f8c44859b007c54842c7803e2e92160c01f177d0aa600f8b048543007c538428f803e3042146c01f16d10a0600f8c1a84fb007c528427b803e28e213bc01f144109d600f8a8284d7007c5dd425f803e2bc211ec01f160d085e00f8bc2841b007c60f41fb803e312a0fac01f187507ce00f8ac8831b007c49e4169803e30e207fc01f10a1035e4548090812f007c564809700c5019e995802080c310bc010401f88ee03fc03080d7031a0f44490801f0c7e19f4183828d02d2)) (q (ReplayFast.packedGroup 6 0x1c60fe8589038a0024219861f1d5a002408a89a7020501060208203045643ca034d17910ed019e1e5822880a306343e9404f84ca0c7417982f5123a013c1e18072809f099418e82f50642247404393c103d641ea026cc1701a20442012c1650041002e64682771b2d002601282e7004a002c1958025001100e601182f31e9207f449f93c08057385413d8cb8804b42fc31c802b0372195c012842d060a01549ca903b0b2214dc2a293cf00163862015c6590cae3ca4076842d1eba009431c802b007249f442f810d207601348059053149a033a026c8590c7210b4842810515620dec5674039805603b42168f5d0c720e6401c8465009a2ac4691404d885a18e401c8465004a3ca4015839918ea3d7481d915f009a0a14805404d810e0bac0384039804a3ca4015839918ea03b442c842d1eba18e482e810d026204cc22d93951e1e457c29e907b190a0a2c9f4834f03060b746c1831704f6338c3d38184805710b47ae80250c7200ac1bd879320ba01e2018c27b19c900ae01286390dc601e2012c02b004a1eb2015c0250c72162427e825304de42fa012c42d1eba0e0431c90bf06fe03b479487db0051007e00483448033100c2bb8e30801b008c013850d005209b475885b280130bb400c815d02c2007c004804f0279002600c800d003e425c19d816502ba054432d8009035216641aa92f527ae0b0c8c68259004a00ac046824300620ee40ce85b921ba3dd4982403185520a34106832d012500ae27c827906220b8c2dc802b0552024c146402b8b720ee417e93751d0a399472884c50986029c07f82db21a50096006865b00620b0200fc00d003e023400c8165004a10ac018807e804b003400f808d003205940a8865b001206a4012831d26760bbc12189e3007204f410e802a807313e43a987210f163bbc0264025801a023400c816502a2196c00481a904a2099409e84f9037a063c3aa874d0e4a1e34777828f041a3574140401f80320594006865b001206a401290a5063a04f4128825d003e00240d484f9003205940ae8151001a196c01c833f065e0c1c2ce9375051a0edc4ef90ae803f04f421481f5014e05a400f85fd0e9e1d8437e4025803205941ab800d0072006418d816502a2196c01287210f16014409e81531f2a0edc2da909903ea029c945823c80a31e2c3b187211dde01348c682c906820c1c25180a50bdd0136106832d051a4a2c1544025801200e40d4804d027a13e41978024809b1cfc36a800d001200e4177801902ba196c0d4802b041e0bec06d833f068203847a9804d0692078c47c807a8057072c20c4025842e498412f4019801a196c00481a900320094190831f04a2099413082ef05ea04f427c802b031e1d443a687130f1a01a4046806700a2064a034c2430ea610ac0fd82e100fe4d6416a406783ba078c08882ef09de4e4418182430ea5014606d806680573c043334025801a00ac01284ef0ccd009601581c300a200946b14051801a196c0158e0503864f5c00c827121b60d5430c861d04ea0b0c01c91cd029604f2015c00d001203ec03480d72756013c015813c809f3e8c7fc402b801a013c0348f5d01ae0134046833b003216640778051061200ac12c83b9024d03be027844500d1035e037866703a213c40cb8f4901de47b2034c019001a196c00481a900d201bc33384f1032e078c95c83e501b603dc1db907b030e42f4128813d21361d4439f8713234205c41924069801a01a40f181e501f6013c00c865b001206a486d835505de186430e82f5062a01f416185af022204f4232838906d2090c181855d18d22d52034c00d0cb6065403480d6831f167c8b3832c81f7003404381dd001a199c32d80d7883e13ca033c171067d013e1b6861f009e0024191826104e23b84803404f8c3e207c1914019801a013c0ca819703c60064033818301ed0066006804f032a035c0f2801881af0c8412e901c809f00340348113009e06bc06b404f822601a400cc0390032381466980fb031d0066150800d861600240d4804f027a00640b2819d0cba003412a8321063e094412e861f0c3218741148021076e49ac25c9317213600c41a4874d04be49cc3c68631218503ee19d813d02ca0c8c30f86190c3a08a401083b724d60ae47a392e3058615741a4404f803205941328321001a197200cc01901f6013c1328321001a0d02027c30b0032067400481a9027a0b1c0068039009e0b3c1dc8350859f00e4190825109f200c484d825f05a2029a163c34101f7178432e40198cba054407d8353033a00240d48031058e006409e84f905a61c8401c804f067e0b3c12f4019897a00341df891d1f2a0d241db85b500324a0485842d3877242c4628934905a6002c15142e3841a0b8c0fa430f84ca061c2f585b51ff10c2e07d865c833b085c018c32f0071002600480311c2604f41e8819c860f0d0419785b9042d067601c835106820cbc10b8e4d00fe0674159833282970d24185835109f60cbc10b849d029601fc04680a685734dac19040098062384c09e8165067212e432e81af09de0654034809104ba061c191832104e2187c30c93d705720b0c11483b700120d241858307262e0c3c73b40658772052c0329316862f0c5c750435788520cfa1a9c03906a30cbc146434b9cfe08a219cc1650227041c033802106ee09c2083c1650475) (q (ReplayFast.packedGroup 6 0x2dc04481150262502c28f8233012104c608a81310702034407d8009017202c404487f7032e035c09a82f7030602348398e7f04da2aea06bc0d704f6004c67d4135824e12f45f54131822a04ae07d8590824f12ec63c4115817202c405580b701120394067940b022a08048e88090822b04940d7409182620242086c36b0a3a04ac05280e70412414c10081fd031a16bca094091901e0b340ec4041869e0cf464d810c806b0344005c00b000203ec7e080e9006a04d40208115024e03840a983690121045600580fb00023f040748035026a010408a82a503e22b5a093c11503e20aac0938163070e054c61980ad18ad049e000904106d23f6c81b87a10f7e00a407a89f305ca09dc06041158002410468182cd1d8e0da41c3838301221e843df802901ea27cc172817e81230e1c070817b1ecd010600090410012038402081f1024d00d60008fc101f64104048800901c205a40f882a5022a315401a891882d3340c16681691d8d024600080e91f8203ec820809f0122340c1668ec706d23c9c1c380e902f1024615581f1054a024448c817989fa4e5a048c1f102f2457404840419a060b3442b8ec6803f010400f41b3a356007a0b1c163003d06160c2801e83632d6c00f41af8362007a0bdc2c5003d05d6665801e82a7443c00f4149a752007a096d395003d04ae934801e823f495400f411da4b6007a08dd0eb003d044e78e801e81d3191400f40e78c72007a072c637003d033e2c4801e8187192c00f40c19a06333411f8cdc809b04fc07592f50cce00a442c916f08c6000c2ed81730435002e00f80010016013204ec51f27dd00f600f83691dfa215c2c48009070d002e2af809d007a3604029800a813b0ab46c7403d849208fc646803d1af101e61b48efd1e4a00247b34021835201e4010404d8c92365a022c1530686293c52582e9149100b66ab8254804306a401080911b1a00b46d781b90182011422380ad125a284c0ba80e90d1a1a4c6268bdd09d21cdc7b14045a3a606a2016c021012206a426f8001005a04e461381b3008a350c0d18d8d025a33ca016c1d102ea008404881a909be01340168079815a0282016c0011b1a37dc75c81c10256011409d8cf3013a00b40618dd504d601e2061d0f90da21fac2238eaf224e3ada03cc0c301ca2f6a026c4b9097a056c0d18df8804306a40e580010042267c07387ab058606fc97a834f012206a4026813b0326137c0e440218352024401081d1019e007c0a8833b09be0d3c5098165097a01e43f389ad0f1229d438f863902921192067c1bb212e054419d84df08da033c08d834f06aa0c440b2829f058612f403c898d1b2a36ec7298e67141a4fcc19881f9049a1a52067c485008900860d481cb012206a426f80cf008a11e4089811d0da6008208ec4df0c3e06349948a2c8227137c25e80791b2a36ec08e811f1bfe2b4468040cf82ea02440d484df02360d3c1888113097a01e46ca8dbb1bb203047e4911308da033c3514113869e137c73790db0c3e05ec01040918352137c00081af1efe06e4022834f012207140e880eb02f6041c010811306ee096c16b417b803e05ec0e1900b0c72063423383711ac507460d481cb815a24b20e2c01f035212f40d7899f038a4e9c81986570395071600f81af000206e4022834f035212f4048814109be0c8c30f861926f2195c0e592f50389072e0d78001037201140a081c305d6088a048c1af000206e4022899f069e05040d484df0376024497a82c3239207260b284bd038b09ac11141bd94fa029a0d7c001201a06ba0dcc11b060a00020d7c1af014202b40d440959aae02520d7c01f008a00040a081af0c923aea0dac98d02c906be13b8cf28353034408741a3906e4dfa050c0a70686284a000c01f0002195c66580a1237206745fb801f0002332c050819d1c3a46e432c865705ca260c7388319015a018c365800913ad06760e28220814333a41668e9902d2007c0008ce9059a3a646658fda80033bf474c82cd19d246e400f82ad059a33a432b8d4d1e1a3a9c0298e71011241642c88ea90426147c1448237000208d414a8abb03ee3e4c050409f813e00d415141978d0a002403181d6831f09f43e1417983e20aac6374171861a267c786815e82d3002442b402b844200bc0fb82e50055054e50c8a1f05d2286a098c013101d038e0718130804b12e425e80248297322416f8d84827b0aac0f88ab88267099420c8f950f520c842fd81ca826307b40e488e8824f0a9456b81158626007a086c2a71616310c0e98c4681ef03dc60e891681ef130407b410599c60b341cf8e8c82070b9464d89d7036903fe10890da81f7195c00f40f7897a242a077c15901db37e4031834681c341040af40d79d8a0b3468040d18cb2007a067c69101d1032e13f910a818f187c8cd40a58a3e057a046c061034501ee860834a803f007c1734079838609aa039c42702f101c66598013196101061bd80090b16162431b86590c920104222807100522f5c8f780cb1e6a031c02a81ed1e5a150c04582dd013501c6011915f0402219c14a82971fe63cf4175877124650106324858b0cb200242c486370c3e10cc0928ee1008201c404b900517f63ab40f68115069e0ac4021897480e3162c1bd8ee10b120494030843300120714038808904d2215c2119413215e3ab408a81ed0135) (ReplayFast.packedGroup 6 0x3a00ac1750112034400380fb018604b430a81710a42086400a8dcd01dd005614c80c30c3204b40ba8efd000e022411780fb20b203445ec903921f2445407980c901f2471407a8107002a008c1558d6d1cb6028c1ea81271605005600a8023806a0a9a003c007004e3c9c0058f0d0a06008c07d80e5019e20e417289f30a42082c8b781ff005a0c74098402d9de60d3a003c02d000e039406791e6805b27cc0678007804e00fc83d800b28163c34011909501f64d0c016803912fa40b453c80d1000e057c05284731f82037a003c02720f6008c84a80e7144a47e4133800701fd00b601f940b0676002c78680fb004e008c0689075210200b486f820b01f201c201fc00b1e1a0d3c08f8039807209ec0098cf0807333cc1668eae803b068c6858a52801703ec005400f801e004c736400f806a275a006c0131be1002e04480870072002c054801d001a00fc007802720f6008c08c80e7033203fc8af89a6807f008c06880f9133e00b2007c00b001e01547e09114805b009c016403582ce018c151401d801602a40598134801f0074006800b015202d4044802700aa04ec01a803f1e4e177411993430cc6008c0fe8a57133e009c06880e907ca32ec100941303e6003a01fc0350016267c00680b50072009c068803f1e4a047c0ac8df91212198a01fc153070d00d64cf8027242e41ec006808900d62cc4331401d801a002c05a8039010e02240138023025a034408980c31e4a136c30c8119070e082c4d3801c801b002c05980870112009c011800901a2003417b84db006a060c9ea816d028241ec01f8113133e08cc03592171662391a01fc0270046021c005800d05ee00d400480d109b6060c0b6907b27aa05040468061011200fc84a87bd02ea45aa01fc0230b2221647874035801a0bdc07880550015003e07989a3068e073472d400d8016003c00680f100a9003600780db001602d4006838101a2053401a401d9ede03b4020400f801602a405a800d070200e406880870012135c0138f25011211140d8819918ca003c00e80011f82177410589f300aa031c01f401d92be05f413e8964801f34e4009800e801b002c0069041003900fe09d814e803b002c0548039033202cc13f9314801b008c013800b016a40d405483e528263e7401c80d100123c940598089003a0034222819904fe0a0c01f8a57151214fc0ce91de807f009c792820300be2a3200ec0231f3a021c26b8089022617745448a79040604640a7400d8886008c013800b016a40d405483e528263e74044800d20f609b403c8535151100360058039010e008c0b980a9016609fc0ca9314801703ec005801d04da008c7ce800d01122a2200ec0fb007e267c0058027242e00740288076807f00342c8803e80ef00e406882d70702106c03b407980463e7413685ae803b03ec01f800d003a1642035c027219100760119095007e0144005800d0072022401393430a3e01ac20a83dd1f8202642ee883b05ae03e47d3808501ba0072035c03f2686009c0068f270072008c03580f901a201c67e080011f4e038c0a5827d0449014607d800b05ca267c231404384f6004c672403f801a03ec0219343001200fc0af40438046010c0058839212a003404480fb0bba29e4832802720f62cc2021c00d0016021ca0590350012057c06880bb015e0f7426d808d04fe009c83d80870112008c86d89a7278209b4139400b81f6003400580890bba010c0af80bb1ede009c79380870046046411980d109b603cc1c7824080870024041940a801703ec0438089069a009c0068f270072008c068807900a2046426d8043028e010406b80db00161394038405180a20024041c263268501ae07d83d100d602f203cc05101a203ec131841a80870c1408282b100850146006812a807f034420d400d801a033c013803f1e4a0024a05403f80a2003406780fb0072021ca058125001224040308147024200fc068809b04ea03dc05d80af04fe020c739407184f601c2028c02700462164072862120f63624013802310b20394310907b22be08043ac80870112476c14d400d80462164072800d040e080403c8558801b03940288009001a044c0118859007202442ac845701f200fa048c05100120352028c0e501f6003401188590112009c7928e6912524e9c8799314801b187c072802310b203ec01c80870112009c028800d1e4a39a42a993a72096269c409400d80720394011885900a2034407d8087031a05cc006841b017602bc13f82d704da0692006c087004605cc06880fb012209b40d2800c8123039404380890046176c16b916f23b60af449c40518c3e064c0ca806b239d00e605580b70122009c086884f04fe3c940048f27011203ec2ed854f004621641cd80b90162502c290820b222e410c107820100a20edc212845702c640ac01c81510312078425187210d7a05a459e889b018209dc7444169967a226c15f827b049d058e05580b7026b09fc3ac41319992047e0c280ad104d043601380911e4a0024793810d019e502a08ac18f0d09043601380911e4a00241cd8f27004645bc06ac9f32815024605880b9012203540868091060a044a086c091017202c40558089004603ec08685dd0bb603940898bcd1f7e04fc0a981af28150436011810d0012057c42c811e821b502c3319343021a0f92048c0b90162)))) (q (q (ReplayFast.packedGroup 6 0x14e026805280a30134003856d00120144029c21525390146113856d00a21aec36e8747049604dc3b582c905b20cec5de873304ca05bc85240518e7a3d4c94e400983ee0022026c0d1260201347aa9301000e013441c823100a20f4490d405180021a1408a841b1caa02b40c0404d81ca000c27e814902a60da44f48f590f7e064c90d4049800202845424031955e4e7c524402f88da01fa008cd8904c62cbc02d8b2a801300bc2ec4001805a00c407d8009002e004400080490a0e014400291488003013407d8009002e0044016815f0002014c8dc80ca80a303ec00b8011005a00c40248507000a1562026c0fb002e004406882dd08362f5c1f1827e80970cbc5774049805a0024903837f02f5011e76f8265008e3e52013d1b315dd007e07d85bb003e009c8d94043897a086a00fc0270b76007a013c027008616ec07d8a4e804f010c2e185bb0b6a230c01380fb028a46dc1328821030e3e72023c28710ed010e19783350b8616ec2da8049065e012c2938335008e170c2dd85b5009a1b743c4862d05e20c0407e8f630972014403f80e70086109423240438c5a010c7cc405185e20912026c0470e7a0cbc0258527066a170c2dd85b521ce010e10780fb177226f402191c280970cbc19a804709ee0bc42e185bb0b6a012c024862d05fe1b74370876d0e961094298838d009a112403f404d823a12e42a5404b8ace011a024c0fb06762ee44de8f950245011e19a85c30b7616d41978523008e03ec5dc89bd05964af2023cbab175226dc7f6882104ca010c30d861d0c2a3b8c14540438f523e54410826525ea187449f400181c20002020c04d000100fe8208000807b04ec00040398282000201ac143000100c60748000805b3f04000400380023f04001402b84ca0c82001c0fb01a200ac00187711e2200c401c85db005a00d201cce8104ca361c810403581ca034401580fb000a00c40018f110ee2176c56c855505761424055829d1e6a011a016c0e5005900c60018d88805b20e427e94088007000401580e501f6005c09f8139005a3c24001850909fa03640c5821d033500b600b802b01f600c4037802d000a27cc56e8033a06e054a016c001002e04fc01580e501f604e4018818b01b201bc0ed90ff0286034401685550ab2244c935807d0642402c11d9339006a00240ac810903aa00ca01ac0e501f603642ac891306420dcc1c140339992088c25d83468063000400b81db01ca04e409f90ff005603ec14c93a7005a244c27e86c7005500b607285050ba100ae00080fb00560044182402b81a203ec93a80fb000203441728f150056238c056810f066a045a015c02b1d1209dc66e402b84f60afc670402781f64bba006c00d147d005e1828000802b005400b80a71292254c011802701a2254200cc0192309009e4a991a50032255c896873d0ec203ec9298577268d008e17886310ace145427b822700e61cec03f80e703d100666c4931504ca03ec894895d24a616d40b78577059233e200bc32f002b24ac49a81a9124e03ec49d82d90031004606887cd262a137c078801500220b5c9a581b717ad0046000801509be00440048f5d00c2358407892ef13220d3c0c981430272005c011838104fa00ac25e8eb8804703c44ad401790ae00cc081401589be00440048f5d00c2358407890f9002a26441a7804b03b6051c77d8df8802b137c7ae84310c360b5c0ae8d5706aa425c9fb401186620024031807e801b100c527400b82ca019a002d3a700d20adc7b490f28003002c07d80d1000a0b74029800110ae010a002c0d1000a002e0058011274e00340cf817500d23fa415e400d80164e9c09680d101f600241728023015a087c9218015002e045c0068e6c802b46e402180148047002499e4011811e002c00482331f1205d4a05400f91860cbc5d8400b81f6002c175808701a2377c0008f0d0022003a005c0fb01a204b40738023237200f477d8f0d00aa1734000800b19760174085905307ca0532011c12d0012008c04e808a8047034407d800905ba0004029800f02ea2f54a05838b005a008c13e8026805b03ec17291ed01a203ec00487711789009e97a80fb01a20b7400080530012003c0ba838b17aa04b404e82e51842044445c8049119e25d2011c0fb01a20b7400082e500123d0461080e3001e22e40ba838a803f03ec577401389c24e3a006c013059a000477d8cd6800f0cbc5794005804646e407d80070836000415f8013000a3c3402a85cd007a2fc4005800d1cda352c74d84e7004e0acc1ea801f18863a5c88581271cfe07ac63a4027982a0b645b1400780463bec7868055000202c45f8800b0026215c0068bd709ce00d400393ef021e3e1c70d402381f6009c0168023000100b61cf841b07ba0f8c0168035013e007c15382ab0062164428d81c70b5a23b42db8e9f059a33ba018cea31a9e3a740408cec805b0e0409785911d3a0b34676401f806a30940568c428023044c0ba8043003e0042013c857022605d400f80430002377c26d841b07c60a740138ce5039e39b2013c2cd19d6335c22589d6803f40fc1c28221003e4fba011c013073e00c200acfdd0001003e13d80131dfa3392003c00702ea46e4786805300aa02c477e80150a36003c073820908c20db4014400fa3723c3402980550162005407d81750a3e3bf40688001200a) (ReplayFast.packedGroup 6 0x43bc10e88591ffa07f413f85b305d6010200ec329065e2b2c08d8d771286074c7dc8003003640fc5958577003a0094333401d80020e2200dc3d1006500364a09185055e4692004c1a9000a002c107800700124c546c489230c62003401591a5007a19443c4873d0032283c2bb85188033002c0a9836900a1003600080091246362426f800706760d0c006801d004241d2006c33b000e002449186311b124c54002800b041e283c2bb800d00320fec00d918509c21ee200dc4df27c20994852801b0ee205ba00ccd89262a4e3c8c280cd123a010c7a7400d8012001450785771246001c1a1800b041e00349c780190089007600080090676248c003834309be0014005801d00430df40068034803b000498a81511b12478c4f4908102d6099425e9163230a1c943c7934e8013000426f800b000e002499e8ee90eb227e481580950676008a004c00109be0014005800700120d3c00e802b146a000c01486670212100c0109151225636fc0c9803f199100ae9cf81d3141900a600480030052098c0194029802e002400e811b069e00140058fed0aee00961488ebd19aa40ea004c007000a00a4024802502a205948b184bd0e461c94334878f24be002401e864f0c624a4c50681770dfa2862012c0290676137c002800b000e005c0138321063e00ac81f837d0a024e9c30f86191226009400481ad027a3b0a014c001000e0014005801700522834509939f1436000c01e802f004e199c019903e805f05440b29163097a1c943c786548053000426f80050016001c00b86310052009c0b0802313d229ec0de803d0126029a013cf49004d00a6002800b000e40fc1be8e13006614b40d6813d1069009e01488a301d606440c3899f209d0016000800b000e4bbc013850f1e6a40fc0028a1f1502293c1a19253238603440878271004705440da4005800224cc002832f01a22e8a002c04b2386494c00392ef004e0cbc287802f000a039c26f800b207e3cd401181ab1766036c001819302ba02547d1916e805f0cbc0174027804e00c49298ad7000e00cc01b8a4f157201d41a1801f227a16943c5860f0e920aac99a4037801600cc6da800723860cbc7098bb30bae007c11382ab1cb900ce0008032806300e4929400b80624bbc9298037001600e61e88ad68017000401b803124a64bbc8e18061000e00e455988c314de052429080d1157214b430d8501001500e600080370062494c97791c300c2001c9be832f029214840688bb916ce2ecc30d8501003e002e032800a806f0004018925325de470c0308933000e00dc10a832f15de2ee431882f109f2008c0d5912d1766036c39d8003199e056a01bc03124a64bbc8e18061002e001c50f8a4f118600dc55c80e5000600e40378fb51fe645dc15e81008073000400380d1035a00d620d80208063001c027832f00a6230c2dc80310aee031437e4031809e0cbc02988c3000e00d40188fed003a05249cf8a34806b283c482814900764692018c057000e013c1978053118616e416c8017006205241e8852101a20814123861d021e00d401c805902b63b2c5364031802e015c003804f065e014c4618a190c620d0c018825701ca000c1fd80d1237a0014201917714d645bc0378ff323820f92029c04f064e0cbc853814500a6015c0308a3280a70004027814505b20cbc003857700a6464c068810f00c20d3c084801d080639f48a8802080c31ea4143813280a700042bb814505b20cbc003801713f20b943ac834301264e7c73e85b5123e267c001850501a2461c3e6897b0842100c010404f8002029c02780d1015a1f32027c0530aee001c00b804f00c2025c7da91931fe6374c0758287056a49645f0846323d9018600080530a1e0e2a02ed3610a31013e02980071b1201748c284190f520a1c027405d8aee16e48d090f70e7a09443b089d480b73fb4131810880a7014c02bc9850eb24c5485381b280a7001c0298a0f1b12429c0a485210bae461410291a50c3a16e42b68ae500b1014e00b800700a63fb41a790a7029214842eb8be1146a01b42dc856d01d63afc7138d9905f20072029c05300ae15b40688b9f029246f202bc00701a246f457490a7029214845d08b9f0c3a015a02ace5d1caa44ac2ee40538002013605680a6807b16d42dc8af68013286c1a18a4a800f01540298007158e2adc2bb800914a6034408782d9243600f44cf82871f6a29cc21084031d1100f690d8055000e2b1c00b8053156e15dc529804d1186288c01d8abd01a20c9c51d810f000609541af82eb045a016c1ad8cab007a330202dc2390072056c135829280ab001c5638a53009a230c06883271476014c55b85770012043c10791710e7a486c3b0805b034229ca029c007158e294c02688c3144600ec55e83271476481c0a983690662263c028c17702f50136003804d2606294c41c8155245101360038a532452001c5638ab70aee00245298a23008e09942da86fd0ec61d243b38abd12ba1414179821d017d001e000812925360344026800705e2005c02881ef01ca000c02980550aee0cbc0048ba7249e1ccc0308de100ba43bc8598ff3000a03ac080405d8aee01745b540618002034402a8733249e01342bb8009207e017e02d838880bb034c80f840301b61d840ad830f09c634145de405ba07e01bc10e8095050e09fa02ac04d2539)) (q (ReplayFast.packedGroup 4 0x24002820f000e0cbc05380130b6a16e48948ba1175246142bb802702ca054402e916280270004068800b00060034110903f0026017c908401380020024005820f000e0014010832f014e18c400b800d207e08840018011141e15dc19b8015003212e425f84bd00fe077c009918480330004010800b001a005c00380050006088481f863100120cbc0538011141e15dc327901f0f110046013816502a212f49409162801b0004006801901a200241978011014d006600c8002801b000400180d10012001c002801b001a0cd419781d3014e26e45cf82cb17620cdc4aa802307a22d94765807a801b007400d800301a200240038005001615b400f9219273e1e345748669265e10444c98ae10596069c1e8907b0019006e00d802180420004068804d15d100861978008803b00241978aec8037000406880070686029c00d80ad02ad006e00080a7001636d400180d10012001c002856d003e089c72e85d705960046056930e800703440048007000a002c00b834f065e0ca44a18d7702b22b2c00e80030a1e0f4400d805b1b6a268c201856d003e089c02a4003802e001c005800500120d3c068820f02b20074194832f159626a400181e71345000e000800b207e0e240018017001640fc79a800906520cbc08d8d771286001c002806f0022) (q (ReplayFast.packedGroup 2 0x413280471e0a05bc816831c8003000400780170016004c6da800d207e088400180d10012001c00285d7002a0cbc8d280a715da2e7c3188010802b00042b6862d1cba0cbc11380a715d200444a0400f8026002c00682210006001400385b5003e16e4023800e80270004001800b002e0034110903f01a2) (ReplayFast.packedGroup 0 0x7d802d0006002c00682210026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33974 : (runProg 6 (evenMask 217) (s33974,get4 s33974 0) p33974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h64 h66 h69 h84 h90 h91 h96 h98 h100 h103 h108 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s33974 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4391,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),Z5305,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2042,(R Z5700 u100 100),Z2042,Z2042⟩,⟨(R u128 Z2922 128),Z7481,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4666,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1081 30),(R Z5379 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u44 Z2253 44),Z6731,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3382,Z7715,Z3382,Z3382⟩⟩,⟨⟨Z514,Z4861,Z514,Z514⟩,⟨(R Z1364 u28 28),(R (R (R Z5453 u91 91) u100 100) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2541 121),Z6875,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩,⟨⟨Z663,(R Z5200 u90 90),Z663,Z663⟩,⟨(R u98 Z1755 98),(R Z5618 u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u20 Z2684 20),Z7123,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4451 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5325 u90 90) u91 91),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R Z2080 u103 103),Z5754,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7530 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4775,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R Z5396 u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6759,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,(R Z7754 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u44 Z550 44),Z4927,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5510 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6898,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3737⟩,⟨⟨(R u7 Z713 7),(R (R Z5221 u91 91) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u103 103),(R Z5634 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7220,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4523,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z980 20),(R (R Z5342 u90 90) u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z5798,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7598,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4794 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z5413 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2413,Z6804,Z2413,Z2413⟩,⟨Z3517,Z7821,Z3517,Z3517⟩⟩,⟨⟨Z586,(R (R Z4953 u91 91) u96 96),Z586,Z586⟩,⟨Z1558,(R Z5576 u127 127),Z1558,Z1558⟩,⟨Z2647,Z6964,Z2647,Z2647⟩,Z3780⟩,⟨⟨(R u71 Z749 71),(R (R Z5246 u96 96) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,(R (R Z5651 u96 96) u127 127),Z1902,Z1902⟩,⟨Z2834,Z7302,Z2834,Z2834⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨Z268,Z4607,Z268,Z268⟩,⟨Z1054,(R (R Z5359 u90 90) u100 100),Z1054,Z1054⟩,⟨(R Z2236 u108 108),(R Z5852 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3319,(R Z7650 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z456,(R Z4830 u96 96),Z456,Z456⟩,⟨Z1224,(R (R Z5432 u91 91) u96 96),Z1224,Z1224⟩,⟨(R u44 Z2459 44),Z6837,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3577⟩,⟨⟨Z631,(R Z5000 u100 100),Z631,Z631⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5599 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2667,Z7038,Z2667,Z2667⟩,Z3827⟩,⟨⟨Z795,Z5274,Z795,Z795⟩,⟨(R u98 Z1957 98),(R Z5677 u100 100),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2878,Z7409,Z2878,Z2878⟩,(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4421 u96 96) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z5312 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2052,(R (R Z5704 u100 100) u127 127),Z2052,Z2052⟩,⟨(R u57 Z2939 57),Z7494,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4727 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R Z5383 u90 90),Z1088,Z1088⟩,⟨(R u44 Z2257 44),(R Z6738 u28 28),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3388,Z7725,Z3388,Z3388⟩⟩,⟨⟨Z519,(R Z4867 u127 127),Z519,Z519⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5472 u91 91) u127 127),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u121 Z2548 121),Z6884,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩,⟨⟨Z679,(R Z5204 u90 90),Z679,Z679⟩,⟨(R u98 (R Z1763 u66 66) 98),(R Z5622 u96 96),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2694,(R Z7134 u28 28),Z2694,Z2694⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4463 u96 96),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z943,(R Z5329 u90 90),Z943,Z943⟩,⟨(R u57 Z2089 57),Z5770,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R Z7568 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4782,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5400 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2334,Z6774,Z2334,Z2334⟩,⟨Z3449,(R Z7762 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z557,(R (R Z4940 u90 90) u100 100),Z557,Z557⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5514 u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2623,Z6910,Z2623,Z2623⟩,Z3752⟩,⟨⟨(R u7 Z720 7),(R Z5234 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1826 44),(R Z5639 u96 96),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2761,(R Z7254 u28 28),Z2761,Z2761⟩,Z4086⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4554,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z989 20),(R (R Z5346 u90 90) u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u44 Z2191 44),Z5814,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u128 Z3115 128),Z7613,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4798 u90 90) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R (R Z5417 u90 90) u127 127),Z1182,Z1182⟩,⟨Z2425,Z6809,Z2425,Z2425⟩,⟨Z3524,Z7826,Z3524,Z3524⟩⟩,⟨⟨(R Z595 u108 108),(R Z4980 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1571,(R (R Z5587 u96 96) u100 100),Z1571,Z1571⟩,⟨Z2655,(R Z6982 u28 28),Z2655,Z2655⟩,Z3787⟩,⟨⟨Z771,(R Z5250 u100 100),Z771,Z771⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5659 u100 100),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2843,Z7344,Z2843,Z2843⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨Z287,(R Z4618 u127 127),Z287,Z287⟩,⟨Z1062,(R Z5366 u90 90),Z1062,Z1062⟩,⟨(R Z2240 u108 108),Z5860,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3335,Z7685,Z3335,Z3335⟩⟩,⟨⟨Z463,(R Z4835 u96 96),Z463,Z463⟩,⟨(R Z1232 u96 96),(R (R Z5436 u91 91) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6843 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3619⟩,⟨⟨Z641,Z5018,Z641,Z641⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5606 u96 96),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2671,Z7063,Z2671,Z2671⟩,Z3831⟩,⟨⟨(R Z805 u96 96),Z5282,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u7 Z1984 7),(R Z5685 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,(R Z7434 u28 28),Z2897,Z2897⟩,(R Z4327 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4431 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z875 20),(R (R Z5316 u90 90) u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2056,Z5723,Z2056,Z2056⟩,⟨(R u57 Z2947 57),(R Z7512 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4746,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1108,(R Z5388 u90 90),Z1108,Z1108⟩,⟨(R u44 Z2261 44),Z6746,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3415,(R Z7736 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z540 u91 91),(R Z4875 u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1447,(R Z5489 u91 91),Z1447,Z1447⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z6888,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3708⟩,⟨⟨(R Z699 u94 94),(R Z5208 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1787,(R Z5626 u96 96),Z1787,Z1787⟩,⟨(R (R Z2715 u84 84) u100 100),Z7155,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4485 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5333 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),Z7586,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4786 u90 90) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5404 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6786,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3472,Z7779,Z3472,Z3472⟩⟩,⟨⟨Z573,(R Z4944 u90 90),Z573,Z573⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5518 u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2637,Z6926,Z2637,Z2637⟩,Z3757⟩,⟨⟨(R u71 Z733 71),(R Z5238 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u44 Z1836 44),(R Z5643 u96 96),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7262,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4202 u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4581,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1023,(R (R Z5350 u90 90) u96 96),Z1023,Z1023⟩,⟨Z2207,Z5833,Z2207,Z2207⟩,⟨(R (R Z3233 u61 61) u64 64),Z7622,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4812 u91 91) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1191,(R Z5422 u91 91),Z1191,Z1191⟩,⟨Z2434,Z6817,Z2434,Z2434⟩,⟨Z3551,Z7842,Z3551,Z3551⟩⟩,⟨⟨Z599,(R Z4984 u96 96),Z599,Z599⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z5591 u96 96) u100 100),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2659,Z7003,Z2659,Z2659⟩,Z3805⟩,⟨⟨Z780,(R (R Z5257 u100 100) u127 127),Z780,Z780⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5666 u100 100),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2852,(R Z7360 u28 28),Z2852,Z2852⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4635,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1072 u69 69),(R Z5371 u90 90),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u44 Z2245 44),(R Z5868 u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3355,(R Z7692 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z479,(R Z4839 u100 100),Z479,Z479⟩,⟨(R u57 Z1239 57),(R (R Z5441 u91 91) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u128 Z2500 128),Z6849,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3645⟩,⟨⟨(R Z649 u69 69),Z5040,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u65 Z1698 65),(R Z5610 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2676 20),(R Z7085 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3854⟩,⟨⟨(R Z809 u96 96),Z5290,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1992 7),(R Z5690 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7446 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4442 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5321 u90 90) u91 91),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z2076,Z5748,Z2076,Z2076⟩,⟨(R u121 Z2957 121),(R Z7522 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4768 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5392 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2295,Z6751,Z2295,Z2295⟩,⟨Z3427,(R Z7749 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z545 u91 91),Z4891,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1487,(R (R Z5502 u91 91) u127 127),Z1487,Z1487⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z6892,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3727⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5215 u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1805,(R Z5630 u96 96),Z1805,Z1805⟩,⟨Z2719,Z7172,Z2719,Z2719⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4498 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z973 20),(R Z5338 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2125 121),Z5786,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),(R Z7592 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4790 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R Z5409 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2401,Z6795,Z2401,Z2401⟩,⟨Z3505,Z7788,Z3505,Z3505⟩⟩,⟨⟨Z578,(R Z4948 u90 90),Z578,Z578⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5531 u100 100) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2643,Z6939,Z2643,Z2643⟩,Z3763⟩,⟨⟨(R u71 Z742 71),(R Z5242 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,(R Z5647 u96 96),Z1879,Z1879⟩,⟨Z2827,Z7277,Z2827,Z2827⟩,Z4210⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4594,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R (R Z5354 u90 90) u100 100),Z1049,Z1049⟩,⟨Z2232,Z5845,Z2232,Z2232⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7630,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z436,(R (R Z4826 u96 96) u100 100),Z436,Z436⟩,⟨(R u20 Z1200 20),(R Z5426 u91 91),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6830,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3569⟩,⟨⟨Z625,(R Z4988 u96 96),Z625,Z625⟩,⟨(R u30 Z1608 30),(R (R Z5595 u96 96) u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2663,Z7024,Z2663,Z2663⟩,Z3823⟩,⟨⟨Z784,Z5266,Z784,Z784⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5670 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2874 u103 103),Z7389,(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R Z4305 u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4651,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R Z5375 u90 90),Z1076,Z1076⟩,⟨(R u44 Z2249 44),Z6713,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3375,Z7699,Z3375,Z3375⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z4847 u100 100),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R u30 Z1305 30),(R (R Z5449 u91 91) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2512 57),Z6864,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨Z654,(R (R Z5196 u90 90) u100 100),Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5614 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,Z7102,Z2680,Z2680⟩,Z3861⟩,⟨⟨(R u1 Z823 1),Z5296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),(R Z5695 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 Z2912 128),Z7458,(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R (R Z4367 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4399,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z5307,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2044,(R (R Z5701 u100 100) u127 127),Z2044,Z2044⟩,⟨Z2923,Z7486,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z317 7),(R Z4671 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z5380 u90 90),Z1082,Z1082⟩,⟨(R u44 Z2254 44),Z6733,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3384,Z7716,Z3384,Z3384⟩⟩,⟨⟨Z515,Z4863,Z515,Z515⟩,⟨(R Z1365 u28 28),(R Z5455 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2542 121),Z6876,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩,⟨⟨(R u30 Z664 30),(R Z5201 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R u98 (R Z1760 u66 66) 98) u100 100),(R Z5619 u96 96),(R (R u98 (R Z1760 u66 66) 98) u100 100),(R (R u98 (R Z1760 u66 66) 98) u100 100)⟩,⟨(R u20 Z2685 20),Z7126,(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4455 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R (R Z5326 u90 90) u91 91) u127 127),Z917,Z917⟩,⟨(R (R Z2081 u100 100) u103 103),Z5757,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3018,Z7537,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4776,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5397 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6761,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,(R Z7757 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z551,(R (R Z4937 u90 90) u91 91),Z551,Z551⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5511 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2613,Z6899,Z2613,Z2613⟩,Z3738⟩,⟨⟨(R u7 Z714 7),(R Z5222 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1823 44),(R Z5635 u96 96),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7241,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4539,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z982 20),(R (R Z5343 u90 90) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u98 Z2171 98),Z5799,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u128 Z3102 128),Z7603,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4795 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R (R Z5414 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2415,Z6805,Z2415,Z2415⟩,⟨Z3519,Z7822,Z3519,Z3519⟩⟩,⟨⟨Z589,(R Z4966 u96 96),Z589,Z589⟩,⟨Z1560,(R Z5580 u127 127),Z1560,Z1560⟩,⟨Z2648,Z6969,Z2648,Z2648⟩,Z3782⟩,⟨⟨(R u71 Z751 71),(R Z5247 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1903,(R (R Z5652 u96 96) u127 127),Z1903,Z1903⟩,⟨Z2836,(R Z7322 u28 28),Z2836,Z2836⟩,(R (R Z4262 u90 90) u96 96)⟩⟩,⟨⟨⟨Z269,Z4610,Z269,Z269⟩,⟨Z1056,(R (R Z5360 u90 90) u100 100),Z1056,Z1056⟩,⟨(R Z2237 u108 108),Z5854,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3326,Z7675,Z3326,Z3326⟩⟩,⟨⟨Z459,(R Z4831 u96 96),Z459,Z459⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5433 u91 91) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2461 44),(R Z6839 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3609⟩,⟨⟨Z632,Z5005,Z632,Z632⟩,⟨Z1659,(R Z5601 u96 96),Z1659,Z1659⟩,⟨Z2668,(R Z7043 u28 28),Z2668,Z2668⟩,Z3828⟩,⟨⟨Z797,Z5275,Z797,Z797⟩,⟨(R u98 Z1963 98),(R Z5678 u100 100),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2884,(R Z7413 u28 28),Z2884,Z2884⟩,(R (R Z4318 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4422 u96 96) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R (R Z5313 u90 90) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2053,(R Z5705 u100 100),Z2053,Z2053⟩,⟨(R u57 Z2940 57),Z7499,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4735 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1090 30),(R Z5385 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u44 Z2258 44),Z6741,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3390,Z7731,Z3390,Z3390⟩⟩,⟨⟨Z523,Z4869,Z523,Z523⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5474 u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2550 121),Z6885,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3691⟩,⟨⟨Z680,(R Z5205 u90 90),Z680,Z680⟩,⟨(R (R u98 (R Z1764 u66 66) 98) u100 100),(R Z5623 u96 96),(R (R u98 (R Z1764 u66 66) 98) u100 100),(R (R u98 (R Z1764 u66 66) 98) u100 100)⟩,⟨Z2697,(R Z7135 u28 28),Z2697,Z2697⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4467 u96 96) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z956,(R Z5330 u90 90),Z956,Z956⟩,⟨(R u57 Z2095 57),Z5772,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),(R Z7578 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4783 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z5401 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2336,Z6779,Z2336,Z2336⟩,⟨Z3469,(R Z7766 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u44 Z559 44),(R Z4941 u90 90),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5515 u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2632,Z6920,Z2632,Z2632⟩,Z3753⟩,⟨⟨(R u7 Z722 7),(R (R Z5235 u96 96) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1827 44),(R Z5640 u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2764,(R Z7255 u28 28),Z2764,Z2764⟩,Z4094⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4562,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5347 u90 90) u96 96),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u44 Z2194 44),(R Z5816 u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7615,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4799 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1183 20),(R (R Z5418 u91 91) u96 96),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2426,Z6811,Z2426,Z2426⟩,⟨Z3545,Z7830,Z3545,Z3545⟩⟩,⟨⟨(R Z596 u108 108),(R Z4981 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1574,(R (R Z5588 u96 96) u100 100),Z1574,Z1574⟩,⟨Z2656,(R Z6994 u28 28),Z2656,Z2656⟩,Z3789⟩,⟨⟨Z774,(R Z5251 u100 100),Z774,Z774⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5661 u100 100),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2848,Z7348,Z2848,Z2848⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨Z288,(R Z4619 u127 127),Z288,Z288⟩,⟨Z1064,(R Z5367 u90 90),Z1064,Z1064⟩,⟨Z2241,Z5864,Z2241,Z2241⟩,⟨Z3351,(R Z7688 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z467,(R Z4836 u96 96),Z467,Z467⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5437 u91 91) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u128 Z2488 128),(R Z6845 u28 28),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3620⟩,⟨⟨Z644,Z5019,Z644,Z644⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5607 u96 96) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2672,(R Z7072 u28 28),Z2672,Z2672⟩,Z3833⟩,⟨⟨Z806,Z5283,Z806,Z806⟩,⟨(R u7 Z1986 7),(R Z5687 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7437,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4434 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z877 20),(R (R Z5317 u90 90) u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2070,(R Z5724 u127 127),Z2070,Z2070⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7515,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,Z4748,Z334,Z334⟩,⟨Z1114,(R (R Z5389 u90 90) u127 127),Z1114,Z1114⟩,⟨(R u44 Z2262 44),Z6747,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3422,(R Z7738 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z541,Z4886,Z541,Z541⟩,⟨Z1461,(R Z5492 u91 91),Z1461,Z1461⟩,⟨(R (R Z2582 u54 54) u58 58),Z6889,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3710⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5209 u91 91) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1788,(R Z5627 u96 96),Z1788,Z1788⟩,⟨(R (R Z2716 u84 84) u100 100),Z7156,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4486 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5334 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u121 Z2119 121),Z5780,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z7588 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4787 u90 90) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5405 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6788,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3475,Z7780,Z3475,Z3475⟩⟩,⟨⟨Z574,(R Z4945 u90 90),Z574,Z574⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5519 u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2638,Z6927,Z2638,Z2638⟩,Z3758⟩,⟨⟨(R u71 Z736 71),(R Z5239 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1837,(R Z5644 u96 96),Z1837,Z1837⟩,⟨(R (R Z2770 u118 118) u125 125),Z7273,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z4582,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1044,(R (R (R Z5351 u90 90) u96 96) u127 127),Z1044,Z1044⟩,⟨Z2226,(R Z5837 u127 127),Z2226,Z2226⟩,⟨(R (R Z3234 u61 61) u64 64),Z7624,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4813 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u20 Z1193 20),(R Z5423 u91 91),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2440,(R Z6819 u28 28),Z2440,Z2440⟩,⟨Z3563,Z7846,Z3563,Z3563⟩⟩,⟨⟨Z609,(R Z4985 u96 96),Z609,Z609⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5592 u96 96) u100 100),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2660,Z7017,Z2660,Z2660⟩,Z3806⟩,⟨⟨Z781,Z5259,Z781,Z781⟩,⟨Z1924,(R Z5667 u100 100),Z1924,Z1924⟩,⟨Z2855,(R Z7361 u28 28),Z2855,Z2855⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4639,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1073 u69 69),(R (R Z5372 u90 90) u127 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u44 Z2246 44),Z5869,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3359,(R Z7694 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4840 u100 100),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u121 Z1279 121),(R (R (R Z5442 u91 91) u96 96) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6851,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3647⟩,⟨⟨(R Z651 u69 69),(R (R Z5193 u90 90) u91 91),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1700 65),(R Z5611 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,Z7096,Z2677,Z2677⟩,Z3858⟩,⟨⟨(R Z810 u96 96),Z5292,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u7 Z1993 7),(R Z5691 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 Z2909 128),(R Z7447 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩,(R Z4355 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4443 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z5322 u90 90) u91 91),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5750,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2961 121),(R Z7524 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4771 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5393 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2310,Z6753,Z2310,Z2310⟩,⟨Z3428,(R Z7751 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z546,(R Z4903 u127 127),Z546,Z546⟩,⟨Z1490,(R (R Z5507 u91 91) u127 127),Z1490,Z1490⟩,⟨(R u98 Z2589 98),Z6894,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3729⟩,⟨⟨Z705,(R Z5216 u91 91),Z705,Z705⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5631 u96 96) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2735,(R Z7192 u28 28),Z2735,Z2735⟩,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4506 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z974 20),(R (R Z5339 u90 90) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u121 Z2126 121),(R Z5788 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),(R Z7594 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4791 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z5410 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2402,(R Z6796 u28 28),Z2402,Z2402⟩,⟨Z3509,Z7789,Z3509,Z3509⟩⟩,⟨⟨Z580,(R Z4949 u90 90),Z580,Z580⟩,⟨Z1553,(R Z5550 u127 127),Z1553,Z1553⟩,⟨Z2644,Z6941,Z2644,Z2644⟩,Z3775⟩,⟨⟨(R u71 Z745 71),(R Z5243 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,(R Z5648 u96 96),Z1893,Z1893⟩,⟨Z2830,Z7284,Z2830,Z2830⟩,Z4218⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4595,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1050,(R (R Z5356 u90 90) u100 100),Z1050,Z1050⟩,⟨Z2233,(R Z5846 u127 127),Z2233,Z2233⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7631,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z440,(R Z4827 u96 96),Z440,Z440⟩,⟨Z1202,(R Z5427 u91 91),Z1202,Z1202⟩,⟨(R (R Z2452 u103 103) u127 127),Z6832,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3572⟩,⟨⟨Z626,(R Z4989 u96 96),Z626,Z626⟩,⟨(R u30 Z1609 30),(R (R Z5596 u96 96) u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2664,Z7026,Z2664,Z2664⟩,Z3824⟩,⟨⟨Z785,Z5268,Z785,Z785⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z5671 u100 100) u127 127),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R (R Z2875 u103 103) u127 127),Z7390,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4654,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5376 u90 90),Z1077,Z1077⟩,⟨(R u44 Z2250 44),(R Z6721 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3376,Z7702,Z3376,Z3376⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z4848 u100 100) u127 127),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5450 u91 91) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2518 57),Z6866,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨(R u30 Z655 30),(R Z5197 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u98 Z1743 98),(R Z5615 u96 96),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u20 Z2681 20),Z7105,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3862⟩,⟨⟨(R u65 Z840 65),Z5300,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2030,(R Z5696 u100 100),Z2030,Z2030⟩,⟨(R u128 Z2913 128),Z7459,(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R Z4371 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4407,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z5310,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2046,(R Z5702 u100 100),Z2046,Z2046⟩,⟨(R u128 Z2924 128),Z7490,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4691 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1084 30),(R (R Z5381 u90 90) u127 127),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u44 Z2255 44),Z6735,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3385,Z7722,Z3385,Z3385⟩⟩,⟨⟨Z517,Z4865,Z517,Z517⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R Z5462 u91 91),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R u121 Z2544 121),Z6881,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3677⟩,⟨⟨(R u30 Z666 30),(R Z5202 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u100 100),(R Z5620 u96 96),(R (R u98 (R Z1761 u66 66) 98) u100 100),(R (R u98 (R Z1761 u66 66) 98) u100 100)⟩,⟨(R u20 Z2686 20),(R Z7130 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4459 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z922 20),(R (R Z5327 u90 90) u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2083,Z5758,Z2083,Z2083⟩,⟨(R u57 Z3019 57),Z7547,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4780,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z5398 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2321 u61 61),Z6762,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,(R Z7760 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u44 Z553 44),(R Z4938 u90 90),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1499 u125 125),(R Z5512 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2619,Z6900,Z2619,Z2619⟩,Z3739⟩,⟨⟨(R u7 Z716 7),Z5228,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,(R Z5636 u96 96),Z1824,Z1824⟩,⟨Z2757,(R Z7248 u28 28),Z2757,Z2757⟩,Z4079⟩⟩,⟨⟨⟨Z141,Z4543,Z141,Z141⟩,⟨(R u20 Z983 20),(R (R Z5344 u90 90) u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5800,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u128 Z3104 128),Z7604,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4796 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5415 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2417,Z6807,Z2417,Z2417⟩,⟨Z3521,Z7824,Z3521,Z3521⟩⟩,⟨⟨Z593,Z4977,Z593,Z593⟩,⟨Z1564,(R Z5585 u127 127),Z1564,Z1564⟩,⟨Z2649,(R Z6972 u28 28),Z2649,Z2649⟩,Z3784⟩,⟨⟨Z758,(R Z5248 u100 100),Z758,Z758⟩,⟨Z1905,(R Z5654 u100 100),Z1905,Z1905⟩,⟨Z2838,Z7338,Z2838,Z2838⟩,(R (R Z4263 u90 90) u96 96)⟩⟩,⟨⟨⟨Z270,Z4611,Z270,Z270⟩,⟨Z1058,(R (R Z5361 u90 90) u100 100),Z1058,Z1058⟩,⟨(R Z2238 u108 108),Z5855,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3328,Z7677,Z3328,Z3328⟩⟩,⟨⟨Z461,(R Z4832 u96 96),Z461,Z461⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5434 u91 91) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2463,(R Z6841 u28 28),Z2463,Z2463⟩,Z3611⟩,⟨⟨Z635,Z5009,Z635,Z635⟩,⟨(R u1 Z1672 1),(R Z5603 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,Z7046,Z2669,Z2669⟩,Z3829⟩,⟨⟨Z799,Z5277,Z799,Z799⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5679 u100 100) u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2885,Z7416,Z2885,Z2885⟩,(R (R Z4319 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4427 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,(R (R (R Z5314 u90 90) u91 91) u96 96),Z859,Z859⟩,⟨Z2054,(R (R Z5706 u100 100) u127 127),Z2054,Z2054⟩,⟨(R u57 Z2945 57),Z7500,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4738 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R Z5386 u90 90),Z1103,Z1103⟩,⟨(R u44 Z2259 44),Z6743,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3412,(R Z7734 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z526,Z4870,Z526,Z526⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R Z5479 u91 91),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨(R u121 Z2551 121),Z6886,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3692⟩,⟨⟨Z683,(R Z5206 u90 90),Z683,Z683⟩,⟨Z1765,(R (R Z5624 u96 96) u127 127),Z1765,Z1765⟩,⟨Z2703,Z7140,Z2703,Z2703⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4474 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5331 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 Z2112 121),(R Z5773 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),Z7579,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4784 u90 90) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R (R Z5402 u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2339,Z6780,Z2339,Z2339⟩,⟨Z3470,(R Z7768 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u44 Z561 44),(R Z4942 u90 90),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5516 u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2634,Z6923,Z2634,Z2634⟩,Z3754⟩,⟨⟨(R u7 Z723 7),(R Z5236 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,(R Z5641 u96 96),Z1828,Z1828⟩,⟨(R (R Z2766 u118 118) u125 125),Z7258,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4114⟩⟩,⟨⟨⟨Z163,Z4567,Z163,Z163⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z5348 u90 90) u96 96),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u44 Z2196 44),Z5821,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3231,Z7616,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4800 u91 91) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,(R (R Z5419 u91 91) u100 100),Z1184,Z1184⟩,⟨Z2428,Z6813,Z2428,Z2428⟩,⟨Z3547,Z7831,Z3547,Z3547⟩⟩,⟨⟨(R Z597 u108 108),(R Z4982 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5589 u96 96) u100 100),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2657,(R Z6996 u28 28),Z2657,Z2657⟩,Z3801⟩,⟨⟨Z777,(R Z5253 u100 100),Z777,Z777⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5663 u100 100),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2850,(R Z7353 u28 28),Z2850,Z2850⟩,(R Z4278 u90 90)⟩⟩,⟨⟨⟨Z289,Z4623,Z289,Z289⟩,⟨Z1067,(R Z5368 u90 90),Z1067,Z1067⟩,⟨(R u44 Z2243 44),Z5866,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3352,(R Z7690 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z470,(R (R Z4837 u96 96) u127 127),Z470,Z470⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5438 u91 91) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2489,(R Z6846 u28 28),Z2489,Z2489⟩,Z3642⟩,⟨⟨(R Z646 u69 69),(R Z5020 u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5608 u96 96),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u20 Z2673 20),Z7075,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3835⟩,⟨⟨(R Z807 u96 96),Z5286,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u7 Z1987 7),(R Z5688 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7442,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4334 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4435 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z879 20),(R (R Z5318 u90 90) u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2071,Z5735,Z2071,Z2071⟩,⟨(R u121 Z2955 121),Z7517,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4749,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),(R Z5390 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u44 Z2264 44),Z6749,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3424,(R Z7739 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z543 u91 91),Z4887,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1484,(R (R Z5493 u91 91) u127 127),Z1484,Z1484⟩,⟨(R (R Z2584 u34 34) u58 58),Z6890,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3713⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5210 u91 91) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1790,(R Z5628 u96 96),Z1790,Z1790⟩,⟨(R (R Z2717 u84 84) u100 100),Z7164,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4487 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),(R Z5335 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2121 121),(R Z5782 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3034 57),(R Z7590 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4788 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R Z5406 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6791,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,Z7781,Z3501,Z3501⟩⟩,⟨⟨Z575,(R Z4946 u90 90),Z575,Z575⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5520 u96 96) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2640,Z6929,Z2640,Z2640⟩,Z3759⟩,⟨⟨(R u71 Z739 71),(R Z5240 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 Z1838 44),(R Z5645 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2825,Z7275,Z2825,Z2825⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R Z4587 u127 127),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z1046,(R (R Z5352 u90 90) u100 100),Z1046,Z1046⟩,⟨Z2228,Z5840,Z2228,Z2228⟩,⟨(R (R Z3235 u61 61) u64 64),Z7625,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4821,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1195 20),(R Z5424 u91 91),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6822,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3566,Z7848,Z3566,Z3566⟩⟩,⟨⟨Z620,(R Z4986 u96 96),Z620,Z620⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z5593 u96 96) u100 100),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2661,Z7019,Z2661,Z2661⟩,Z3808⟩,⟨⟨Z782,Z5261,Z782,Z782⟩,⟨Z1928,(R Z5668 u100 100),Z1928,Z1928⟩,⟨Z2864,Z7365,Z2864,Z2864⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4647 u127 127),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1074 u69 69),(R Z5373 u90 90),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u44 Z2247 44),(R Z5871 u127 127),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3372,(R Z7695 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z488 u66 66),(R Z4842 u100 100),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u121 Z1280 121),(R (R Z5447 u91 91) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,Z6854,Z2507,Z2507⟩,Z3649⟩,⟨⟨Z652,(R Z5194 u90 90),Z652,Z652⟩,⟨(R u65 Z1701 65),(R Z5612 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2678,(R Z7097 u28 28),Z2678,Z2678⟩,Z3859⟩,⟨⟨Z811,Z5293,Z811,Z811⟩,⟨(R u7 Z1995 7),(R (R Z5692 u100 100) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2910,(R Z7451 u28 28),Z2910,Z2910⟩,(R Z4359 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4447 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5323 u90 90) u91 91),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5751 u127 127),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z2962 121),(R Z7526 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4772 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5394 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6754 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,(R Z7752 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z547,(R Z4921 u90 90),Z547,Z547⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5508 u91 91) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u98 Z2596 98),Z6895,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3733⟩,⟨⟨(R u7 Z707 7),(R Z5218 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5632 u96 96),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7200,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4510 u100 100) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z976 20),(R (R (R Z5340 u90 90) u96 96) u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2128 121),Z5794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z7595 u28 28),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z386,(R Z4792 u90 90),Z386,Z386⟩,⟨(R u71 Z1167 71),(R (R Z5411 u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2404,Z6799,Z2404,Z2404⟩,⟨Z3510,Z7794,Z3510,Z3510⟩⟩,⟨⟨Z583,(R Z4950 u90 90),Z583,Z583⟩,⟨Z1554,(R Z5558 u127 127),Z1554,Z1554⟩,⟨Z2645,(R Z6949 u28 28),Z2645,Z2645⟩,Z3776⟩,⟨⟨(R u71 Z746 71),(R Z5244 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,(R (R Z5649 u96 96) u127 127),Z1894,Z1894⟩,⟨Z2832,Z7295,Z2832,Z2832⟩,Z4242⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4599,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R (R Z5357 u90 90) u100 100),Z1051,Z1051⟩,⟨Z2234,Z5848,Z2234,Z2234⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7632,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨Z452,(R Z4828 u96 96),Z452,Z452⟩,⟨Z1206,(R Z5429 u91 91),Z1206,Z1206⟩,⟨(R (R Z2453 u103 103) u127 127),Z6834,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3574⟩,⟨⟨Z628,(R (R Z4990 u96 96) u127 127),Z628,Z628⟩,⟨Z1614,(R (R (R Z5597 u96 96) u100 100) u127 127),Z1614,Z1614⟩,⟨Z2665,Z7034,Z2665,Z2665⟩,Z3825⟩,⟨⟨Z788,Z5270,Z788,Z788⟩,⟨(R u98 Z1951 98),(R Z5673 u100 100),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2876 u103 103) u127 127),Z7391,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4659,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u30 Z1078 30),(R Z5377 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u44 Z2251 44),Z6724,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3378,Z7703,Z3378,Z3378⟩⟩,⟨⟨Z493,Z4850,Z493,Z493⟩,⟨Z1358,(R (R Z5451 u91 91) u100 100),Z1358,Z1358⟩,⟨(R u121 Z2535 121),Z6867,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩,⟨⟨Z657,(R Z5198 u90 90),Z657,Z657⟩,⟨(R u98 Z1744 98),(R (R Z5616 u96 96) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u20 Z2682 20),(R Z7118 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3864⟩,⟨⟨(R u65 Z843 65),(R Z5302 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2033,(R Z5698 u100 100),Z2033,Z2033⟩,⟨Z2914,Z7472,Z2914,Z2914⟩,(R Z4374 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4411,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5311 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2047,(R Z5703 u100 100),Z2047,Z2047⟩,⟨(R Z2927 u118 118),(R Z7491 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4719 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1087 30),(R Z5382 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u44 Z2256 44),Z6737,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3386,Z7724,Z3386,Z3386⟩⟩,⟨⟨Z518,Z4866,Z518,Z518⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R Z5471 u91 91),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R u121 Z2547 121),Z6883,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩,⟨⟨(R u30 Z669 30),(R Z5203 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R u98 (R Z1762 u66 66) 98) u100 100),(R Z5621 u96 96),(R (R u98 (R Z1762 u66 66) 98) u100 100),(R (R u98 (R Z1762 u66 66) 98) u100 100)⟩,⟨Z2693,(R Z7132 u28 28),Z2693,Z2693⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4462 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),(R (R Z5328 u90 90) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u57 Z2086 57),Z5759,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z7566,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4781,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5399 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2332,Z6772,Z2332,Z2332⟩,⟨Z3447,(R Z7761 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4939 u90 90) u96 96),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5513 u96 96),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2620,Z6901,Z2620,Z2620⟩,Z3750⟩,⟨⟨(R u7 Z719 7),Z5233,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R (R Z5637 u96 96) u127 127),Z1825,Z1825⟩,⟨Z2758,(R Z7251 u28 28),Z2758,Z2758⟩,Z4082⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4551 u127 127),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u20 Z986 20),(R (R Z5345 u90 90) u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2189,(R Z5801 u127 127),Z2189,Z2189⟩,⟨Z3106,Z7612,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z415 65),(R Z4797 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R (R Z5416 u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2423,(R Z6808 u28 28),Z2423,Z2423⟩,⟨Z3522,Z7825,Z3522,Z3522⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4979 u96 96) u100 100),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1566,(R Z5586 u127 127),Z1566,Z1566⟩,⟨Z2651,Z6976,Z2651,Z2651⟩,Z3786⟩,⟨⟨Z770,(R Z5249 u100 100),Z770,Z770⟩,⟨Z1914,(R Z5656 u100 100),Z1914,Z1914⟩,⟨Z2839,Z7340,Z2839,Z2839⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨Z271,Z4614,Z271,Z271⟩,⟨Z1060,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1060,Z1060⟩,⟨(R Z2239 u108 108),Z5858,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3333,Z7679,Z3333,Z3333⟩⟩,⟨⟨Z462,(R Z4834 u96 96),Z462,Z462⟩,⟨(R Z1231 u84 84),(R (R Z5435 u91 91) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u44 Z2472 44),(R Z6842 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3613⟩,⟨⟨Z638,Z5016,Z638,Z638⟩,⟨(R u1 Z1675 1),(R Z5605 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u20 Z2670 20),Z7061,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3830⟩,⟨⟨Z802,Z5281,Z802,Z802⟩,⟨(R u7 Z1981 7),(R Z5680 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z7421,Z2888,Z2888⟩,(R (R Z4322 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4430 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z5315 u90 90) u91 91) u100 100),Z864,Z864⟩,⟨Z2055,(R (R Z5707 u100 100) u127 127),Z2055,Z2055⟩,⟨(R u57 Z2946 57),(R Z7502 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4744,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R Z5387 u90 90),Z1105,Z1105⟩,⟨(R u44 Z2260 44),Z6745,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3413,(R Z7735 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z532,Z4874,Z532,Z532⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5480 u91 91) u127 127),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2560,Z6887,Z2560,Z2560⟩,Z3696⟩,⟨⟨Z689,(R (R Z5207 u90 90) u127 127),Z689,Z689⟩,⟨Z1773,(R Z5625 u96 96),Z1773,Z1773⟩,⟨(R Z2713 u100 100),Z7153,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4478 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z5332 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),Z5776,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),Z7581,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4785 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R Z5403 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6783 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3471,Z7777,Z3471,Z3471⟩⟩,⟨⟨(R u44 Z564 44),(R Z4943 u90 90),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5517 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2635,Z6925,Z2635,Z2635⟩,Z3756⟩,⟨⟨(R u7 Z725 7),(R Z5237 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1835 44),(R (R Z5642 u96 96) u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7260,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4570,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5349 u90 90) u96 96),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u44 Z2198 44),(R Z5822 u127 127),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7621,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4806 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 Z1187 20),(R Z5421 u91 91),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2431,Z6816,Z2431,Z2431⟩,⟨Z3550,Z7834,Z3550,Z3550⟩⟩,⟨⟨(R Z598 u108 108),(R Z4983 u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z5590 u96 96) u100 100),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2658,(R Z6999 u28 28),Z2658,Z2658⟩,Z3803⟩,⟨⟨Z779,(R Z5256 u100 100),Z779,Z779⟩,⟨(R Z1922 u69 69),(R Z5665 u100 100),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2851,(R Z7357 u28 28),Z2851,Z2851⟩,(R Z4279 u90 90)⟩⟩,⟨⟨⟨Z293,Z4627,Z293,Z293⟩,⟨(R Z1070 u69 69),(R Z5370 u90 90),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u44 Z2244 44),(R Z5867 u127 127),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3353,(R Z7691 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z473,(R Z4838 u100 100),Z473,Z473⟩,⟨Z1235,(R (R Z5440 u91 91) u96 96),Z1235,Z1235⟩,⟨(R u128 Z2490 128),(R Z6847 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3644⟩,⟨⟨(R Z647 u69 69),Z5039,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5609 u96 96),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u20 Z2675 20),Z7077,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3837⟩,⟨⟨(R Z808 u96 96),Z5289,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1990 7),(R Z5689 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7444 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4439 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R (R Z5320 u90 90) u91 91),Z897,Z897⟩,⟨Z2072,(R Z5737 u127 127),Z2072,Z2072⟩,⟨(R u121 Z2956 121),Z7520,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4750 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5391 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u44 Z2268 44),Z6750,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3425,(R Z7748 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z544 u91 91),(R Z4888 u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1485,(R (R Z5498 u91 91) u127 127),Z1485,Z1485⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z6891 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3725⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5214 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1791,(R Z5629 u96 96),Z1791,Z1791⟩,⟨(R (R Z2718 u84 84) u100 100),Z7165,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),(R Z5337 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u121 Z2123 121),Z5784,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),(R Z7591 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4789 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R Z5407 u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2347 u125 125),Z6793,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,Z7782,Z3503,Z3503⟩⟩,⟨⟨Z577,(R Z4947 u90 90),Z577,Z577⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5530 u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2642,Z6931,Z2642,Z2642⟩,Z3762⟩,⟨⟨(R u71 Z740 71),(R Z5241 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,(R (R Z5646 u96 96) u127 127),Z1871,Z1871⟩,⟨Z2826,Z7276,Z2826,Z2826⟩,(R Z4207 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4590,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R (R Z5353 u90 90) u100 100),Z1047,Z1047⟩,⟨Z2230,Z5844,Z2230,Z2230⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7626,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4825 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R Z5425 u91 91),Z1197,Z1197⟩,⟨(R Z2449 u103 103),(R Z6829 u28 28),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3568,Z7852,Z3568,Z3568⟩⟩,⟨⟨Z621,(R Z4987 u96 96),Z621,Z621⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5594 u96 96) u100 100),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2662,Z7020,Z2662,Z2662⟩,Z3818⟩,⟨⟨Z783,Z5265,Z783,Z783⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z5669 u100 100),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R (R Z2872 u103 103) u127 127),Z7383,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4650,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1075 u69 69),(R Z5374 u90 90),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u44 Z2248 44),(R Z5872 u127 127),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3373,(R Z7696 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z4845 u100 100),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5448 u91 91) u100 100),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 Z2509 57),Z6863,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨Z653,(R (R Z5195 u90 90) u96 96),Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z5613 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2679 20),Z7100,(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3860⟩,⟨⟨(R u1 Z817 1),Z5295,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),(R Z5693 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2911,Z7456,Z2911,Z2911⟩,(R (R Z4366 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4450 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z915 u66 66) u90 90),(R (R Z5324 u90 90) u91 91),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5752 u127 127),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2963 121),(R Z7529 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4774,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R Z5395 u90 90),Z1129,Z1129⟩,⟨(R (R Z2318 u46 46) u61 61),Z6757,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z7753 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z548,(R Z4924 u96 96),Z548,Z548⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5509 u96 96) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u98 Z2602 98),Z6896,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3735⟩,⟨⟨(R u7 Z710 7),(R Z5220 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5633 u96 96),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7217 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4511 u100 100) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z977 20),(R (R Z5341 u90 90) u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2136,Z5796,Z2136,Z2136⟩,⟨Z3071,(R Z7596 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4793 u90 90),Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z5412 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2407,Z6801,Z2407,Z2407⟩,⟨Z3512,Z7796,Z3512,Z3512⟩⟩,⟨⟨Z584,(R (R Z4951 u90 90) u127 127),Z584,Z584⟩,⟨Z1557,(R Z5571 u127 127),Z1557,Z1557⟩,⟨Z2646,(R Z6961 u28 28),Z2646,Z2646⟩,Z3778⟩,⟨⟨(R u71 Z748 71),(R Z5245 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1897,(R Z5650 u96 96),Z1897,Z1897⟩,⟨Z2833,Z7300,Z2833,Z2833⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨Z247,Z4602,Z247,Z247⟩,⟨Z1053,(R (R Z5358 u90 90) u100 100),Z1053,Z1053⟩,⟨Z2235,(R Z5849 u127 127),Z2235,Z2235⟩,⟨Z3318,(R Z7633 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z453,(R Z4829 u96 96),Z453,Z453⟩,⟨Z1212,(R (R (R Z5431 u91 91) u96 96) u100 100),Z1212,Z1212⟩,⟨Z2454,Z6836,Z2454,Z2454⟩,Z3575⟩,⟨⟨Z629,(R Z4995 u100 100),Z629,Z629⟩,⟨(R u30 Z1620 30),(R Z5598 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2666,Z7036,Z2666,Z2666⟩,Z3826⟩,⟨⟨Z791,Z5273,Z791,Z791⟩,⟨Z1954,(R Z5676 u100 100),Z1954,Z1954⟩,⟨(R (R Z2877 u103 103) u127 127),Z7398,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4663,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R Z5378 u90 90),Z1079,Z1079⟩,⟨(R u44 Z2252 44),Z6726,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3380,Z7713,Z3380,Z3380⟩⟩,⟨⟨Z503,Z4859,Z503,Z503⟩,⟨(R Z1363 u28 28),(R (R Z5452 u91 91) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2538 121),Z6869,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3671⟩,⟨⟨(R u30 Z660 30),(R Z5199 u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u98 Z1746 98),(R Z5617 u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2683,Z7121,Z2683,Z2683⟩,Z3866⟩,⟨⟨(R u65 Z845 65),Z5304,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2041,(R Z5699 u100 100),Z2041,Z2041⟩,⟨(R u128 Z2921 128),Z7480,(R u128 Z2921 128),(R u128 Z2921 128)⟩,Z4379⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33974 ok33974)
