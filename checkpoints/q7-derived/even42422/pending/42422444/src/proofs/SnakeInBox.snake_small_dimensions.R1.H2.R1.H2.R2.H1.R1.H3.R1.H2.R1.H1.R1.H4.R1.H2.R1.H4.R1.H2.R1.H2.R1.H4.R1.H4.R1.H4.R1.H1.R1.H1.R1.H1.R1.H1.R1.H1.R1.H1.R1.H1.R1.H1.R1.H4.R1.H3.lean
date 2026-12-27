import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s29287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 8560181067388035842110) (lf 90117)) (node (lf 55528894275619) (lf 105563585773596) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874249) (lf 954875277229064268) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857051963562) (lf 1044936278015803404) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 79791760533807327459983364) (lf 9060286504) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 1144030862041055272) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 1144040757645852768) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 6494001593950499291158) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 14228185172) (lf 5436219409) (lf 5436219409)) (node (lf 1573049) (lf 9372062976718496792620) (lf 1573049) (lf 1573049)) (node (lf 2031833) (lf 6272568599774962565128) (lf 2031833) (lf 2031833)) (node (lf 3449251) (lf 7674593222366639472676) (lf 3449251) (lf 3449251))) (node (node (lf 32437673615379) (lf 112155286896664) (lf 32437673615379) (lf 32437673615379)) (node (lf 13356277955) (lf 102261024538682) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 7969849198544423469064) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 8191291208715307974694) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597573) (lf 3252619) (lf 8560289157077627813956) (lf 1597573)) (node (lf 1368103) (lf 10469687324) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 139651667968076) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 7305586274501646270484) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269899) (lf 94561490010123) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1117018059967332392) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 666609718919331852) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812360920) (lf 7969786155846221561878) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5570224147) (lf 737291) (lf 5570224147) (lf 5570224147)) (node (lf 104466155454634) (lf 112156629106740) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321693) (lf 7969687068957837836296) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 1044936279626416164) (lf 3211535) (lf 3211535))) (node (node (lf 10478164980977407000588) (lf 1117009263874179096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 918839882871832640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777123) (lf 8191291192222633558024) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506497) (lf 909828291610361904) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 11543085096) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 125358553464916) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 7453250299084138692628) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 125351036878859) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 9150449846254446313516) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070629994644) (lf 909831586185822270) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 69826438225983) (lf 8191246163922941165590) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83417800140907063963435012) (lf 15436177510) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 140200686117039) (lf 139646433148980) (lf 140200686117039) (lf 140200686117039)) (node (lf 14966964382) (lf 7231871349203642138632) (lf 14966964382) (lf 14966964382)) (node (lf 3162395) (lf 7453250308979743342630) (lf 3162395) (lf 3162395))) (node (node (lf 1564831) (lf 15435874328) (lf 1564831) (lf 1564831)) (node (lf 47834058006599) (lf 954875276826345544) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 7453151215494289850380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195211) (lf 909831590682116158) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7231862348606289805445) (lf 9060401176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452195) (lf 105557948629032) (lf 11745452195) (lf 11745452195)) (node (lf 7449862223) (lf 1144040757645852758) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 8560181044298291658772) (lf 958517) (lf 958517))) (node (node (lf 1302667) (lf 589831) (lf 1302667) (lf 1302667)) (node (lf 105564995944592) (lf 1035922479141011500) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106505241) (lf 8559919828922833928200) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153061708313116862) (lf 891813891624452122) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 84023517438318590189256710) (lf 94563771711512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575609) (lf 864793387868880954) (lf 12953575609) (lf 12953575609)) (node (lf 1876195) (lf 7674638242969750470664) (lf 1876195) (lf 1876195)) (node (lf 3162411) (lf 1071957877524906022) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 774704902646890524) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 139646433149000) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093924) (lf 828752500785184780) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408215) (lf 1044943977549987910) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286727) (lf 3228009) (lf 7969930293024530235454) (lf 286727)) (node (lf 55528894341157) (lf 10469572636) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 112156629188684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 7674737324360576057356) (lf 7315497005) (lf 7315497005))) (node (node (lf 79174032212100) (lf 116553870016523) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125901) (lf 126450683002920) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912791199888) (lf 126459138850916) (lf 114912791199888) (lf 114912791199888)) (node (lf 13872496543863466164312) (lf 7674593214670058078230) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14026940557) (lf 9328869462) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 12482723892) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 7231799291609604079624) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7305676355290286866468) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 125351037042712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 1144016568389943354) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 7674728314962298044424) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408183) (lf 828759099868315690) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3449251) (lf 8781587036667273412678) (lf 1597575)) (node (lf 6912532515) (lf 1026906483659112476) (lf 6912532515) (lf 6912532515)) (node (lf 59928820162573) (lf 1035944469373567060) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 6125057704176870785044) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217707533) (lf 94564040146955) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243499) (lf 17046683688) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1103489670912180246) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854496202495295672) (lf 936849887629803542) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161191059) (lf 126452897726560) (lf 14161191059) (lf 14161191059)) (node (lf 855786745484361882) (lf 116554004594740) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 6493992579054663139336) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7674728330355460833316) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 704536) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377247941) (lf 9371900858127027437632) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 8560289124092278980616) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178821) (lf 1044936280431722544) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 5771788328) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 6443188310) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 7969786154746709934100) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 918836587893719098) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 94564443029548) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 1044949471014486096) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 7969930271034297679894) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85771907383428) (lf 17046683659) (lf 85771907383428) (lf 85771907383428)) (node (lf 864796144299262110) (lf 737332) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 139652943691934) (lf 7969741112153366380552) (lf 139652943691934) (lf 139652943691934)) (node (lf 3326235) (lf 7674638259462424887334) (lf 3326235) (lf 3326235))) (node (node (lf 14966579355) (lf 85765396955164) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 1026932871938015304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 8559955859918876213260) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391821) (lf 1044939579503476798) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 125353386082328) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 5771952168) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 125351037239386) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 8560226080294565445652) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 954875276826345483) (lf 1433735) (lf 1433735)) (node (lf 483379) (lf 1035922479141044268) (lf 483379) (lf 483379)) (node (lf 53332287332377) (lf 6272559592575707807752) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018049) (lf 7453340374375221149722) (lf 17249018049) (lf 17249018049))) (node (node (lf 10604437638) (lf 5771788312) (lf 10604437638) (lf 10604437638)) (node (lf 12953526449) (lf 8486367067296275890234) (lf 12953526449) (lf 12953526449)) (node (lf 15504007363) (lf 855785093397463048) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 7674728331454972461094) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 8412490002516081475612) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 139646433181768) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644907236) (lf 7305658327697637818380) (lf 16644907236) (lf 16644907236)) (node (lf 3440987) (lf 972891881070067792) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 8191246189211708604484) (lf 286739)) (node (lf 125905692565667) (lf 8412634117704157593628) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893214411) (lf 1117004865827717196) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 7674755338759085572108) (lf 15906676941) (lf 15906676941))) (node (node (lf 9664798854) (lf 6442778635) (lf 9664798854) (lf 9664798854)) (node (lf 130303739076749) (lf 126450683035688) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027423888) (lf 136354877866086) (lf 14027423888) (lf 14027423888)) (node (lf 141303956299993) (lf 828755799991205910) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1450129) (lf 125353654517846) (lf 1450129) (lf 1450129)) (node (lf 32439015923739) (lf 1144019866924613684) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 7969669054559328321544) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326217) (lf 7969786163542802956324) (lf 3326217) (lf 3326217))) (node (node (lf 711654513434574986) (lf 112155958018072) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 125356808634426) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 7674737322161552801800) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391803) (lf 936849888971980842) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3187075) (lf 8560226109981379395658) (lf 1335443)) (node (lf 126455045701766) (lf 837764092583575592) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724082885) (lf 116554675732564) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007735) (lf 7674584206371291693076) (lf 1007735) (lf 1007735))) (node (node (lf 81000834017446539126980612) (lf 11543863340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 1116987273641361452) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 134702523793446) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007725) (lf 7305766419586253045782) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 136348502524000) (lf 12013756563) (lf 12013756563)) (node (lf 4362592287) (lf 1035944469373550644) (lf 4362592287) (lf 4362592287)) (node (lf 53332690001951) (lf 7674584199774221926408) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162391) (lf 8560181053094384680996) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 737304) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839618) (lf 12885688384) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608413863) (lf 6051198665889813790732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 7674728336952530599984) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 9060024331) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 136347495333928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 136347495645270) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 972878684514615316) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 12482723851) (lf 647199) (lf 647199)) (node (lf 11215908654132681310224) (lf 112161729380396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348821) (lf 6124949611188743929864) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304358756543) (lf 8560262110191096102934) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 116558702747780) (lf 10469212184) (lf 116558702747780) (lf 116558702747780)) (node (lf 1144019321196232862) (lf 136347495694388) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585320401457315920) (lf 6494019600652427411464) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 855785095410728998) (lf 3195173) (lf 3195173))) (node (node (lf 12953313437) (lf 918820090991149084) (lf 12953313437) (lf 12953313437)) (node (lf 127007486173379) (lf 1026937269984591944) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273269289) (lf 6272568601973985820684) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244369) (lf 936856486981271620) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 1138712) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 112156226453544) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1035953265466703962) (lf 14966972615) (lf 14966972615)) (node (lf 991351) (lf 6125057705276382412822) (lf 991351) (lf 991351))) (node (node (lf 1695919) (lf 112159514951756) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703204) (lf 11543511084) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 7305577260705321746440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 7453376403172240179226) (lf 3195139) (lf 3195139))) (node (node (lf 48929945329673) (lf 102259413696536) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231119024) (lf 12482838586) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 936849886690279432) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 7969885243834116915238) (lf 3506477) (lf 3506477))) (node (node (lf 15235063971) (lf 954848888547082268) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 136347495694408) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906463915) (lf 828759097855049740) (lf 15906463915) (lf 15906463915)) (node (lf 3318163) (lf 1044953873154637912) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 7969930296323065118788) (lf 1106053)) (node (lf 1026915284114751620) (lf 8412670146501176623132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 125358016593996) (lf 1679437) (lf 1679437)) (node (lf 1648378493358686254) (lf 8560262104693537964044) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 221195) (lf 1105960) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 126450683084840) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933443) (lf 101164197519368) (lf 5704933443) (lf 5704933443)) (node (lf 136905775325369) (lf 828759098526138390) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1543675923) (lf 136348502523990) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 589876) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 7231817306008113594376) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 909828290805055524) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 116554004594712) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 139650460008506) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 8781541966586139164680) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 7674755355251759988778) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3416479) (lf 8560289163674697580624) (lf 1089541)) (node (lf 22542605918217) (lf 94563771711528) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1026937269984690260) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007715) (lf 7453232284685629177876) (lf 1007715) (lf 1007715))) (node (node (lf 95118293049477) (lf 116553870114827) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 837764095133827116) (lf 16040468655) (lf 16040468655)) (node (lf 1098997070630109380) (lf 114361558278224) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105581) (lf 7674728322658879438870) (lf 2105581) (lf 2105581))) (node (node (lf 29139004497941) (lf 15301640203) (lf 29139004497941) (lf 29139004497941)) (node (lf 96114251527134608856825886) (lf 6443155508) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451407) (lf 6272640657369000624136) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 8560226089090658467876) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 786456) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 9371981922920320254016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394310) (lf 828743704692031500) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293511) (lf 7969930285327948841008) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 9328558104) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 954865381221548072) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 136347495694422) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 7969849205141493235732) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187975) (lf 9060401224) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 954857685043019820) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348809) (lf 7010393326728413020168) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773386943) (lf 7453232287984164061210) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 47830836387863) (lf 327704) (lf 47830836387863) (lf 47830836387863)) (node (lf 175926223028272) (lf 1144039658134208564) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806307) (lf 7969759126551875895304) (lf 6778806307) (lf 6778806307)) (node (lf 3227943) (lf 936849888703545382) (lf 3227943) (lf 3227943))) (node (node (lf 12886196380) (lf 85768349745180) (lf 12886196380) (lf 12886196380)) (node (lf 126457663250566) (lf 6443155528) (lf 126457663250566) (lf 126457663250566)) (node (lf 66527500509225) (lf 7674521151578461880332) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424597) (lf 909835988728627270) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852274697) (lf 85771235835932) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068262641749675245580) (lf 116554004594728) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535523156041) (lf 17046683738) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986798679) (lf 7305649325995941199894) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 13690830859) (lf 3288473613) (lf 3288473613)) (node (lf 4228177943) (lf 9371972904725949218860) (lf 4228177943) (lf 4228177943)) (node (lf 16644776148) (lf 8559955857719852957704) (lf 16644776148) (lf 16644776148)) (node (lf 3285391) (lf 6494001601647080685604) (lf 3285391) (lf 3285391))) (node (node (lf 1261056275853246472) (lf 105557948629016) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 5033746499) (lf 112162668904506) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304034852) (lf 1071957875511640072) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309873) (lf 7969903258232626429990) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 10469408796) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 1144039658134208584) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857723248842) (lf 882806691430170636) (lf 130857723248842) (lf 130857723248842)) (node (lf 3490145) (lf 7453367415764194721854) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 7674755366246876266558) (lf 155653)) (node (lf 29140078370853) (lf 9371810766343270563868) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745161) (lf 954875277631717452) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 7453340366678639755276) (lf 1941613) (lf 1941613))) (node (node (lf 79791760605864921497911300) (lf 112159246352424) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 6040502312) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 16643981408) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783975) (lf 828753600967917590) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731940489) (lf 14227767307) (lf 9731940489) (lf 9731940489)) (node (lf 16644571321) (lf 864793387331960884) (lf 16644571321) (lf 16644571321)) (node (lf 16644776148) (lf 6493929528659879837704) (lf 16644776148) (lf 16644776148)) (node (lf 3514795) (lf 7969741127546529169444) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 5771952152) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 12482953274) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 8560145008904202862600) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506485) (lf 8560226090190170095654) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1138823) (lf 3375481) (lf 7969930297422576746566) (lf 1138823)) (node (lf 2751782947) (lf 85768350154780) (lf 2751782947) (lf 2751782947)) (node (lf 59928551710789) (lf 9372062994310682837068) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 7453160227091591118868) (lf 16040911055) (lf 16040911055))) (node (node (lf 1400971) (lf 918828887084204043) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 1144039658134208552) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1103492969312894996) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812360888) (lf 855785094336987158) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 1138778) (lf 10134659219) (lf 10134659219)) (node (lf 104466155454618) (lf 1026932871938015284) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241820749) (lf 8559982879317617229832) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 7305766427282834440228) (lf 3244303) (lf 3244303))) (node (node (lf 1279072873654419468) (lf 6040502296) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 117111747289283) (lf 8486421113790339317824) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643271) (lf 8560226073697495678984) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522881) (lf 936849889374634032) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 1116987273641295912) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062963875027697860) (lf 126458065109076) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 111830139851395718072385586) (lf 7969759133148945661972) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7526974222789667537028) (lf 126452897726516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 9371810775139363586092) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 1103492972131467326) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902529118) (lf 8560181045397803286550) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 83418980732527781374738436) (lf 16644104312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140200686117023) (lf 6443188276) (lf 140200686117023) (lf 140200686117023)) (node (lf 17047478430) (lf 7305658325498614562824) (lf 17047478430) (lf 17047478430)) (node (lf 3195163) (lf 828759099599880230) (lf 3195163) (lf 3195163))) (node (node (lf 1826975) (lf 1144040757645852696) (lf 1826975) (lf 1826975)) (node (lf 56630151028807) (lf 112155958018120) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 7674512144379207122956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244363) (lf 936853188446388286) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 6039994379) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 12885426216) (lf 12550791339) (lf 12550791339)) (node (lf 14027448523) (lf 16643981398) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 7674755343157132083220) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 1105992) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 11543429164) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 5534689829625983565832) (lf 66526426882073) (lf 66526426882073)) (node (lf 1148553160883421374) (lf 909828290133966874) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 86871553228934) (lf 94564442800152) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575601) (lf 7527136375461634375738) (lf 12953575601) (lf 12953575601)) (node (lf 15369789635) (lf 7969786148149640167432) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 7305766428382346068006) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 7822194192156302082076) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 6443188296) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093924) (lf 7453223273088327909388) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490135) (lf 1071965575314260038) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548871) (lf 3309929) (lf 8191327250706466537534) (lf 548871)) (node (lf 55528894275589) (lf 7822338307344378200092) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175202411205714526218) (lf 13690912844) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941733) (lf 7969885229540465754124) (lf 1941733) (lf 1941733))) (node (node (lf 79174032212100) (lf 9060401192) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390243469) (lf 704552) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199888) (lf 9371981942711529554020) (lf 114912791199888) (lf 114912791199888)) (node (lf 1693419988264583272) (lf 7969741119849947774998) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187977) (lf 9060483158) (lf 1187977) (lf 1187977)) (node (lf 16644571321) (lf 918839882200645684) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961290) (lf 7305586267904576503816) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 7969759141945038684196) (lf 3211529) (lf 3211529))) (node (node (lf 102815008792731) (lf 589848) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161600707) (lf 1026922976333529146) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 7969876220142187741192) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424567) (lf 7305703380186586021930) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3473785) (lf 8191327255104513048646) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 10469769244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 14227783764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452495) (lf 6493992585651732906004) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 42334217805837) (lf 94564442800139) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 918828887084269612) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 936831194120192022) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1040507) (lf 972878684648833046) (lf 1040507) (lf 1040507))) (node (node (lf 10403111059) (lf 1106016) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 116554273030196) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 828752500516749320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 7453376408669798318116) (lf 3178773) (lf 3178773))) (node (node (lf 10537312397) (lf 136347495612440) (lf 10537312397) (lf 10537312397)) (node (lf 117111747289221) (lf 12885606464) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 8781695088973470040072) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 7305766433879904206896) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 6040223784) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1062963875027648652) (lf 125351037190230) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007219) (lf 891813891221798932) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 954865381221548043) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 11543314476) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151174) (lf 5460866824533992112136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304358953199) (lf 8191291199919214952470) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 954848892909928580) (lf 85764591550488) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1144019871287689390) (lf 139646433181748) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332690018385) (lf 8191102041038283653128) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391773) (lf 7969786164642314584102) (lf 3391773) (lf 3391773))) (node (node (lf 12819095703) (lf 837755296490520604) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 13690830920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 8781316788803793485836) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490125) (lf 1071961177267748926) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 126452897726488) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 589864) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 126450683084890) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 8560262109091584475156) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695879) (lf 112159514869836) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 11543461932) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 6493920521460625080328) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304291852480) (lf 7453367395972985421850) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 13745439023113) (lf 6442876952) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197695665) (lf 105565599039546) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 882806691161735176) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 7969876236634862157862) (lf 3326251) (lf 3326251))) (node (node (lf 11208532131) (lf 94568469331996) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 125351037239368) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960227) (lf 7453232280287582666764) (lf 16040960227) (lf 16040960227)) (node (lf 3490139) (lf 999913478834339920) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3309935) (lf 8560181070686570725444) (lf 548883)) (node (lf 125905692565637) (lf 112160655638556) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980291) (lf 1026932871938179148) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 7969903243938975268876) (lf 15906676909) (lf 15906676909))) (node (node (lf 9664798852) (lf 125351036780555) (lf 9664798852) (lf 9664798852)) (node (lf 792728653582860428) (lf 737320) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 139653412798566) (lf 1728595) (lf 1728595)) (node (lf 141303956299961) (lf 7305676347593705472022) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1712273) (lf 126452897726550) (lf 1712273) (lf 1712273)) (node (lf 11585104751532957909034) (lf 112155286896692) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825607806998102042) (lf 8559964864919107715080) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 8560081973902582349860) (lf 3178765) (lf 3178765))) (node (node (lf 837756402579759242) (lf 112156629106712) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8338874188302428700867) (lf 126456320278586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 7969885227341442498568) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440955) (lf 999900283755282474) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3219847) (lf 8560262138778398425162) (lf 1597587)) (node (lf 126455515504774) (lf 864785690750451752) (lf 126455515504774) (lf 126455515504774)) (node (lf 130306155323595) (lf 1026937269984641108) (lf 130306155323595) (lf 130306155323595)) (node (lf 974947) (lf 6494001592850987663380) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 102258474123275) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 1144008871808237612) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 111063023394890) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007709) (lf 7453340372176197894166) (lf 1007709) (lf 1007709))) (node (node (lf 14161240211) (lf 139647037456480) (lf 14161240211) (lf 14161240211)) (node (lf 8523358271) (lf 14227767348) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701855) (lf 7969732104954111623176) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 7674755351953225105444) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 139646433181720) (lf 4228112411) (lf 4228112411)) (node (lf 954875284410613892) (lf 1144019866924875840) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127008828350631) (lf 6124985642184786214924) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 7674737344151785357360) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 112159246352395) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 139646432870440) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 125351037239382) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 999900282278887444) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 12483387450) (lf 647215) (lf 647215)) (node (lf 11215908654132547092496) (lf 9150503889449974857772) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 48934106603593) (lf 6272523563778688778248) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388959) (lf 7305649328194964455450) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1237015) (lf 94560953106456) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 139646433230900) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 828755799051681800) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227941) (lf 882806693175001126) (lf 3227941) (lf 3227941))) (node (node (lf 12953297041) (lf 954848888546983964) (lf 12953297041) (lf 12953297041)) (node (lf 113263053914246) (lf 1035944469373550664) (lf 113263053914246) (lf 113263053914246)) (node (lf 66527500738633) (lf 6493929530858903093260) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342673) (lf 972885284000301124) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 136348502523928) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 112156629106728) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 15301640282) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 6272631657866327261206) (lf 8523800679) (lf 8523800679))) (node (node (lf 7600842271574581133446) (lf 1026932874555457612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461703188) (lf 1144008871808598060) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287234073) (lf 7453151213295266594824) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 7674755346455666966554) (lf 3219847) (lf 3219847))) (node (node (lf 1261056275853262868) (lf 102261024309272) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1597507) (lf 1144016568389795898) (lf 1597507) (lf 1597507)) (node (lf 59930162520101) (lf 972878683709308936) (lf 59930162520101) (lf 59930162520101)) (node (lf 3178801) (lf 8191246172719034187814) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 85767947190300) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 139646433230920) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040878283) (lf 7305703363693911605260) (lf 16040878283) (lf 16040878283)) (node (lf 3342687) (lf 1071975470918910040) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 8191291225207982391364) (lf 1138821)) (node (lf 125355399856260) (lf 116558702215196) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 9371972922318135263308) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648386740299874350) (lf 6124994653782087483412) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 352267) (lf 327691) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 786472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 134702523547656) (lf 6107619411) (lf 6107619411)) (node (lf 141303956185305) (lf 7305703369191469744150) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1812111379) (lf 139647305891926) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 136347495497780) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 7305604282303086018568) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 936849888569327652) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 116554675683352) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 9372062984415078187066) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427854647335) (lf 7674755336560062316552) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375425) (lf 855785096081817648) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3441021) (lf 8781695128555888640080) (lf 872488965)) (node (lf 57727112241189) (lf 94564040146984) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 1035944469373648980) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007699) (lf 7674593213570546450452) (lf 1007699) (lf 1007699))) (node (node (lf 112710479093893) (lf 5771788299) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 9150422824656682041388) (lf 11745452199) (lf 11745452199)) (node (lf 1098997070630109332) (lf 114361558327376) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007277) (lf 7453376400973216923670) (lf 2007277) (lf 2007277))) (node (node (lf 46731190542357) (lf 15301959780) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691405487) (lf 126450683002932) (lf 106115691405487) (lf 106115691405487)) (node (lf 105784551419033653416149022) (lf 6494001586253917896712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408153) (lf 8191327236412815376420) (lf 3408153) (lf 3408153))) (node (node (lf 6375858207) (lf 136347495694360) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276964839556) (lf 136352327729216) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9076870068535266394278) (lf 7010429357724455305228) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 8191327243009885143088) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 102263909990424) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431523) (lf 102260621656104) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1035953265466703958) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 7674728321559367811092) (lf 991349) (lf 991349))) (node (node (lf 1302673) (lf 9060483144) (lf 1302673) (lf 1302673)) (node (lf 105564995961004) (lf 954857685445673004) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769431) (lf 7305541231908302716936) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153061708850118878) (lf 7305703371390492999706) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 5838675991) (lf 136347495235608) (lf 5838675991) (lf 5838675991)) (node (lf 175926223028272) (lf 15435874356) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 828759097586614280) (lf 6913024067) (lf 6913024067)) (node (lf 3309863) (lf 972878685722574886) (lf 3309863) (lf 3309863))) (node (node (lf 105563720745104) (lf 1026906483658653724) (lf 105563720745104) (lf 105563720745104)) (node (lf 1035941177349128326) (lf 126450683002952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282128667113555558440) (lf 6125012663782550487052) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490133) (lf 936857586492899398) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926016521) (lf 1026906486276390940) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068532859376786292772) (lf 116554675683368) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750412365) (lf 1035953265466703968) (lf 53331750412365) (lf 53331750412365)) (node (lf 974951) (lf 7453223278585886048278) (lf 974951) (lf 974951))) (node (node (lf 5435957261) (lf 116554273030155) (lf 5435957261) (lf 5435957261)) (node (lf 1396180759832051750) (lf 126455380754476) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1777876) (lf 5682272789415183171592) (lf 1777876) (lf 1777876)) (node (lf 3293443) (lf 828753601907441700) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 1035933474257109016) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 9371864826031473524794) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425541) (lf 7305766411889671651336) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375413) (lf 8191264187117543702566) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 7084387479601361141788) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 15435874376) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857723248810) (lf 909828289194442764) (lf 130857723248810) (lf 130857723248810)) (node (lf 3514795) (lf 7453376422963449479230) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 8191264200311683235902) (lf 286725)) (node (lf 55528357437477) (lf 918820090991411228) (lf 55528357437477) (lf 55528357437477)) (node (lf 99135754527527676485877828) (lf 8412670172889455689804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693645) (lf 7453367388276404027404) (lf 7315693645) (lf 7315693645))) (node (node (lf 79791760605869319544422404) (lf 112155286634507) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577771) (lf 6443155496) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502259728) (lf 17046683744) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 139654621749478) (lf 7305658333195195957270) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1187981) (lf 1144030862041055243) (lf 1187981) (lf 1187981)) (node (lf 16644571321) (lf 918836583665713204) (lf 16644571321) (lf 16644571321)) (node (lf 52233044189259) (lf 828744803935240200) (lf 52233044189259) (lf 52233044189259)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 6040387608) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1026922976333479994) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 7305793433487435923464) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 8781587019075087368230) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204359) (lf 3408249) (lf 8191291226307494019142) (lf 1204359)) (node (lf 3154452519) (lf 1026906483659063324) (lf 3154452519) (lf 3154452519)) (node (lf 42336231399437) (lf 116554675699796) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 7674521155976508391444) (lf 16040911023) (lf 16040911023))) (node (node (lf 1663115) (lf 954857684640038923) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 15435874344) (lf 7449485359) (lf 7449485359)) (node (lf 116562394103954) (lf 936830094205911060) (lf 116562394103954) (lf 116562394103954)) (node (lf 9445854497302812229816) (lf 891813891356016662) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403094675) (lf 139646433181707) (lf 10403094675) (lf 10403094675)) (node (lf 104466155389082) (lf 1035940071326974004) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241820701) (lf 6125057697579801018376) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 7453340379872779288612) (lf 3260687) (lf 3260687))) (node (node (lf 10537361557) (lf 6443155480) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311491) (lf 9371864829330008408128) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643239) (lf 8191327221019652587528) (lf 128108608643239) (lf 128108608643239)) (node (lf 3547567) (lf 972878686393663536) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 1144008871808172072) (lf 57727649128485) (lf 57727649128485)) (node (lf 936861435992506508) (lf 136353669906516) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 828759098391920660) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 425995) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 954857684640268332) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 909831586588475454) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529086) (lf 7674755344256643710998) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117108525670547) (lf 16643981323) (lf 117108525670547) (lf 117108525670547)) (node (lf 140200551866543) (lf 125351037190196) (lf 140200551866543) (lf 140200551866543)) (node (lf 139652943691934) (lf 7453232278088559411208) (lf 139652943691934) (lf 139652943691934)) (node (lf 3277083) (lf 7305703377987562766374) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 16643981336) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 112156226453576) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 7969660049559096819724) (lf 1908841) (lf 1908841)) (node (lf 3260747) (lf 972881985465417790) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73735) (lf 9328869400) (lf 73735) (lf 73735)) (node (lf 12550758563) (lf 1144019866924613672) (lf 12550758563) (lf 12550758563)) (node (lf 14027448519) (lf 17046683734) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 8781559987581718446100) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 589835) (lf 1695883) (lf 1695883)) (node (lf 434227) (lf 1116987273641639980) (lf 434227) (lf 434227)) (node (lf 53332287332425) (lf 6051198663690790535176) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067257) (lf 936849887898239002) (lf 17249067257) (lf 17249067257))) (node (node (lf 86871553228934) (lf 11543085080) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197744817) (lf 7822284280641524072506) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 8191147077034557440008) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 7453340380972290916390) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 774704903854850076) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 125351037190216) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638249700) (lf 7969732107153134878732) (lf 15638249700) (lf 15638249700)) (node (lf 3359067) (lf 936859785516154954) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3162479) (lf 7674737355146901635140) (lf 286731)) (node (lf 88253503491431971867082756) (lf 918820091662532636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175256455500821782538) (lf 112156629221452) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1941709) (lf 8191246158425383026700) (lf 1941709) (lf 1941709))) (node (node (lf 79174032212100) (lf 6040125451) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577765) (lf 136347495612456) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912791199888) (lf 136354743648356) (lf 114912791199888) (lf 114912791199888)) (node (lf 1693419988264583256) (lf 8560036930209727168534) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456905) (lf 9328918614) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 105559156588596) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 7453160220494521352200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 828759099465662500) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 136347495497752) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 12483035194) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041038983332) (lf 8191237149027105013768) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522871) (lf 7969786166841337839658) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3506553) (lf 8560262136579375169606) (lf 1335435)) (node (lf 95668720124038) (lf 125354795368476) (lf 95668720124038) (lf 95668720124038)) (node (lf 100344827939107644646129676) (lf 1117009263874195540) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773452463) (lf 828752501322055700) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 80999653353768227677749252) (lf 1035922481624170540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 94564442865708) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632852) (lf 1103492969715548186) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007707) (lf 999900282413105174) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 786443) (lf 12013723795) (lf 12013723795)) (node (lf 4362592315) (lf 116554675683380) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701915) (lf 7231862342004387381256) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 7674737337554715590692) (lf 3195157) (lf 3195157))) (node (node (lf 86321998758028) (lf 139646433148952) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311429) (lf 12885639232) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805324288199) (lf 5534689831825006821388) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227973) (lf 7453340386469849055280) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 6442876968) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1695823) (lf 126450683035734) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 909828289731313684) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 102260621656075) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 918828888426643500) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 5534653800828964536328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304358953151) (lf 8560226081394077073430) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 116558702747794) (lf 85767678558232) (lf 116558702747794) (lf 116558702747794)) (node (lf 1144019871287689374) (lf 125351037239348) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12986944728738600517712) (lf 8560036922513145774088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440925) (lf 8191147093527231856678) (lf 3440925) (lf 3440925))) (node (node (lf 14966579351) (lf 864776894657396764) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 1117004865827602504) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 5682272791614206427148) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178833) (lf 891820490707484740) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 126453166161944) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 136347495497768) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 786522) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7305604289999667413014) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 112156226453515) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 1026915279752134700) (lf 12550824083) (lf 12550824083)) (node (lf 48933972287513) (lf 828743704423596040) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 7674728324857902694426) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346069) (lf 426008) (lf 48929945346069) (lf 48929945346069)) (node (lf 17248559289) (lf 9150449853951027707962) (lf 17248559289) (lf 17248559289)) (node (lf 1859779) (lf 891813890416492552) (lf 1859779) (lf 1859779)) (node (lf 3391789) (lf 7453376409769309945894) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 864776894657495068) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 126450683084872) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960203) (lf 828755799320117260) (lf 16040960203) (lf 16040960203)) (node (lf 3211615) (lf 1044949475108126800) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548899) (lf 3342703) (lf 7674755369545411149892) (lf 548899)) (node (lf 94569074278532) (lf 9150503880653881835548) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198019) (lf 13690994764) (lf 13893198019) (lf 13893198019)) (node (lf 15906480301) (lf 8560199054298754662412) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 126453166161960) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 139646433181736) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 139654620758136) (lf 5839167571) (lf 5839167571)) (node (lf 136905775456473) (lf 7453250300183650320406) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14027202705) (lf 126453166162006) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909018) (lf 116553870278708) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 6125012661583527231496) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 855785095276511268) (lf 3195149) (lf 3195149))) (node (node (lf 837755303000948874) (lf 13690830872) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1613893) (lf 9371981919621785370682) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 8191246156226359771144) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522875) (lf 1044936280029069354) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3375485) (lf 8191327260602071187536) (lf 1597603)) (node (lf 1035923583015338118) (lf 94562832187432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 14227816532) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 9060286516) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 7084387488397454164012) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 134703731900490) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 7969849206241004863510) (lf 893021) (lf 893021))) (node (node (lf 7748434236364146507923) (lf 139646433230859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341807) (lf 1117009263874179124) (lf 4228341807) (lf 4228341807)) (node (lf 52232909938767) (lf 8191093033839028895752) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 7969930278730879074340) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 125351037239320) (lf 6375596059) (lf 6375596059)) (node (lf 1026932878448541828) (lf 125357211287616) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 6272559594774731063308) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 7969885249331675054128) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 85771235328024) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702001000833034) (lf 864793387331960872) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449747535) (lf 126450683084886) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7305766418486741418004) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 105562176749632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 9371864818334892130348) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882133) (lf 6493884492663606050824) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310388927) (lf 7453223280784909303834) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1677910035) (lf 3489988632) (lf 1677910035) (lf 1677910035)) (node (lf 175926223028272) (lf 15301640244) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 7305676339897124077576) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 891813892429758502) (lf 3162407) (lf 3162407))) (node (node (lf 105563720745104) (lf 85767678656540) (lf 105563720745104) (lf 105563720745104)) (node (lf 1035941177349128326) (lf 14227767368) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738601) (lf 7305586270103599759372) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375445) (lf 999906881764573252) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 774704900767711243) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 1026932871938015272) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 1144040757645852762) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 6493992586751244533782) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187857) (lf 1035940073810214988) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 125355869110316) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769369) (lf 7674512142180183867400) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 8191264180520473935898) (lf 3227907) (lf 3227907))) (node (node (lf 10330573011789929414664) (lf 12482723864) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4765294659) (lf 918836584336949306) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 999900281473581064) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 8560181054193896308774) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 85768349843484) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 15301640264) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040681643) (lf 7969786150348663422988) (lf 16040681643) (lf 16040681643)) (node (lf 3408225) (lf 1044957171689521246) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 8560226106682844512324) (lf 1204357)) (node (lf 1026915284114751620) (lf 85767947468828) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140427) (lf 126457528238156) (lf 51132727140427) (lf 51132727140427)) (node (lf 13503584176538181550126) (lf 828744804740546580) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 614411) (lf 1138728) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 1035953265466703912) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 666609718516678668) (lf 5839151171) (lf 5839151171)) (node (lf 141303956185273) (lf 7453277321781414592534) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812127763) (lf 9328918618) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 139646433034292) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 7453178234893030866952) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 972878685588357156) (lf 3326221) (lf 3326221))) (node (node (lf 1279072873654468628) (lf 1026937269984591896) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 55531042086981) (lf 12885491776) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 8560199052099731406856) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 882806693846089776) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 94564442800168) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 14227865684) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 7969741118750436147220) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 6040223755) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 9371783753541599313964) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 134705745166440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17181868268) (lf 7674737329858134196246) (lf 17181868268) (lf 17181868268))) (node (node (lf 46732801155093) (lf 15436144742) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691405471) (lf 704564) (lf 106115691405471) (lf 106115691405471)) (node (lf 105785658223678075989245982) (lf 828753600028393480) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424537) (lf 8560289139485441769508) (lf 3424537) (lf 3424537))) (node (node (lf 1302683) (lf 139646433230872) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 139650862661696) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 7231790286609372577804) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457353) (lf 882809992917844030) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 9060286488) (lf 13221666949) (lf 13221666949)) (node (lf 11611234467) (lf 12482723880) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 15301640278) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 7674737328758622568468) (lf 958565) (lf 958565))) (node (node (lf 1433745) (lf 125353386082376) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 116559775957036) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287348761) (lf 7453115184498247565320) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153061708850118846) (lf 855785094605422618) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 5838659603) (lf 94561490010136) (lf 5838659603) (lf 5838659603)) (node (lf 21475369008) (lf 16643981364) (lf 21475369008) (lf 21475369008)) (node (lf 6913024035) (lf 7231916385199915925512) (lf 6913024035) (lf 6913024035)) (node (lf 3326247) (lf 999900283486847014) (lf 3326247) (lf 3326247))) (node (node (lf 12886196368) (lf 10469310492) (lf 12886196368) (lf 12886196368)) (node (lf 44535120453701) (lf 704584) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757367775272) (lf 7010456379322219577356) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3539285) (lf 972886383511928902) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926082057) (lf 10469212171) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532857727317475340) (lf 1035944469373550632) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 15301640288) (lf 53331750395977) (lf 53331750395977)) (node (lf 974935) (lf 7674584207470803320854) (lf 974935) (lf 974935))) (node (node (lf 3288473609) (lf 1026937269984591883) (lf 3288473609) (lf 3288473609)) (node (lf 1396180759832051734) (lf 136350985551916) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 16644776148) (lf 6051207670890045292552) (lf 16644776148) (lf 16644776148)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))) (node (node (lf 32437673631771) (lf 12885426200) (lf 32437673631771) (lf 32437673631771)) (node (lf 6644392003) (lf 116560715481146) (lf 6644392003) (lf 6644392003)) (node (lf 130307766132933) (lf 7453340364479616499720) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391797) (lf 8560199068592405823526) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 102265050841116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333810761) (lf 16643981384) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857723052202) (lf 936849886958714892) (lf 130857723052202) (lf 130857723052202)) (node (lf 3391845) (lf 7674737351848366751806) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 8560199081786545356862) (lf 548869)) (node (lf 55528894308389) (lf 85768350007324) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 116561923440716) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 7453376395475658784780) (lf 7315693613) (lf 7315693613))) (node (node (lf 79791760605869320014209030) (lf 116557292929064) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95119232770189) (lf 125351037157416) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027440332) (lf 1144050653250650208) (lf 14027440332) (lf 14027440332)) (node (lf 2039929) (lf 7453232285785140805654) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 6040502283) (lf 11879456909) (lf 11879456909)) (node (lf 2031801) (lf 102260621656116) (lf 2031801) (lf 2031801)) (node (lf 52232909905995) (lf 7010438362724686807048) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 828755800930730020) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 6443040792) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 12482986042) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229092) (lf 7453367386077380771848) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359031) (lf 8191327237512327004198) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3424633) (lf 8560226107782356140102) (lf 1335431)) (node (lf 6912548903) (lf 10469720092) (lf 6912548903) (lf 6912548903)) (node (lf 44535388872717) (lf 1026937269984608340) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 7453178241490100633620) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155085) (lf 94567328825388) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 16643981352) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 936830094608564244) (lf 1744981) (lf 1744981)) (node (lf 9187586568371679461560) (lf 909828289865531414) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013707411) (lf 139647305891930) (lf 12013707411) (lf 12013707411)) (node (lf 102816283967642) (lf 13690830900) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241755165) (lf 6272631650169745866760) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 7453367401470543560740) (lf 3293455) (lf 3293455))) (node (node (lf 10537361549) (lf 125351037157400) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182403) (lf 116561118134336) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726957799) (lf 8560262102494514708488) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457347) (lf 999900284157935664) (lf 3457347) (lf 3457347)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 112155286732840) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062963875027697804) (lf 139652204838996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007267) (lf 7674638249566820237332) (lf 2007267) (lf 2007267))) (node (node (lf 139275) (lf 1138740) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 94563771940908) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 972891876976427088) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902398014) (lf 8191264178321450680342) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108525670533) (lf 16644137080) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200551866527) (lf 126450683035700) (lf 140200551866527) (lf 140200551866527)) (node (lf 139652943691934) (lf 7674593206973476683784) (lf 139652943691934) (lf 139652943691934)) (node (lf 3293467) (lf 7453277330577507614758) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 774704900767809564) (lf 12819095707) (lf 12819095707)) (node (lf 56630151012419) (lf 112156629106760) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500755045) (lf 8191020978444014092300) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342667) (lf 999903583229689918) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 9060483096) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 116553870278696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 1144050653250650198) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 7969930269934786052116) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 1138760) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 94564443177004) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 6124985639985762959368) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249067201) (lf 999900282681540634) (lf 17249067201) (lf 17249067201))) (node (node (lf 10134634630) (lf 116553870114840) (lf 10134634630) (lf 10134634630)) (node (lf 17248559295) (lf 864793389479493690) (lf 17248559295) (lf 17248559295)) (node (lf 1892579) (lf 8560081958509419560968) (lf 1892579) (lf 1892579)) (node (lf 3260715) (lf 7453367402570055188518) (lf 3260715) (lf 3260715))) (node (node (lf 6644080675) (lf 774704904257503260) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874311) (lf 737352) (lf 57729796874311) (lf 57729796874311)) (node (lf 16644907238) (lf 828753600296828940) (lf 16644907238) (lf 16644907238)) (node (lf 3391835) (lf 1044946176573243466) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3244399) (lf 7969885260326791331908) (lf 548875)) (node (lf 88255274378863047984037892) (lf 918820091930968092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500754599946) (lf 13690945612) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941677) (lf 8560181039900245147660) (lf 1941677) (lf 1941677))) (node (node (lf 9195012228) (lf 9060483112) (lf 9195012228) (lf 9195012228)) (node (lf 130304007577741) (lf 6443188264) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027440272) (lf 139653278580836) (lf 14027440272) (lf 14027440272)) (node (lf 1693419988130267224) (lf 6494019608349008805910) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14026940553) (lf 125353386082390) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 12885426228) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 7674521149379438624776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 7305703376888051138596) (lf 3293449) (lf 3293449))) (node (node (lf 6862900449933387776138) (lf 139646433034264) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 1144016568389992506) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 8560172030501967134728) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 909828291207708714) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3539321) (lf 8560289158177139441734) (lf 1597579)) (node (lf 1035923583015338118) (lf 136349911810076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 1144030862041071700) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144045712428351662) (lf 7453223277486374420500) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81000833945388945089052676) (lf 11543085067) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 11543150636) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 101166076616740) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007675) (lf 1044936278686892054) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 1138784) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956091) (lf 1026937269984591924) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 7305649318299359805448) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 7969885242734605287460) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 6443188248) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 1035933474257371200) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288167) (lf 5682263784414951669772) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342661) (lf 7305793455477668479024) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 9059893259) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 426024) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 737366) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 936849887495585812) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 1026922976333217803) (lf 385035) (lf 385035)) (node (lf 11215908654132681342992) (lf 8412634126500250615852) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 6051162634893771505672) (lf 1777753) (lf 1777753)) (node (lf 141304358887615) (lf 8191327228716233981974) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 116558232961156) (lf 85767946993688) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019871287591070) (lf 786484) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401457348696) (lf 8781397851398063046664) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522845) (lf 8560081975002093977638) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 85766739132444) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 116554675683400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 6051207673089068548108) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211601) (lf 909834889216999492) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 1105944) (lf 1237127) (lf 1237127)) (node (lf 59926672416811) (lf 112155958018088) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 136347495694426) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 7453178242589612261398) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 112156629106699) (lf 1695903) (lf 1695903)) (node (lf 102266595197074) (lf 1035922479141093420) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526426865689) (lf 7010429355525432049672) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 8560172040397571784730) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346057) (lf 864793387331960856) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248559281) (lf 1035930175722291258) (lf 17248559281) (lf 17248559281)) (node (lf 1859747) (lf 909828288926007304) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 7674737338654227218470) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 918820090991247388) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 786504) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960171) (lf 7969759128750899150860) (lf 16040960171) (lf 16040960171)) (node (lf 3244383) (lf 999917876880851032) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 8560199085085080240196) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 954848889352650780) (lf 125355869642914) (lf 125355869642914)) (node (lf 927853687049044106) (lf 1117004865827766348) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 7969930265536739541004) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 327687) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 125351037239336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1103464381204840456) (lf 6107603027) (lf 6107603027)) (node (lf 136905775456441) (lf 7969759134248457289750) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 1106006) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 6443040820) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869909) (lf 828747002958528520) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 891813892295540772) (lf 3244301) (lf 3244301))) (node (node (lf 837756402512576650) (lf 1144026463994478616) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734412128323) (lf 136351925076026) (lf 46734412128323) (lf 46734412128323)) (node (lf 56631493189671) (lf 8560181037701221892104) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211583) (lf 7453340383171314171946) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 8560262142076933308496) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 918828887084204072) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 1117009263874228308) (lf 130305886871749) (lf 130305886871749)) (node (lf 974899) (lf 7305658332095684329492) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 112155286732811) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 837764094462738476) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 111063023444042) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711434936395595868) (lf 7305793441184017317910) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1220629) (lf 139647305891936) (lf 1220629) (lf 1220629)) (node (lf 8523341883) (lf 6040502324) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 8560027915313891016712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 8191291207615796346916) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 126450683084824) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276495052932) (lf 126456722931776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 6493920523659648335884) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260743) (lf 8560181059691454447664) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 9060024344) (lf 11074117765) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 102259413696552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 786518) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7453340371076686266388) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 12885426187) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 954857684774584364) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106603545) (lf 828739306377019400) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310257855) (lf 828753601236353050) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2080579607) (lf 5771690008) (lf 2080579607) (lf 2080579607)) (node (lf 21475369022) (lf 1117018059967332404) (lf 21475369022) (lf 21475369022)) (node (lf 6913040483) (lf 7453250292487068925960) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 909828290939273254) (lf 3211559) (lf 3211559))) (node (node (lf 10604478608) (lf 85767947091996) (lf 10604478608) (lf 10604478608)) (node (lf 126457193447558) (lf 6040502344) (lf 126457193447558) (lf 126457193447558)) (node (lf 57731139051561) (lf 7453160222693544607756) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391829) (lf 1044942878038360132) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852209157) (lf 837755296490422283) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926403915789) (lf 13690830888) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 16643981402) (lf 1712209) (lf 1712209)) (node (lf 1040503) (lf 828752501456273430) (lf 1040503) (lf 1040503))) (node (node (lf 1140957193) (lf 13691314252) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461588500) (lf 9150611975841031946284) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426767385) (lf 7969660047360073564168) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 8560226083593100328986) (lf 3260675) (lf 3260675))) (node (node (lf 1261056275853262856) (lf 1144016568389681176) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 5033730115) (lf 8486421110491804434490) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 1044936277747367944) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 7674755353052736733222) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 1026906483658752028) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 1117018059967332424) (lf 57730333745221) (lf 57730333745221)) (node (lf 15235375275) (lf 855785093665898508) (lf 15235375275) (lf 15235375275)) (node (lf 3440993) (lf 1071984267011932264) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 8560262135479863541828) (lf 1335429)) (node (lf 125355869642884) (lf 1026906483659030556) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928820162635) (lf 136353133035596) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503584176538181550126) (lf 7010438369321756573716) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1155211) (lf 136348502523944) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 15301640232) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 1103463281961631756) (lf 6107586627) (lf 6107586627)) (node (lf 136904835801273) (lf 7674638250666331865110) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3422740499) (lf 125351037190155) (lf 3422740499) (lf 3422740499)) (node (lf 102816351084699) (lf 954875276826345524) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 7674539163777948139528) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 999900283352629284) (lf 3162383) (lf 3162383))) (node (node (lf 1279072873654468620) (lf 14227767320) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926090784102505085681668) (lf 1144019866924679232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 7969930263337716285448) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 891813893100847152) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 1026915279751708712) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323533) (lf 1117009263874277460) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 828755799856988180) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 9328869428) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 105564659515436) (lf 16040452267) (lf 16040452267)) (node (lf 1098995421161226388) (lf 127555697860712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089087) (lf 7969885235038023893014) (lf 2089087) (lf 2089087))) (node (node (lf 46732801187861) (lf 15435874315) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117051) (lf 136347495612468) (lf 140200686117051) (lf 140200686117051)) (node (lf 17047478478) (lf 7010510420318724866056) (lf 17047478478) (lf 17047478478)) (node (lf 3490073) (lf 828755801064947750) (lf 3490073) (lf 3490073))) (node (node (lf 1302679) (lf 15301640216) (lf 1302679) (lf 1302679)) (node (lf 56629748359235) (lf 9372062987713613070400) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076843046387410583718) (lf 7305577262904345001996) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162443) (lf 891817192172601406) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 112159246352408) (lf 13221798021) (lf 13221798021)) (node (lf 12550774955) (lf 1144016568389681192) (lf 12550774955) (lf 12550774955)) (node (lf 7449731143) (lf 15435874390) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 7969885233938512265236) (lf 958549) (lf 958549))) (node (node (lf 1695889) (lf 126452897726536) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 94564443144236) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426882121) (lf 7674476113383164837896) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153061708849987774) (lf 882806692369694746) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 5838725143) (lf 864785690750451736) (lf 5838725143) (lf 5838725143)) (node (lf 106115691389105) (lf 17046683700) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 7305703361494888349704) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 1044936279760633894) (lf 3457321) (lf 3457321))) (node (node (lf 12886179984) (lf 774704901304713244) (lf 12886179984) (lf 12886179984)) (node (lf 48933166964805) (lf 136347495612488) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835916005) (lf 7453178237092054122508) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359063) (lf 999907981276201030) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79790579942186610048679940) (lf 3489988619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532859376786243596) (lf 14227767336) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395921) (lf 15435874400) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114800375) (lf 8560027923010472411158) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957257) (lf 1035944471588290644) (lf 5435957257) (lf 5435957257)) (node (lf 1396180759026647062) (lf 139649520484396) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 16644776148) (lf 6124994647185017716744) (lf 16644776148) (lf 16644776148)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 1144019866924613656) (lf 50031738724379) (lf 50031738724379)) (node (lf 97322144410151951708749891) (lf 9371900854828492554298) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307766132901) (lf 7674701293364533772296) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424565) (lf 7969930279830390702118) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 9371783744745506291740) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 17046683720) (lf 48933703852041) (lf 48933703852041)) (node (lf 129757540335786) (lf 999900281742016524) (lf 129757540335786) (lf 129757540335786)) (node (lf 3424613) (lf 7969885257028256448574) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p29287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa8e0c0ed05bd46fe13482d8a37b0da414582e08de7005c06a86f30de146ee3f88768a37301bc0e68164a36f0d8418547ad90421eb28dac1ed052d46ce03781bf02c91eee3cc87baa3630d7c16f5135a26a03528d7c1ed042946b639080d48df30c3c06a86f9030946ae8c5835ca3531a1c18341638246058a8d3c06501ee02b404091a5a2d21c5a128c30f04a1468e28a849b0a561432888c071222146660769198a343026c12851818cb646028cfc2c906b9467619783548f2320e43c8519b90221d9a8ccc0db05bd0236036804f0119465e34f830aa32b044416f519380e611941e9c38107a546463b487f10e35463e15a82dea31b027c083828b22ad462e413879e8df71da400b87f10df508b615a822ca3131a2c8c3c6b7104a20e441b518584961d7e3c0868d902e1d7a0b3c06f0246059a277c65b092e13bc28b868c8e071c0c3ed5111856a44428c1c4910a9d4606335868aa2ff211c3f3c8390fcd209e4148826a1e31c9c06a47e38fc61fec42547d790721f5a859c66105ce0bca3b0c76121660b2a3c7c35521e21e3a363c6750a5e1b1a8bec2e705e145ee1748337062945e608291149087211442190fa8e5b1cb4419870aa2ef196c17383150f1e2114411868aa2eb11a4079475b838e0d42081c1030eb5058e03781cb02c5022e00e808aa2e70d8408581d4a2e303543798762a2df20c43b0516d80a242323acc8210eb145ae0e58168a2d32084386416980de05a28aec069047a4572047c04f011d459e1a982d0a2cb21143c75163822607728b0c0ef06a145063b191410599457e027908ca2bb00f403f471590661c528add1190599417e32186b720be20628acc71f0ec203540c182568e0f1c1c363515780ae03028a5c09b00d207a48a5825322ab1d5c8a9c8330ec54546034914aa26b1c7c41887128eb7027c02680c08dff013402781ac8dfb1eec06a86ff0e511bbe3aa875b0dde1bf438487b92269453e39180d4a26b44d404147b590421ed28a6c755229707a41155149835607528a3c37909920f3a8a2c0512101450e05682cb0e2a45064198774a27f013c044513d814a44ee23180f2a273208439a51378e6a208439147798dfa1de289ac007079544ce02b8214a22b027c0d591148e6320c43985131840e2aba88bc07f01aa445c384512f858244b6038822ca25720443a25129840e314a891d1230ea91f1641887548e8720cc3a147b190621ec237cc7430de720cc390400b830e1d0c3a286f30df21c843e280d5001610220c9c0a10325449e0818088a24b048c0b1512390621c22890c8330e59447e37e875aa23b0134044421f8eb6035437e8726842f085c00f821e832f02840958196a2370b2c88cc0d50ee6445e418871ea22b0154060511380e20b04888c1eb0459443e25b814ea21b4144344510b856e41fa884c07307020f5a883c021006a0852882c05320d51c1e4218707106b20d435b5053821a0b723c6c0a1032d0d36335905286970d34076834a8e0b1c143c650e5a1ca1e3a0fbc1f503ee1962346c4ad0fb61a34381c7031059440e33386bca20314842a750ff816a112a87ec66d0b9a1a2287dc66b21d1436686c878ea1f320943bec8390ef91c0641387010f3e0d5287bc2c706a943d637787cd090543ce07885468f431fe438187a106ad43c6383879aa1df07b402b8218a1db19dc36350eb8f361e1e4228786a1d31aac363477f8efe0d5c380879ea1cf210c872c8450ef5438e17990a18d6e42843bf50e18cb61a3286fc15b05f91f6641487d8a1bb19fc36e473f8e061cfa86dc07d09c234423f2c8450fc943664228822a1af1c043c582fc8fab1f543efc8450fbd1d363a690d590521dfa869c67d09ba43460ad84cca19f191c35e50cd857a099a865c6110752110a864c689218f1534248c82710521fda243c48701be1242862c6e50d45430e32f84d3092a12aa860c01d00660eca85fc1ef03da0c9a85ec471212142ee19f8322a0ef0e2483b50b9a172367c1f38d92a17342ac6d183eb1b2142de0a48031043542d61668755216720c43b950b181b6037c2a050af8dce1af2856c0df01de075a855c3fd07ca365a854c07307a5022e085808aa14f1edc39bc8110e6d16b62d185ad0cb1429607280eb006d428e35b87ff214320a441d509f83de07c432c509d80e611ac1e9509b8cfe14fa84cc69f0a05425e0859095837e0752849c4672123070c2a0508f8d021a9a846c10b2101077e06c80e703b507660ef80db03b11aa633186a8a117198c33f86a4a113119c247508785be421607681daa10701b4046c10d01194206036808ca0ff044483ec36905bd41ee33f86830bc141e615c862ea0ef02942358416a0eb070c0eb5069814a0e0c834507388ca150e039838107a914fe2a180ef0a7d41c6232848ea0df070c836c4670a8941ae036810f011541a62188463082d419e23283d2a0cb19c427a868ca0c7142c830c6b70fca417e4228834a0bb07cc133505b8cb61a2c2bb88250ffb20e43fe50598c2a1af282bc5b50469415628a850ca0a71a2c36290519046413e4228842a09b196c33784e30d19412e0998190a08f411c61e904989aa315a823c4db09ce30aa822c65b0bb213c434750438cb619c434650418942128c01b503f8d5e0ba41968312846b07cc15d8234a07b1454356852b0936142a344c65b0d11) (ReplayFast.packedGroup 6 0x1bd2404c82110111d4e41087528e5f208439747fb9062471a376c8310dd91efe418880c8f4b20c43df47a38f4a1e8a3cac7a50f291e163d287848e9f1e943a747f98ff61fe23f5c7fb0fd51f6e3fd87da8f971fec3e5437f902e0dfa403c817100d1ef640b87bc9003205c40046f7908a1bda3ccc79910291fce3cc87f28fa71e643e947af8f321eba3f8c7f11025202e3f8880a8de320cc37847ab90661eaa3a8c8330ea11ade42086b6906f20fc35b481f906e1ada40ec83d0d6d206641d86b68c87207c32147a7903a190a37bc8190c850dfe3d3837e802f1bdc00b46f58dea005a378c6f1002d1bb63768016845b01c4116508f8cc245f2838c6ad23451b1e35586c6a0cf07048b9505d8146433282bc6632189412e331908ea00b01cc8334fad821e41c220bc0a5082d031604f80c48b0f19942c34f7b80e2415a118c071046108be038822e846701c411942678146099a7a3c0a320b91a8633186a08977199c25d409180da0242061c09f0185030604f80c082cb01bc0b245858cca16122c6c6650b19162633285888b1719942c544c18cce130225ec667097912e633384b8897f199c25f46a38cc61a8a353c6630d4d1a9633186a49d8f02848254191814206420c7c0a1031d0656050819487af01cc1eb43d980e60f6274ec38921393a1e087914480a7014c846423580e208d23b0c76104a5204630886bc8f2f33cc0cd8cdc8eeb01bc892476f8ada00da3b4c6eb0d791d8e3c08755902e1dba3a2c0fd22b91d061b686bd0c22086239ac105078206640eb408f811e1c860df81688e1b04140eb42cb84a61d8c3b488330fe21dd438d82cb015a0d4c8f9453584da09ac6f143c1813606cc187922303090356026806f224d022e03781bf0115023e06a808f1eca3eb47748f9723f6380c1e083dba2da3c921e0c2a1013207a413682530ec620cc3ba80f9067308dc166408f811e3d1c17c8e9c811f47ec047833905f23a5219cc2a3013607a417c8e6f1bae0c3c12b876310661dd4753826d01f245b473d8237243a0b2a047c2a300da3d0476c8e871bd6026c0d9830f023a09b412a87690fe21d1c0c2819b011e38e2167c6150885035616783391eca3eb47748f971afa3acc150823d013207a407e80d502d6395c08283c081ab035408e81b101fa07a404c82a100d20f6c72b870d020a445413482530a6a41d4802470d87b606ac72b45398b020ed21edc11d01fa07a404c823d054201a401e915d0e1220c4376875522b2005c115844d06e60f1c7fd807307a701a41e983db0e12163c418914c87a701fc02083d31ff1035607e81e9013208f4150810501aa05ac72b83c18356445413482530ec620cc3ba922b0595035608e81b101fa07a404c823d054201a429c914b04a6163c3b287630ed2208441987f10e1a1cd4390874722ba01fc043816101aa061c72b8039078211340cc81491ff60f56012803307a914e608280fd0132027c134826b22f23c9472b805722ba0304384819910621d040c34339859e0ce47a38f411a8a3b64743809b061e06cc08e8745031206140cc80fd00ca026c151810510221d8c41987210a7203547bd844d212114e63b188330f2e1c8429c48118136027c12b825503ca09a48ab8efe8a6b1d943b1882110661cd4390853502c11d16187809b05461d14408876704ae09540f081e504d244cc77f4339859e01a415682f91cde3a746868e95013206cc07e830f03d2095c3b1876910661fc439087970e8e035422692051d8e06cc08281c306720d4c0ea922d813206640d581850236388a19cc1c3055a0ce435f8544a40b03f406a844d240a3b14912c109091d48761a98300859f489490e8f471e82351476c8deb0546026c18780fd007609b412a87630ed220cc3f887750e3602b40cc922b05460b3a29cc0fd00ca0a8c06a8539067248ae1a981d8a43b0be490e8e6ea45301cc1ed52278226123a29ac53501a948967b28fad1dd23e5c6be8e03054202640f4823d01fa09b48a08252a447466c12b52218d3e140290fc1c30a8d466e8cd8744a43b026415682f91d3a343474a8dd7047a03f418781e904da450412b521b9f4208f46b752199eae485e17c8ea68f8f1e643e3521590621d02909c09701f209cc02280aca423041c16f520f858644b2906c1bf01e5482e0f5821aa413036c06f8548a2e345c412b508380a2420a903c4710b854816080845301a91c9639280d4a4070da41805201822a119407951ff88ce03ca8e8c01723a21c5a044c027003e02228fed135016127ee19989faa3f70134846408b81160592049c053012547e615c82dea1eb09a4166471f81aa43d438f51f78f621c2237ec065013a1bf48ea51f58e861eca8f9c19903a91c9e06a87270fe2204c360861ca3e303543e08720a3df1ecc3e0c8330f8147b605182b301e547ae08880f2a3d3019406a871f10621c240418005043d479e08881d6a3cb0da40ea513781aa44dc0b051e380e20ad4079448187ea12028f0c0df01e20b728efc03b0161477606a87270fe2204c30e51db81be0b7a8ecd1690ec94756227806506f247528ebc06523ab0fa41e5472381aa1c8c8b48082a3a70a2c89947298e5203528e8c8210de9473e25b8502a39b036c8e5c0ed05b947268b487d0a38f1c7c06a421f843e08aa40dc8391036190a8e2c05b0291470e0328239007e)) (q (ReplayFast.packedGroup 6 0xda49208e4c9027457c7114103820600440f4808f102635f466e83c105f2046c6868cf3037e06ac92081d49027040c00881e923f6380c1e082f90236375c4098dc08207040c00882a703d2026c034885b1afa337418781b3013e095c8a991ad05f21134686806f2419216e00882a703d2026c034806d23f6380c18781b304ae454c8d682f9089a375c0df80f3064a216a77fc1b303623aca081c199011e421416a83691bf6040c6b74ed9883202ba008c08f002238e61b18deb856e4652165c36303820752008c2cb1a8a3d047b282a923a637ac07b9243008a3bfc01d8ed900221c240408713015e02b413492491c723d9c7bb8419011e04447bc80f124820b627bcc11109153d9e02d83f51ef23d9a924c0110e56046c876814303c20e6410a805f1ecd49061b481672431474e921808f020e3d0476c9241035638e48e98f65248f0adc922c36305bd474e08d91d30781490e0cc9241811e3d5c41dc369107548fe0e78348a47b0044384807f000600141e04011861e0aa490a916f2476004412b51d383c207948e98efea4770c3c0d98184a4730b7c078922485973b6404782cb247148de1af9236a4733d5c8af8e391bd604347a0836922da3bfc0f290ed1eca48de15b82de85970b2c047433d867a03ca91ac62f1f43159c2ff483986ea0f22165c06d1071023e04782cb1f4148ce02f83b2a46300cc85442cb811e0b2c7c751d788ea475a917c471245148ae1bf87a6a44711c41ec521b8ac217fa902d12102850b2e04782cb1dc548061c091df88e242a28ebc6d91c2501161388044a2b300ec07b9158a38f0b9c18951a7884e02ba047d14d011d465e2c083b522fb00d410d515785e21df43ce8354a16f1a7c2f450b5870242a2833c03507693cce3fd87290e121eec04180070791385685a822a9c270b14317471b8952050a29ac1cf0a810b2e8ab808f0596384c11e823703d214d48af914d243514d614f85351bf6393413680f90336010c8ac4535853e14d412991bb0e363ccc08080f91c2a33747438de29e67471c846916d20ce00e485b8de28a6b09b429a916d19b938566cd916d1e65384e91191fb24351c360e081dc85971c348eb9157011e0b2c06e811301fa07a470991df1c2a03f40f4829f06c2058c8be81c103d2375c0d8811d22e6095c3b3912b030a44760cc81d89c2b07040f48e151b8205ac0b48dd69c2b03f48be4e1381fa07a414f911d038203f414f836123221c2403f8087007638441ff84011c26465c70a519183d245bc12b9173861a0d2288ecdfb04da00ec8b942cba2ae07a48eb808f03820b2c3869204859703f414f809b04da00ec16550b7833202b265bc6bd0c22085a65ac6d90a9132ce0c2919b04ad1c368eb80fd22ae07a404d808f038204143869223234e04140e080fd03d239340b58ea7196a447478c81dd0382015c082809b06a60d9c3b086bd04d20314308919102c91c360e09223245607a4034829f013632cc65b90b70e1a39340cc9200a45703f414f826b22ed488e08281c1243b0d840ee520182361d1401e87090e161f148b786ed2242454412b855b0282050c33d8311211e126437b877aa3af455c047920123ae03e4902d14d1bf5475e0f4809b23ae3374136876106a60c046b75201811e47ec8a68d6ea3fb10fc06251c799ba1e5c8e38cf2a3af45b48eb51df9bf645f6136917ca3b311cc07951d783d214d48be51c7808602b28d3d179035609a43b0835303a944760f4829f04d644728d1c60d0d794646018821ca2fb0a7c88e4f7d8b020eda7bcc3ff08020fa47bc8f7d1eda12dc8bdc58107020eda8bbc1e5007e45ce12991d900fd45763078296808b01140f29159815a46441295157811e3d5c8a6c3610601452e35b91478f460d5a1c3c387070a19628a1c0570522110406251418d3a0c0a89fc2c50d9e0d3a845c6e5211544ce17d91278f0e1dea892c29f04d6079488ed14104a544560279080a1db066c85550cd906e1fe42a650c5854208dc84ec0f9008a09cc84e50b98226122285bc1ab0e1942ae08d83c0801702740054761853e1d8284ec0972285421e04b91fc843f01a410f47078d561c1a82ac67122ed1bf622b86fc8ddf01ac37743c185520f02128c09b04a1120607f8480908b11648a34841812e469a1a6c6ab069920fe2e290b8907b016c85b483b8222421a41cc10d223920ce0399200906311448eb4829812e477a410c6af22f5207e35590ec902f0ffc855408380ca020a03fc06500fd0216032808481030194040408780ca021a289c6ad0a25143e356850e8a171ab4285418581320612058c0970161094e04d8252830f02640c34189813206221e5c06b079502b604b80ac8817027420543c980d60f221e7c06b079d0f3603583cc845701a4115416180ce0582204c09d0811103604e840c815f025c05742f58cc20bd2179c66105e50bde33082f6895f197c25744ad8cbe12b2178c66105e1095e04d8256881f0274207468b8cb61a2a361c6ab0d850c4e35783128a231ab4288450d8d5a143240ac6ad20a90c5e3578316862b1abc18a468f8cb61a3a255c65f09551b1635586c48d931aac3644255813609522bcc65d0af115d632e85748aef19742bb481380de44fa3c5c8290f151cf6414873c8fff20a43ff480d9072207a3e4c8390f911db641c876c8e9720e43a546f59042) (ReplayFast.packedGroup 6 0x66415b8dfb237e456239ac735195b04448e087a68e6b0da49208fc08e1b45e40d58055051e05443339094878f044438686f9037e1cd41b183c68e6b1c341dccfc103d21cd41dc470d82220da43868369195a1e9a659c09f035932b60f481bf1ff2046c0b58eb3223a0f023d3c11103b90f1e0ea83c703591be637c8ea68e6b07a415392171c9a06fc08d87348df305ac726437f81da0772165c11d02d60f0472b40458196023c088804522be1be40ee81c1037e3312022c11103d2011468e82cb0332491c66042cb907635ba022c2a721060b2c76a837f033201148fd8dde86ff20ec77142cba1060a9c0f482cb033204448fd924706fd0b2e088883b05951be61b192411af90e368fd81ac859747ec16580d486ff0dfc70180451e490dfe1e0837f023601146e0428b83d2366c7798e63022247ec9238e1121da400a081c38d07161962065c7a71ead022e04d82a90df1021604d82a9061e45c2008c08f0022040c07a80850116355c07f8f991966032a0b1d1230455032e7cb82f91d2a328c7c7408b9dfe040a042c103019603d4008808f011603fc07b8163195a3bcc6ef80851c4e01540d58e05212a0762042c28b013e00f467982b706c6070441991911de21c2404283e31dd610f4243428b995a08e476a828b1dc533ce77482f91cde3b8c651c1bf06230da40ee41638206022c07b80ff01ea00440478ca31c220c446798e0303820d8c0b18f671bad33ce17c8cc382ce375a188cdc102360c447018cb386c6127e15b849e862307a41e0819905f20c441cb83b89947040c07a808f194632cc1b18e649967328c04781ab02ce20ec90c8fc09947040c0478cf3011600440f481030192032c07a808f1d8a08e46518fc11c9a3c64187811b231a06646594ca39946046c7178cc305163c92717c1e905f20f040cc918d072e39ea651cca3051638ba762c103011603fc06380cb01ea00440478ec5200e393408d803d210a3f0284ac36f0d7942160f48069061e095c3b291690eb21bd4042915106e60efc2c78ffb1fb1401e07a80ff1d8a0da407a92389ff711949144ff99cae0be47114ec583d2400c731811b0782066417c8ec5072e3f92045c10301163c9e68e8eff81ea0242045c103011e33cc0454e6583824522702c28f23f933ce07a92468117022c0478011020633cc6f1d15f1add33ce07a808d06d233143cbc1bf03b903567e081e90771022e00881e9011e040c07a80d51982022c3cb4cc19afa42ac679479781ea024466240d583321e5c6f18cc11bf603546b74de3872e33148fd8e0305f2375a662cd7d05f23432660d2171f8132de85f821a8207040c7c787a7a406023a3b3c1671d290a2e083828a8c8704340484103811e38e4081449f822a0b7a0e5c06f039603ca1e3c2b72421040e08183c7011d12660188148878f480c7714103811e0444081418180760fd4213808102a7469405741038206004415381e9011e054c11c818103663bfc7928fc106d20e5c8de8199078e380a0c0c08f0302480c7e043c7a2b209a41704181802207a417c808f0206054c11c8181078e49040b383011d4d0f1e18883b9035a0e5a1dcd0971bf50e5e0df91e486ff378c8768e2e8623375c8768e22830306046618f251f820a2e1458057018a32dc1b582e083030a9c0f4809b00d20c3c12b876722a644ac8d682f9030201bc226809f037e03cc15c8311033248ec08d81ab089a399422a92251cc50c460df918d23ca3c620c0c30f1cf648b48c641538206004415381e9013601a4047909502a60f1c0d98cc1198a127c701803b00fe1c2438587c522de1c54890915104ae094c33d831102fa06041388167015e1bb47928e5708320dcc2ad8143094e12641cb87a71ff20dfc02f83b90b2a1604803449f8366331466082a703d2026c034908522f2395c08d803d00fe1c2438587c522de1bb4890915104ae156c33d831102fa050c24c86430e0a0bf21e3c08f0022040c84a82a703d2026c03483c71c0a095c357830f06223304701803b00fe1c2438587c50ff61c5489091510cf6127c0b38e56893f485424f4e05854e026c034876522a645a43ac91ad00fe021c8a8844d008200ec1e1858f1c0a150c70343c7811e004408190951e4e0a9c84283c69e5718342ff43d3a1d60d521e3c06f054e07a404d806922f2395c08d803d00fe1c243e287fb0dda45442268373078e0f4c7fd4f27854e07a404d8069061e48f412b81990eca454c8c691690eb246b48e1807f010e454422680410786163c79385431e55127e08d819b0dda061c05781430ab60f1c24f83972455425e8768e4ca12b0a9c0f490951d660c3c91e825703321d948b491c300fe39ec01d9096a12b0be47e08301212a3acc1b49216a12f46346eb509585f20da47e0508584d20a2c8bb8f248207023c71c81029ef3189c36d4f67a3e63d9a7b2cf6523593dde2b085849ecf07041b182b7054e07a40d8811d22e632ca7b2c2d922a609a41294103811e0444008808f02063ba468e82a71eca06648fd8ddf008a420c76a4f6585f239bc84b83db86d23b8a081c011011e0f6c08148138a2a20621edc1e90f2e0f6c6be90ed05f233cc0b38d0c87b70a9c022881307b5216e15c82dc902707a4876908322be38ba3cbc0a70332066c4098d7d0f2e0be492090951a19204e409915f1cad204e17c8813212e))) (q (q (ReplayFast.packedGroup 6 0x14ac29b893690f7056c756487981c62196016912c90b30bbc32c48559db2153a3cac92f11621e5432d86af014a028c42c887910aa14548328825101a181c022887a90b3196c357809f014206b409b88650a2a22fc35b880d0f0a209483290b310b122fe07280d7014a027c3018609249a23ca432c65b10ca22fc93c906491d7209482147959162196c29086af24fe181c40688250d6e1e5417488eb062a05fc82184db121123ae475817f124523ae49183370656496445885210cb61abc93f8607106a1f9407280e301c2029404f80a3005a0284838891b0a821b9c36f864d0d0617fc117860d1b9a02ac47552838c5e1802940c5410dc149fe05280a3008a24ea93ec6170d8949ee05280a3008949e6412877d216549de17992758f0a20bc8705273813e028c14b82930c26494a938c57724df20043c0526d85ca04e4179526b85ca0bca6eec45b23b9376e32d8337069937366e68ddb05f23772934d0a1211d499e412877d211d23c6478830691e70294051860711e523c693088c70dd2198c04f80a10d7a06b409b860305ca1984179878512461ab435b85190a2a1834478526589d2498e24b84aca4c3035c07081d6a1bf19f486f525f892a135c256525d895a496e17987dd8f0a1f7292cc0e1005605922d0c5a10cb10e5e1cb8298a4af20744008574a4ab0a5c07180d705bd0f6e22b83daa4a7006c016821a8e0b0bf4382868a91e7011447952518d5e203286bd0d71091493e38282fca48f1e1492347058e0a20ba926c48f088d492e296850c9d4f3a9c25552498d5a2032923c82f0d15490e15a9238a483016406242778c6618f426541fb8cc21df4406827705ed07e60fc81fb0cb148f604d829f21e148e60f5822ea3df115c1bc83cf23de103a916c06903c61bb2915c09d08b21fea90dc2491ebd486615681bb229d083611c81e30419485e0e3831d031d4846088920d838203ca901c11123ff070c07951fd88e60f628fbc2b305b947ce232848aa3a70acc14091c183da099a8dec1c1056e0d8c1a451918b9a171c5fa48439086208a8c6d08501e6028419351878cb6461c82151779b8a05bc6d65171a2fe14328b7c6010c1a105a8a4c16b02e23a8289bc113020a370a891c03b084202ba88ec5090811442e02d814ea1db06c408e8184a15747242415097a34a02b276cc7f9106d076e07b803b03b612240cc8ed88e37012c38d508581460af4079506ba0ee401e30685fa8e5b1cb40a1500382621e327fcc067226d3f0602f858104353e6602f80369f2f079413891a09f1f0b5c30a80b7052d3d9e14f81e504d6094a76ac46b1da93d960e3831d057a0d227a0c31d20b93c9e28e854d0fea1fdc3eb8827095e12b41f086350d110b86147810701890b6e17080dd05b53c9686a879e9e330cdc77fd04320a243a277acb5d1de7293c2ea8b549de3155c2bb4eeb892a13442564ee3892a3b8a774c54f0ff2212a771c4d10d8e12b43ec884882a31ba435e414d82a200740a64ed5871248a21ddc66110390ec61d8802107753b1602c843907060eca759c2e50f0a0bc2753c7db106d3a5629685150a9d39ee3eb87fd0aea18f42554e6f8a460e7421645138a6e144a732c2e506660bf272bc3a90b15393612f83269c8315842fc4e2f86560c8a713c52d0a1d388e3ed882d21c1384633590e09c0b20948704e038cca20426f5c5650ac600da6f1c4e709560e5422584770aa5330628b8cc09bbf462c1ab41a1827e06826ebc4d519e535f612f85fa9aaf461c3444d1d84be0c82686c2e7062d33ce8c390e099bb41c43f48cc3904e4382660c4970a211d6e15e831d0eb5328e03487b90f6a447c8a7800d045520ee04e845b0ff51e5e04f810501e51dbe00e82148ecf016406146f980b6086a0edc11303b5127e38a87b287b70de41f783c1879647dc04143b98386044c8ff43978cca086a1c6c04101fa09241fd80828597159c2fc428b825646ca06ac6150891032e2c88618811f0434049404d81f6011c21380b0808b182c90d4011811e00440228f411f1e01343b382f922163e5a026c6431aae39040b58e950222328a022c011011e032c02280f5009a03dc06a8ee301aa0a2c6fd808d8e1a0232145c0d50df20ee40df836303b903561b480d51bbe0a2c713816b0f2e39ba06ac36903d203541458cc3023a07740ec81c103320f04701428b835620ea06ac1e90f2e07740ec81c103320b2c71190ab1d6502360d581d8809b01340468de2809b0234771808d008a03d4065808f0516491c6b7906b009a0352145c045011a1dbc04691fb1add02360228f27011a059c047804501ea032c0f4808d072e06648b5838d19810236046804501ea032c0f4808f06d20a2c8af8d0d093e0f6a145c36903ba07640e0819901223302046c28b008a032c046808e85170114065808f051635bc8fd876e851703d41b491c101ea491c145408d811a378a3b7cfe501f637ea046c0f5011a0da46868d9b01f6337473283db85f235f2145c0f503d20a2c07d836903aa066466091fb1b8242ac70143c78ade1dba022c0cb011e01141e38ef307b633163d381110e6b03bc24743c787b60f1c6f58ee8878f0f6c3d3811101da070c77a8453078e06fc73743c7854e07a4034809b036e3d92022c08f0022032c02283c702220a9c0f4873506c607040ea81ab221604441b181c103aa) (ReplayFast.packedGroup 6 0x236642e891702b6151c34f806f00da341245ac4fb0a8d1bce0ab81550de522061f483f51f99127e24f80ae90bb1ba42a3890b00de01b442e8881116a0fa41f38d13254a22d41f4806d07ce01c46a686990032009c46c9297043634dc11b83691acd236603688b507ce01c41f492c91a9922d634c807300e201b400c8027116a350c6cb88d90ba208ec697821b252e24f246cc06d00e601bc9518d0a916b01cc037840100fa4a947614881921601b435192bb256a0fa41f38da890bb01bc0368f490dd2198c07480d900e20064013888110ba3a3467f8249048e3a0473882dd0436226630986bc90bb22d4037806d0032009c440822711be1a0494b88dd0436081c73f824119f9151e03788db25b24a7c37485470d42217495d88d902b63b3a2a3c89925b2236c038806f10ba151c9698f491d15151e44c929f0a8e236c0388019004e4a9c10d92bd1e060da41218f4aa57b08e411e83691e214a7e46d83012581151e96c88db01ce03640368da5257a4aec2a386e50d420774037806d1a224a94038806d1a9201bc6888019004e4a7c10d8d33046e358c1af82f91b014b6603688db1216198c06c807300e201bc0148019004e40ac95e92bb0a8e1b94350929d25b234446c98d4907ba362c95292d304360ed469982371ac60d7c86e86bd0c2a216a96cc07300e201bc1f48ebf1ee20d8496bc2f91ffd40ae039806d1b4a0fa481552d5892a12aa8abc2e522ad4b4e2ef92c8a5a3131c73852cf80e601c40368d43259b3bf41218f44a59701cc038806d07ca0ffc6a1529f8bbe4a7a964c22712794b1e11b82391ac54b0e93782f08a8f03ac07385469217242c18092c2a58b08f40b88e2a9e03340c0b68cea92173c04038890b11b63bac7bf490ba58a236e96388db121613cc46c48db89ba138446d52c790ce217426c8860a57703ac07392baa58b3c0407580d900da4b142478d9ea58b4b0c7808eeb00de3b24952823d06d23ee2961cf01257a3fbc0398fdf00de3ab495fc4c7122d4af607580e7257a1b942a352bd81d6039c95e52a781d6039c06c806f254e4b040b792bf1d594b0607580e701b23fbc95fc1dd0dd24af635292bb8cfe151a953c0eb01ce036403681dd0dd21a9433f85471ae93c0607580e7254e151c78052b9804a00640a750d382d63aa2780c86f01ce036403790d30d3e1a640ee8eeb1d963c049524e539aea3ab40b58e528fab14743ea52b78ace16fa95ac0731fbd4ace199881f25630d54426c7a310994abe11b8d66a55b006401386112557185410e52a98efa0bca953d2a70d3e01cc03792a911023bac95592a51d7a0fbc76652ab80de01b49528d0ea5534a9c34f929d0cfe03ac06c92a9091e3c027a4c15b11b13c06039807100da00640138f0104364a5c7a48d911b46351c2ca893c9e9301c403e88df044e3e0c12483691e914aa633f80710032009c42e8eeb1e024aa410d92ab252e3e0c113886aa55701cc03883ef04823dba954c07300e201b46c88da31a8e16542eb886b10d34a5c4344f3981d2036416f42d985020b623eec7dd21653c06038806d1e724aa478082411a614aa6038806d0476091c6a34f3980e201b46d18f8304723ce2953c66301d603a406c807100de01b42478ea91eb235c494e92a5047a08e47d18f1b05ba0a3485752a590ae4a8e0ad888aa54308f411c8f0ca53f089c46f529d81ce4a6e06c81dca53308f442b529780e601c494ac55f0b7d4a4e039806d1ada08f47cf52918032009c10d50d39fd63bae07580d9091d1f5624a8eeb0faa434a775c13d1dd54a3e00f912ca51b0a8410f46ef8dde08aa875d0eb06ad07f6329865703f94a2e1ba83df07914a260f19287855e08aa942c4b9029d12f60108029005e00d482084bca5071eb43e1527f88e648a293cc5670c0149a607780df03b9498631185670b71497621c92598706105a926c1f72259461628481889f43019c0dc90f09dc70d841904dff872219626e6c127003e052249bc071045e00b4079492f904a1ff42ba49278d061b6a488c6051221247631f82f4923718d431b925c92230e6c2e98574921b070484249098a3a3b8a479c56104b217ea473c6b90822111a469c5150a5a142a463c615017e0a5a13fc607040a0b2413f48a786660d5a43dc0a501463e82283c87b11a600444788507114d22fe3309268916334f47a983e31ea9141e44e8941044e22c428385e50bd522c604f80a30c260a5c14c88c7058e07fc8c2908e914f029405188a7008a178a453c87b01c600b489688f1113a25041138f5e90f721ec44e89410ba2239a43dc8a70d0221ea453c5c511e217ac43dc94710e322742ec88e68f2b1a042f5c6e90d45058e0b1808280230044469450781ca038c05280a30c9a1a0433f92828a0b09cc6f640118f2a251c47885eb00220394070809f0146028445385411bfe3b9c7c9830f04da3f1c1b18fa680231ba42f5887b0a52198c05280a30d7a180c008804510e21b6c31082e90d5e242448a89110a0e141433d85570cba417a438c6e911e2038c07080d710e121ee33f8909121a14b448d487186a20b741b8401190f2029405180a1002117ae47886e924c221c429488b10cfe1b6c35285eb09f521c6478925901ca03842a088708bd7198c04f802b005a02840d686bd09660bbc2f5865890e321ec43848b19162247429789269163)) (q (ReplayFast.packedGroup 6 0x342611c8f0e99c701cc0368ce31ad933e606c8019050e0302378c09b03d21bc2671d29d00da01cc0378d0b06c235ec03882f91a85329e17c8d7a913f161403bc653097d000e07580d9091e01dc001807300da227c6b68d6b07ba35c244fc00300ee227c039806d194a36146c883f31b2d32964358d8f07ba368a44fd221113d220e037806d1a120f74687486b87ce21aa03bceeb11060fec1fa8077113e01cc7ed9221204d245e13980b0910701dc001889f00e63f347758073201a100491090128b83157c2c2422990561a3a03bc3e907c61704001891700ed047e264886080ef03ac06c806f091e3ae2001c89f0052006400183b3096e170471080eb01b201bc03b83e90916245c7124077913e0064014800300da0ecc25b8e210b8201bc6714003913e009400c910f19f238842e0806f000613247758e24800733e42e08e2108ba487493a889f099e01c4037888307de38dc34f8eeb1c4a38ec6538ca5037238c46e184390882398c1bc8e5b1c8e0274150823d01fa0fbc0318003229e01dc3da811f04520f3a718d2751dd61a7c20c8e311c8e165e2cb8e5b9e720dae1b586bc9c6303dc01d80711c76018c00c8027047a0a841e190871c6209a472ac581043138de07580d91cb5220e03680eb01b2220a67cce21243a227c03683e907ce33e471b83a9213138de71083e9243a0f9c0368cf9216e227a710d21d113e01cc7758f2f1cba01cc0368cf10802398434f806f1c4201c471b82f9060a0d8472a4f2f9e5e227a95ec7030d1d487607580d9091e227c039806d243a12dc6768e4b07d2393a90ec89f243a3cbc727521da43a0064036802507d2053c676521d913e01cc7978e4aa39f473c6b683f91f99473e1f683df1ad5385e33790e0913f1704038806f00da4b6c77592bd113e385c46d8d111a923cb617c8d811cbf039c06c921c9c2f01cc0378e171cd23cb41ff8ebd1f66131472f4f2d80e633d4734802720463ed41fa900f239e3cb467b4e17804e49bc1f183ed07d240647dc91cf1c2e3cd296ec68b21f20bca001c0fd047a0a843fd8ff90e12000c03f4e5f847a222a671c91719c5227e039889f25ba397c1ff8e5ca5bb0fb41f48e66913f01cc036889f19e14b6e07580d90622123c95ec073257a4b4e96983ed25b30fa47f452d39fba4b2e1ff8fda922f132448b52c9a592403c2019012a5930fe41fd902ca4df0fb41f483ef206d0c4607380d9062146960f4821e9f2f0a9c7cb5151a4de15e277ec2a722a137a696080fd00e601c477e8de9007e09cc41491a500fd4b06163823d259d210e4219180a57b01cc0368d6d1ae60f946b843c38542078c139908701620f0c38b92bb8eb208aa95cc3491af54ad611b928ca55f19fc35052a7a48e49aa93ac0290032199c33283b6a4c7145c93150fda4ea42ca797c4b7257124ae11c8f1a8b8317044954f2d81ce036403981d703ba06640d58353218a382a746c8250efa49aa734c07300e23dc49658f6e99ef3cbc1ff8f2c99eb33d41ff8401205933d68118403204d223e11e888e923303ac06c848a913f33dc1f28cf49107123c67a45c18a8e24642e048738f021a34126486b87c236222e0c5471286170407580d900da123c2808d9e90d321cc87090fd0d1e19a443585c50ba621a2379d2af1a99166e2f485e70abe162a2cbc0e901b217a430982dc823f0a8403191ad251a1bc42cd8597023e048437b86f310461a2443945c19d1a220c2e289431cd20fb42e0868f105a1fe42a845c19cd20fb41f188830b82250c2a380eb01b201c4013848f1efe40648e78f350472227a70bc0711efe0a8411c80e701b2075c0ee819903560d4c84e8e16a39f160437c4e698a8e24644a180eb01b201cc95348838b82250c07580d900e6220c734840307f6473c953c48f2045473e2a380eb01b201cc8e7848f201939a62a3891900e6151c280902c9107151c1f183ef07da220c280901e91070fb41f785c11286151c07580d9239e123c81b45c1928603ac06c88830b820fbc72dc48f1cd1221e3be82f68b83250c07580d900e6221a2dec5c10c9a16f2441c94301d603640398883110f123c72e488392860f8c1f68eeb1cb6221c44185470bd1220e0388e3b0b8a151c1d485811c6208e444f88830d1e147c863488787da0f8c7758e5b00e238ec2a38f271c6208e444352a5a54a0fec1f18fe0a54b3f341f78fd6a5233f6c7bec3e31fa13c9e01480191ef9221e44f8f27110d40ae2c092909287250c1ff854701d6039c280854120554a8e2be86bca53f21443fd50c386360bba82bc66b0d85250e2a38943123313c426c8918928701cc47b806d1d1a364a480c615017e112a47bc54707ca0f9c1ee89430d1e20943eb88f712021474861891691ef415c2a383e508fa23dc1ee83e900da3a346c583a90bd1415e1f3847d11ee0fa407380d900da35dc82b81dd06da4a6e3069102a0af01b41f383e507d2369c2a384f89e930cbc87d4ecf904a3ade3be82f09d1b151c280485380da025c04e885319ae10e46b74e7f910235b249ec07300da35b41f38d768a8f039c2a3929a8783005400283c0921701cc037806d1a260f9c68548df8cfe415a46ec04101020e843d5870a91b30fd475b45478a8e21ba45ac06d1ad5217628a87068a8f151c42e869f121622d446c88e307d20fd4039806f1d4a3f340b584b71c95) (ReplayFast.packedGroup 6 0xedc36b92970d3213fa36bc07100da1bc436b85951dd6351a36bc8ff027a230a2a3c6990a8e132436b890f0de2175c44546f180da3bac6d146d781d60364038806d07524a5c24489131b4616546a3411f823e151a1e1c6c320a243821adc1e32569018e03c83e707d201ec031927501b201b40148019253a10dc1ad83b50d7a15f430980c519c10d6e1b0927500e201b435e844119a20be466c406380f202c4001807b00860f0c93a80290032009c94e843706d21af443786d7076a106430a8741216e03ec1f383e900e201b40318d4d1ace0d6c69b46d781f60f9c1f4807100da018c2be85831a9a36746b38d3708420d6a1e1c07b24ea0f0c23cc6bd086f0db494e43c38052006421b860b07690d6e11b815707850c4676c8552841b129432c40b181d60364247807901620fa41f680eb01ce083426485412069083600180b102d621820efc521240a1cca058c0b1257e01e2058c06d00e23524796807b800601ec036807900de02c468283e91dd6434a058c00300f605ac058806d00f222d41ee8eeb1ae102c694e807100da01ec001816b1a7a3bac6b8820d1a56078c49e81df0052006418883b50afa02c2188c07b000605ac20c8853023201e407380d900da018c0eb81990162110421b8cd71ade03ec057837923a1083694e8019005201ec001816b127a16041da8027255602c6038806d00f6000c0b58d3d193602c435e41df80e201b403d800302d634f464d80e701b2010c025804919ae35ac69591430d7a0774058c36705f235a203dc06d00f601bc6828079023e01ec03680791dd635c41f388f70a8e24c40368d7500de34140388d3d00e60be46b4884312661b6436b8d790b3224a42b385c280f702c403d8856816301e41f783e900e601c40588eeb25223d647f691c320563c6a058c07907de0fa407580d900e61c243d280b1254a3fb4244841908623f9c22b8379081502c6385807907d201c403780b11dd63aa47ac82f91f860834001807907d201bc754811924ea448438a803d0052006418883b3076a129c2be81df02850c4620c8437087237f405781df8332077c107c3670d790836001807907d201bc754811900e23d6438591210e1200f4031802900323f9404e8379245a1bc478d8f911e4e160425383b50286066467c92ad088d076e0dc84c902c102c603c83e307d23bac7e8407999c601cc03c80eb01b202c47f08401091e3f6a058cce300f201cc001806f1d4a05ac7758fdb01fe01c47aa806301623f7c0dc845303b63e7c71282a10e8a4a7c38441db80f2076c07480d92489076e03780731d4a01c47aa82f91f7d02c603c807300de3a940588eeb1fb6171426780711eaa14a42a389431262076c17c80731f3e3efc1b188d506b6462c34741db99c601cc03c8eeb1fb614a44a18071111e3d52058cce300e601e477592d280f3338c00180eb01b201cc037831111b201e40ed91491f6a0ffc2018fb31f6e1224039820d1be603dc0388f45083202c438591c320563c3a058c0f700e601bc74d80711e8a00f40128715015e02c4815819903363c3c76d82711f16485c17c8faa83b701e446c92750006338c01e847902d604640ed820f041a39a43a2870b22421d1c22086bd06da45023a3c0d90052006406183b3033238c2107c07301d6036471b848919e9076e23c816b01d6039c06c807300e2083c67a87470ea2100c7ba87450e161c5417c900106c2076a3a8c16b01d6039c06c807300e23dc4723874506c21c2c38a81da8e8f383c2018e0a841f11e40b580fd062200f403987471cd208f43a2870b0e2a1d448158cf7041e38241ff8e0a841f078c01480190ea609cc20c820f0ae20ed23a3c0eb01b2122c3a3902b1c411d1e218841902d603f401e807f0e121c2c38a902b1bd20a843a990930e8d1d4e0398027015e02c40cd891704d209b472f8ed31e823c223a3c07300c6383470381b9245511e607e803d00e601c40378019004e3a1475f823d07fe05c42018ebd00fe3b0c3858715041a375448c8419016209a41398e551cf10836075922480f323640018ce3062201cc0378eeb1cb61a7c8158e2108f205ac03c8ebd1d3639e442f8eb1041a37547308747034e046c736420d80de01cc038816b1d0a00f406c8063012e09cc72e8199027241d41068ec10ea6114c90c4e5d854242741a983028e8f01bc03980711d0a0a847758ebd01b2018c00c8e61034e39747368747225602640d987790e4a113c1668ebb04d210e40624e6181ce03640eb4e5d80de01cc0388e85054203ac0748063004e06640d38e6d013206cc91d81851d260c3492e82671d7609a4227911b06a64a7242fc69f236d213e22083b488f3338c001831100e623647758e5b0d3e01bc72e847925323a6c17c91b71f5511e60398eeb1cb640ac34f8311007a01c47a2806f00e601c474280ff109e018c710807f0e1246dc7b182a3036e1fec23c844f10be37a421c8f6c9cbf01cc0378e7905f23c8a72ecce300e63bac18880711ede4a647d94e5b9cbe396c03980711cba3dd417c90009cbb01cc03884011ede0be47fe4e5b80e601bc75e84011d85236667180031dd623640b5886e91b301cc03788d91d79391e039807100de3afc96b8f709c7738ec1fa83fb204d38ee8068401202538de67a843d259138c625381429c4b01cc03892931ea938869608073259e)))) (q (q (q (ReplayFast.packedGroup 6 0x46167ac823d1ae145be28a89d6a2af19b43378c609aaf196c6ab43eb87fa0fdc1f5900ca29319541905141a3064382887c05d076944361018a96a1f704dc25f4a29a4e20bda508ca290a3e14845084c138a4e2762514cc130a4e28a287bd0f71642149c4fa50f78a3e14844f750e580be016c25f4e2fa1f605ec7174eb38cc23aca86ed0d51f691c06380868aa1b70ccc8ab50d3858e0d72862c49b185942de303880c98a312546284ec99d921a22851c13d095942761ce8ea6a133197c8304e0585ca206c70250978a2e14745a14c0d8a2e148c28e8c0ca10f00848405065867e223a82fc2071489201e29786c28b3b0f142e684df21c220ac403859c8def0b9433d86f6a0ab0cac87b50358f46467a753c65f1d4d40ae1048ecf9d9e410a800d25b10d13f9e33f86da9e4719b47914fbf84123ed617282f09bff0e3c6ff4fab89aa314e2738c529d673acc35b4f9189ce1d3e09f874e9f17205c7b68a0b142f147c50b4f6d8a42149c6014f6380ae030a7a3c2e51e59395616382949c83139c3a7c91b1ca90d661998e40833f1d3c3d18327064205ec195819f06b2029c16382969e5f43e43444f2d83fe0bc2793c65121753c8e2e3868a9e331984679488f911e1b7a784c497092a312a775c3271db70c840e381909db3428c2bb4ecf85ca3b3a769c0bd052d3b2641287e720793b0e231848e9d831a042e14ebf814a410425c84bb0706051401b4ebd8a6e142a75dc6750a6e1c1a4dac98917d613dc4da498989e213d44c44eb981de0d3a758c52f1895330e3358cc29d3f196c32e8b568b371b9466b458d8b36163264bc66f192d3a6e0198021029d3a4e09e82f29d1b46ac87044ef827a13ba744c64105e13a1633b83330d8939f609b817b0359378e412882d0fae1fe46f14e7b8dce1b6a73cc495189d39b6341855f0b8539a687291c69cc342cc87c91809cbf1a0c2e1439187220e0c2c24cf799ee212272ec4d509d62f7272dc4d5167939568708ca5904a1df43eb8ca49c8f07fc1ca858a9c831dfc9354cd9867e3362670c6ab19c138de2ef855f1c6117062ef85c09c631a042dc4e278ef60bc2654c15b21b51d1e2748ca88e8b1d143a34e258a6e3152710ce7b1049383e02f821a9c1b040438f4e0ba1aa1fa2704c13b09dd381e010821a9be7191435e4de989ce12ba6ecc2d7053533663738cd882a3198c0a84dd5865e2e0a6b3c05f0895343674690429a130eb467cc2130b1533de413918099eb196c32f8b3499c706f40794ce1901a20948c04cdf85660b7a66cc5f50dc1335e33f86de999b139427384d117bd32a627284d113053296256864105e5326e27284e71635325e26d8cf2941f19dc78c453980be14e2045c1b3011502160d980848ec3026c3b049f78d5e4152036c5c700d90e5e35d839693d3040416849df80d24862065c45f01951bf607f86fc93b704448f2475188ee1d4203dc60f00f521ae1f7886a938f145c9324943836a461249ec0fb234d24ce08a91f292630adc90845138936144a494c5151c4d060607d818084a30aa4128491988b6103a422c06b1089210601d8840869b196c1a6491783ea08c22a8c44f0aa1244e0e48190921f0ae483f48f38c1e23ca485c333103d20a607b882891ff196c83248f98c16390247bc6e5255d21be37290dc8f970aec7a347718a2a147c476442d8c1624e4462886f012e0274301809b0c1e22bc104827d0ee21f2c216839b11c923662cc83c091ab026404d8d0c918711d445ac2bf01e5223e32883209117082413e488383d644b2437c60d11f121a609e925e90cf19d43614861867e1b7242bc2b50465214e018801d0435213e0f58230907f158430585868ddf45bc2fd43c187821bba40bc5170a4a148c5074753937e26541ce899e8ea30fa471d47458e8a20fa3a3c7451b46205c6d34745a4de33d20efc03b03bd1d0607d8455210d1bc632c83870daf15ac01b45978cd64434361455186ee106c2044479864e0d4221bc5a924fd077e07b909700fd047e966823d1a1103ae085809081cf18342b684130bf102c605880e713be081c4f440e7840608144fb40b1938e276c10489c880f7097c14a407989ae13742718c3e80db19b42ab892f0d15018e172905e80331664943400380de01e4001801900c60fb41f48eeb1d91018e037806d1a220f947758d0e803301bc036800300f601e407380d900e200a400c80b1192e33fc7758437253a075c0318d0f06a60da40cc890b1a0640ac67e86bd218a15f44278ccc816301bc07580d9005200641f183e907de02c408f848900c63b341da84372545047e07580d9091e0f8c08f80b100c6110423c411f81d6036424783e301620fbc1f4806f01ce036403880631d123b346ec902b253a075c34f85971cfa0d4c0cc90c51d3d02c603792751951018e037888307c60fa475c4003816201e4031800302d6047a031c063016201ec0ef807889ff069c06141df8a0201b434f8eeb1949047e08f850080c701ec05884ff0d3e018c26780790006154401e816b03be1244434455180f613fc058806324ea3bac815806d1a6201c46a3869f01ce03640148019086e4a740eb86bd0b2e0d4c0cc857d1ac243141da844119bd151e28b84970955077e267811910ce140c2a884a70aa6077c0ed44ff80c602c403d8079000621bc0b584ff0a8e140227fc0290032) (ReplayFast.packedGroup 6 0x1514019838f0f1a158430785ff118e41dc2c085c5005219940d486bd0d361a7425c834d09ca4ad47e38fdf1fd63d747738f931f4e01ac228810103d20212272cbef1762305461e8b8d07320cbc7de434d990a2ffc6238c2108fa13920d4c1ff069a33dc64a8c8318ee2e5c648852d211e19cc0d44cf78ce21a2c412877d211e2e1c5c18cf717310d361a68b5c99ef14dc46d434d96122d7c587832f069930be14c8295016647e219ec23f049234f20d4c77b0f0a413c41786c30d163252014c5610c1e097c2fd85ff08de30bc20b8029014a06a419e80b302220a5a425cb2708fa2c62272c39909ca40620d4c1a90cca1584307825f0bf617fc2378c2f082e0e0c35e86eb0b8241e4709884b052d30be0d485610c1e097c2fd8b51918e0ae48ca4ac78936144246dccf720ad212e0d383248b2f1b5432c433d8c5203cc1a393148353165c12f85610c1e17fc2fd846f158e4c4c32b80a5080e185c19e841700520e0c98b833b064a05ec0c580f305aa0a5c0d48151097e304463b8ac90a221fac4258c950cee469c36145978cca097c2b0860f0bfe17ec2378ac72626194405280bf1a12231c2098299215e4a7c83c92970b02123c225433d91b6097c2b0860f0bfe17ec2378ac72626195c0528407082e00a41c1858506760c940c580f305aa0a5c0d484bf04be183c563931706760c940c580f30c4a455c2e28689104a1f9c0bd861716a20cf42888cc1093630944948c2e867b455c34488250fce31b497392b50b2d0cee19d833c91b7236c82353178c520cfc079931583160c92989c0a5064e0c840c5833b01e600a420b8e0306ca231a563c0b305ae0a5a46dc4cf0ac2183c12f85fb0bfe11bc33286bd158e195c17584bb028e236c75f4ac7864e0c841b288c7052e105c0d4925d097928a61048a28958b2b1427584d5158d2b1656b84df15894c4624d8ae2a61f17a47f851c38412470a986c5d31595077e13981de87270e4c94f530b8ba6175453553078a6e4c1a73cc4971cf14c261998354a60f126c868530595fa08245ae4e898f0a3a22960d2c1106945c62eb8a92a18b19d429b849b22e21b0a64bc34703160c8a564c4972189258e32d8c968daf258c27b8ac88c6f18dc2bb45698ad21b5a981c517092e4c0629b8e2ea5ff0e8c25f47e38cea056c48587e30999258627a84db12c138be41288230fce413c717850c9dff19ac77f4229845215da661c6c71986212266ec4db19b9143e3f2850ea5fb175455452fb8202120a114c80104514be608082a522b538163388e04a5ef074c07947e185e61f8426652f58cea126c29b917121d14bce636851718794bc65398519151d335e3728cd725be1502977c62b0bc93a4e1728e92a0bf082482f52ed8a563192774cee921d1417e82f8ab2a5d718d440a52e982d63a82973cc7920e23192873c90b21ce3ed21bfc0dd06fd4b96296852f1345388e28e8e2292ab08144aa52e3840e290281ad03514d54b863be873aa5bf1b94437847519ad4b6e2368540a3b301cc8ec52d7820648a292dc13d24b54b4e161924c89af161402f821489a7134c5ec84d7130d414687090510d8933763378cdca50303c415f9280a59f11d42a052818dce4a02966c12f236540d681a86b6a5831f9428644d389a613b44d24c2d803e30b2925cc2b09b22f52863cc01200301640d649c7827a496c4e34f2d85c63cb2711c515186937a601880350949375e09e9000999b147c28e8b1e8d93203442386c8993704f44e347a98dda1ea41d04c318cde375a606c5290dbd005e08d801696a330345a841858ce2388c2a34017830a44ac00b4c03a18e4382600c1ad020a03125e0c01f006a0eca5a8cb510a3e14546004b51980614646184b359782147c5e74a7d892e492a533ca7d0b9a173c5334a7d97a6176453e4b1b85ca19c417d4b1785920d5258acb1516362d442728b34962b2c5c64d84f116292c5e58b84eb165930fe28e8de8985b00c40a749a1a53e0c8203ccc3f199a4a744d08079185930fe61f904925811f5629787d4987f309461f92c989be2f3a961d0a90b7943fe08990fea5832fc42698c58a57f3aac7ad82f91f89455e3359156a56b14bc2968c4e969711b42378fe696834ac45a5852b16814ac6297852d166d25a65a784f509b625a2957c323064a028c94f52ad85ca438a955c0a101460c92952c47521214a8e06b80e103b9238e47184e309ee2f62471c98709be2692001c00311c54a7e17582ed006d32ce0508cb28ee31dc421650e38cc2438a3bfc77f05e53c9e7939290a53b136c27a89a8a53306b408281dca5271ae436e52918dce0cfc36f52878a0212e293ac6711aad49be23e8be6a4cb11f456546a78bbe1a9a922c64f09621a8291dd2b10d8948b610182f090cf14dc43352218b7e16ec90ec47321513ade75b8846a43305ec2884ebd89363af290bc2031f6948463388f18a40b20348f9c79d06b947963f5884b121544062979100a0cb09cc17b47e18efa1f827f3c6e51fcd336666c86e720c947463378f18a38746048dbd05b104a18fc75b46378c6e4b0a758c52d1d6131be19986c6982f08241038a3c86b304e41ac4c119822146428a8c16982331bc28f8c10923b435448e51ab8412081c52151a78a6e14b462c519f80fa05e24fad19f13ea146c5a1519f8a2a14844f94cf38cb633ca8c5c47d0a99)) (q (ReplayFast.packedGroup 6 0xc9c0e380f2a7131ad49b1c5d526c54e1e2b0803304be35f4022938588de105a67cc613075e33e29c1c25f00f64e0614c810701854dfe2b282111cad4df6290880ca6f70b142fd537988de384a783c4110bf10e5e325802d0146006c04f8f07072e00429bbc671248e3ed28beca4d169a0814556510d80be45f41db4c17982e44345765129a2522a1231fc63f05e14dae303936aa6eb10f43b35373836e3eca13ac0ff04e9377e3388ddea6e30594018822e96cb175462e49b396ca26cc4de49e9820227a27e4c60f0ace17ea757c20703511d7e7af8eaf05f23f22125c75f04954dbe2b386210bf53956196903f06aa093c72a536da66a170a9b5c2090c6d4da612d8326a6cf18842dc5067803e419a9b2c2c124994d8e1038636a6c3042c0eb5315875212e27a7c47526293c4e23a846d059534de34186210b751bce78286f31a6d3c16782823d04723c4a782cf0504863d3a9afc06500ce01ac68551c38cd6181c8e1535d8a5a415a864c66f0a564322941c37708164a0c1d0418589ce06125dcc05d09710c4e19b82e90625244e12f8325064204c44894b6997720cdc5b448d988be23629adc36923f14d6607b8082a5d711941ec478fa07e0cb43c74fa9a5d63c847d482371ebd4bae975824504763d0a975cf0d047e3bea361c52d209e1f9497586c2a6af1b9c98986de909b21344534dd59756375463253538b8e4d4c5535355954229441048a4296af080c1028b568b8f4d5454f85c715494d562e785d519114d4e64685cb19214d462eb8c8c90cb2194079534f805e0ed29a6c03b0159058608e81608df3427c37c534b83f2099a87cc4df0cde176434490f924594d262369258a68f1a1c2f45345807602029a1c01d268544661748314839b07340b4421d80be00dc1d3821c93d30a9488c89e8a68700cc1da534185f236ca3c5c03500661e2a97cc45504e64be299fc09b053e09ac88d533d853e0b4238ec7af0e394cee087809087270e4c1905339821e123c8fd848708c6112299bc55f0bbe161a99ac1f3057644b294cc1bf2531077608581dca65f003c00a821ea63b0ae48ed9078a553182c99751b780ce01a417f449da2721bd424e8fb2a2770b0c1194eb5827a4aa231bceb50c6618da75ad1b70d151c0e3818e169ccb113c241421d80be0872661c4db19852e2e09b84ba923311b420b453b8a76061c3a187ec8ed718340a84707866e2e2a339c05f1bdd186e26a931d1c2101d603a833d1d69107e33b8e64883b16642c98fe084ab06f405081132275002608082ab089e026400491ad0f8e1e648a9840b1232186430d8255083a107c2848673061e1c1a004c76b0e520024129472380ca1c8a0fbc1f704614a2e2d88542a0d711749454389871241ac2b39228a667028c15d80f2a663115c1bc83c8a65f15842fd5329a6521e72606c32b18194cb62b38d7ca1af19d486b86c6a657147c40653298f224c92993c13f24d54c961738314a6470f8c80e51418a3a139c8a053218a4a12ba98fc2e9065a0bea98ec8250fae4b52962cd7d04be45226bec60f1af927a615289e8a3e702fc06a4d098c2a342272bc6111cad2e263558b889d3f198474f40638cc2018a6eec09d1bb9419611c92c484eb0fd4020808083f74194358827503f647ca832c80d10321e7486a906506b942de32e90b6a6370b5c16a80f2a4b7146440c486990d20b9c92d462d8d0618b436e5319822645d23a6c74d2165377e6ef868aa62f0b9c93bc13924ed4c5615c9202a6270d0c1a080f29d5739446b9816b1d554b9e296881e9bb302cc6ec52e5813e029422452af8c9e194409a52a18ac60e9c2c24b35966a14742918bc6a52f128c3c6524f837a1e325cdcb9b177d449e7a882391ad1433601b818d255d3e3629790cc9f1309ac1aa4b898d5a1abc5c44f0b8d823c52783c0a101460c9a282cf890a0a3c1a6fac60908fa147c1884def814a449a6f2cde51f1a37d41388f109bcb379413582731bdd37966f2826d1e15492e15982b90bf53d362b085871e9a24f602f858489af011c49e41ef8caa07bc26b476f80621dba893c383006d3ece08c8160871f0e3c20b40858ac202121c9c6570caa0e4a7d8cd731f4a08f47ad4cf58cc233d25cdc32d17353586197835698a335847d883e31f6530de7e28fef0d823fca564cac918a230da732cfb5224e399272cc66b249e3842617cc2f1cb13ef61998fbc9093212469592a11df5238e94e88e2a32b080c7c9c2c904f1092e101824a952b080c8474a819502151c54a4f4d8ac217fc8d7858690933e4c4244085810a17ea6b2cd651e9a09246a54d65847e09046b2515786660cdc52a50518cd641421e1c66b07853e9e28f8fa69f7b0cdc5b64fa788fa154a7c9c243046e34f2773cd771d6b3ea411e8f5e9cd3410401b8145097533de05f8446985f30bc75a4977865a25da617c16b1b012d9697289af0a6e26923a3c747249526ce4d98b518a5626b2424cf432542356a3c5c2ef070d053e02e814e8ed30cdc5b245458f162122272c1270252196219ec33d1e8609046ad448d94d62fec2e78bfc869b423c1978e688353499c8c040858c1e158404285850bfe0e0c2378b51082d02163078c2f0c1e19942c080850b821da2042c5610c1e17fc237862f0ac2183c2ff846f0c2e037407682b905860b1430788c7091a15842ff8029082e) (ReplayFast.packedGroup 6 0x7d6076912d03d607cc6da81f523ea036c0de81c11b5e0ca46dd8db9061e4d6c6da8db11b6e0a4c1358a30811303b489680db011147d6076912d003e036c84091f4a57306fc6d651f59996036c076912d03d636c41218db705be332c6dc824306d236da83ed12d1b650e2e1c584be8c3b06fc0e08dad1b764d046dc806701b603b430e80fd20f918760e08dbb0562070c6e386c108c206f46d78099035e03b4394879923ea187283ed07d1b6d49e699a809b1b6948b614082dc8a670abc120844d08e21194235861d1b8e370c6e0840101fe349c2998484a45703fc3915205822236da8fac58f046547a63e68247234b44446d85155889e0ddc205511387f6436691483811b7915262c782bb1b6a0ad46db82c31b96019c14e923d0fe2187407880ed0d7e1b042a48dc69f7b0ad415b8db31f330be46dd4f97853e09ac1664f67a3ae372a77cc4c90a7132d63d88f7b046a36fc2c785ab079a0fbc6e441cf839e32d2773d1131b61033606680d108a2113c22984551b7e37046e38dcb014a3b547a78d251b6d3a1e08190049ccb0e1c7cc4e3b8f7e01ac6db8101048600fc04187091c7636cc15088d91b9611d42378dc71b8248ac68ac1b9036a345271dc7bf1b6e0404121803f01061c443e9870f0ef21c243d88e3b0b1e398c6e5847508de371c6e0933109924dc46d64e639b6e090c08082a5046a0b341358db49c77113408091d51b8211bc6e5800f801e12126e9c10b226e332c3df8243007e1f326e7c35f1b71366685480df2101203e1b48db88f9b03fc04147bf87d20f7466580531b790ce613583388e3f06dc0d98d148a6334e46d981eb02021efc3e6880f0f6a117c1f48485001e163c118400f87d2117c41891d5079a003c6e085310e3e371a6aac8831b61354674e8dbe85b3037c15e82d89a97026c8d24d459eca36ba68acd151b5934fe11b823d1b62332c69dcd391d0e370a69cc8d922da332a46cc101055e08f41f488d89a530a840348163901243c2000c001001a058a692c58f038611c403985b50b5236cc6e482a1047e008c69283b901e6370c0858ccb08023284693c09d089e47a2692c5a91b9216d46d9823f0542163c15f8db5013607a410f90931b86113c650ce9d1b81327617c8dac8e3f114438f880f0f7e1ed43e683cb25f60dd420c93491b791c7e15284510c3114e60b28dac819734046d6400f86ea36f4007837301963724152810108a201ac39490f10e3e1e648dd84190c32163c2cc8db30a7236c47b382351b69032e0658249048a176e665916d1b61032e2c883e7054a11442ed83cb0f721fc406545db854a16441f384510bb60f343dc88098fe218622edc2a50b2211442ed880f0c31176e00782a502023494166859107ce11440358c9d194220242ed85dd0c0e032c3cc87bf0e521f3497d84850a3e14c426d88549a4b0a943b987bf019534561458dae9a0306bc0b445a18b4e16825cacb171e4a48b25b4cb691b160fa480c4b6987ba0f8c6cf4ac38c0e181456a4abd96d20cb45ca4ab586662da24bfc97f156a0cdc561497f86660cb455e497792ee25fa5cdcfbd17352d9e19b8b6699d333a40b68d0099ab3354138826b1ba533566e7826d1ce933466688e63084a370a668c427083637023e7c41b19a21f3c669c7c10815334620d8e64999f198c1818cbc9283004c1e4423b84763c847af82391aed08ee4a08241047634aa4a0cefb048e34f249dc327038e0c8219ec33d1dcd1bce379894110da24ec379894110da34a25d4c10f22292dfe5bf832d175125063798245048e08ec69d493b847e349248ac3e907ba363a485c3f3204521c6308887091eb410c86c903e90e30ea4972402390e2008a456c65b24092136426890a8047039401790a90045227605280a324f121e632886550b7110be055842e8bd748d42fe40a98b8a0fbc71d40238152008c4a3407581ca03842a04023804617ac18040238046038407280d701c621942f585c501c6035c16f8075113917ae2e285eb11e21e5428345eb81c2038c2e280a301424aac19f84790ca217aa436c2410492091c77c47ef8b2a36622f5c3610bd51fb666987ed199e09ac66a47ed84da09c469440a9a4f602a2008c0e301c200441a440a98152035c00d9080815321e449d80e10056006c01687ed015216544368165112a086c48a815b047633f2054c0e301ca18bc071802d045e02946a28457013e33440508d15014634e403580e11a9e16442fe86010c1e183432a88ad11ea11e43f780ab0152022c69f49158b2a24523f6c7ed0b2a25023f7c0a11a2a0384015811d0fdd1fb601580e101c600b411787ed0fdf059467f47ed81c600b411786bf01ca03843f685411a951fb60508d15036202946a2837908ae00bc00d84c90a1214f43f787ed0f6a1f041e4840907c210641da8d409a3712dc1db4879928e17143408879256d211642291f51285334e6698d2704e6354266dc6830ace4d9a49dc93b128e17143408cdb0d461ae443d4cdb8b1e23c4071802d225a350c00d93910146355411d8cdb22aa3bf266dc0a31aaa07a40508d1b013e336c07180e104e23e5c128830d257124ee9c9893b0b9622729c9c89501c6006c016822f1a8608ec9c8c21b1a5d0bd643982f49ff73b547fd8446a71f00d401982eea71b18442c2536d8abe4db203bc3a900ee395a9c5c283056e))) (q (q (ReplayFast.packedGroup 6 0x372c04d81e90b3234fc946422384460d442078dca844714cc6d682d91b6636e423c8dbb031236fc1688dc7000a36bc033822b011246b48a9853d0a92088c1ad8db706be3d941a48db5061a468413482da86b70d6c11e85da8a930b646d980051b5e14cc6d68067045600c46a5821f1b6a078c18e8f411eca36c48e9826906a6446c6db453d8b1e16647b344798a6636b416c9340881f06246df82d91b66166430b82d11b8e009401580890136027449f8db51b8211b407992090bee397a16cc40f05b20ad46db83290a6636b41608dbb036e15220e7c475039d0f56236909087130094015808901ea07d407984671b850b4601882d11b6644bc6dd82d11b660f546db83290a6636b40dc80310462152489642d18a6636b417c8dbb05a236dc1c483cf0a5202246dc835f069e3f9c18443cf8a6636b415b8f9887130b446db85331b5a00146d7808905720be46dd836302220d240c681d485a30074168908d199500562cc8d3f00290b4619485331b5a06e40c48dbf099208ac11e80150b3216546e58dc905a20d4604d809d06a236d2168c5331b5a08ac0dc8db9031236fc26481171ff245dc17c885f1b750056651932f079d0016002801484b70e246d94005800a372c012802b01120ae42db91eb000a372c2998dad036202640c48dbf00ce08ac226846f08ea11a43948dc11b8e370c3dd825a802b00146e585331b5a06c404c81891b7e019c1158db706521c9439487bb002a11bc23a84691b82371c6e1825b86f213243df83c8802b36dc19485331b5a06c4115809900ce1c9439487f305a236cc17c8dbb002a00146e5817b00660074012802b0112073c6e3825b08f206246df85331b5a13240028dcb0362327c35f86cf0a7a14246e085ed0d79096e0c48dbf0a6636b40028dcb1b6e00541688db305f236ec0e78dc709920ca40d8822b0132019c39287290fe646b43a1811704b61afc29e850906a317d46e0425b81120d442fa830d04b51c962998dad05a236cc17c8dbb002a00146e5817b031236fc019801d004a00ac044845d08ae371c6e086d90bea11e61a8929f08f100668eb8dc6802b00146e582d11b6614cc6d682c51f3100161688db30a6636b40d88099031236fc115859908be001400a8db71262332c17c92311b75005600285331f7a36b2002c1891b7e0b446d985990a6636b408b80250056022400280f503ea0ca40798dc31b6e0be423384631b7636e46e38dc106be45cc4224005831236fc22f82d11b6616642998dad03620264033822b21e21ca488f87bb0e4a36dc69f89310032332c00a8005079e056c88b47258a6636b41688db31b720be46dd81891b7e117c0d8822b0132019c87887f10b3202241af834f0d7e187a168c2d105b300c411842d185a237242d585a5006600c4896933501e21bba168c533031205ec2e282d10586103a168d2af10f216e43298134831314cc6d68033031206e48ef8dc6831314cc6d681891b6636e417c8dbb1b32332c4a187250b1e019c1158033003a00940158089193e48c41688db710660d7c6e1834f069207d435f8683253e0b641208dc90b4616a432c8dcb026636bc04c91dc85b300cc01585331b5a0be46dd822b0e4a163c4a18d99199648c40448db905a236dc1af88331b8607d46a58db51eca36bc04c821f03c636c416c90a885a300cc90e822b0652250c392858f1b32332c11e8d4b1b6a14cc6d682f91b76372c69482d101320d4c6a242d1865234a4168800d25761dda918c2b7057a36dc6da8329047a352a0c4cd991996250c39285331b5a019c01885b1045a4cd48968dc91b6e36d41608329049236ec0db8189247a0cb43bc933c9b3300cc00e8d989a7736ec8428db48e4b00cc1eb45b3a51637220c4c1891b6e0e246d983d5856a103a0c4c5331b5a4d040c48daf026604c40188c9f0b660f542dac0f1045d0f5664f81891b5e04c409985b307a90e262998c9c8313045c2998dad036e1c940c485b507124d022dac47108d6371c2848dc0871308ac2998dad036e019c1278389247a1fc401985b51b960f5430cc58f0c310e26019844d071216d62da9228871311346e5845b07123702392c5331b5a06dc04d8067045644ac3928943889a48c2498c3290b320d6c69d8db08ebb37042c78ed48b6f0094015808901ea07d407984691b8516ce2d985b70cb114ce044816884570a74018912d0455103e018912c84b7250c6e0422b804a00ac6d982ad054236ec6db89311b660ab46dd829d011208ac1a882af1b9611bc6e084731b7e0de423a8dc7054e36d41568dbb01a6045c186831d1b5e14244a187490f8e103a115c2af0c4e372a0b1c03507ad00b62c982af048208ac3ae87d30f3214ca013c031011214e422a81f50b1e019c9b380271b6607cc6da809b0556058a013d367005a009c044825b013602746da8dc1056611ac8f5425b855e019c22a81f503c2022487891bb05f236e46dd82b706be0d2418682db04d2096c8d08db4a6cf00b401381b9036e371c6dd847112614d6e22a82b1229d1c7e38f8dbaa2eb0ae48ba52e58556094a487c58f121e4ae642b8db2921f16646e5890f1b7147d604d826b22b507d607f81f48c3b0f7441c40898c3a4ae40449340a0ff41fc6dc4a31a16a36f230ec1c11b750ca607e81f581d6332a044c08903e90a4e2d8822e83eb07d46e5861d1995) (ReplayFast.packedGroup 6 0x3c6d9809b08a203ac66583e9004a0a8411e832900ca001404487fb1e661c24043815b0a71009e12d800f804a0ca40758ccb001e0a7416182bb1b9636d40138dc308aa00bc6df83e9019636c4298861901d6332c0128329001e0aec6da80271b8600bc6df83e90196213c6d8402f804e370c00782c31b9603c40758ccb01d24a2c2d88dbd1daa00bc6e040e9804a009c6e180eb19963724124840114d5032e01f824301061c3c3bc8f96804f003c078848e801f01c401280eb199602240078dc3227a3704074800f1b86009c016d0891b8d009e0078dc3004a001404482d11b96009c152832901d6332c032883b0ee60224152916722c5009e0dc8538801f003c0758ccb1b921004012824914d5003e01280eb1996009c6df802d0b1e16ac6e582a5001e032c074c2431aa9032e19480eb199603a401c8007008200fc4188dbd1b621ee42c081eb0ef243d410c400f88a203ac66583e906521c2438887b10fa6003a016c0271b7e009416380eb1996022491c8db1007e090c074870f0ef2398c11781f3126d009e2d88162804b36dc0128dc9005a009c6d985b110ad009e0658dc31b6e00b4039808903c6009c22a844f1b96370415c80a501e5009e0f18db91b6e00b40398089004e372c15c91f911e203ca013cdb7004e04546da82a70196370c0fa80eb1996019410f809b21e246ec394879903d2062415b861f04ae0cdc6dd421f9b7236dc91b871e83c704546da81e9054e03ac66580cb1b8607d46db802d00ca03c4226847108e6371c6e58d150313026c87891bb071104560758ccb022a08e41e441158196370c0fa8db7005a01cc0138089031247b408a844d08e211ac2398db11b8e37046e581e3013a4a24157911f056a087a0c4c0cb1b8607d46db802d00e6009c0128dc901d6332c03280891b6a026c1538efd0eb2447c123818901e6113423890f11b8e0ad66808fa11b59062605281891129091e6da809b03ea03ac665806505720adc6e58dbb0e3e4d6a0c4c5a30b52180208ac3b91b6d032e0658db6805b00b4065c115091d00b608a8dbf004e02246e1831d1b82032c6da80a323da478c6d9824700de36b40758ccb03121bf4156802c831306dc01640cb9b7e009c0758ccb1b860c746e08373056a36cc153818901961bf215ac115011201c415a886486e70c746e08dbf1b860dcc8c78db286e7009c0758ccb23aa1ecc8a981e9054e1bf48fc8dcb0e3e4b9415b91be863b04540028089014a478c6d9880f05be0adc6dd82f90a71091e0448f3923d906266dc835f1f310456078907e81d30fa43e6402d86c636ea013c0271b66163c01691f91b9616646df8ed501d2370c499907301aa0b6a074c0251b9200b48fc8dcb004e36cc2cc8dbf0b1e3b546e080eb199600bc8848dbc805f11dc22d804107ea334494185710bc900b60138db30b1e00946e4802d10b60b746e580f10b3236fc2a18dbd0bca48a476a83731b8200bc6e189330c221122017c45b01d6332c0fa83f50f9d00b616a802d121e36fa016c0251b92163c2f380271b6602240168471005e11cc6e5402f9b8e185c7f38dcf1b761b041138aa8805b01cc079802f2451009e2c78856804b00942c792b9004a008c04485930b2a372c6df82b923b100966dc8025004e03a48d8402780e236cc0378c9d1b7500960758ccb004a090412391a51b6500960128dcb004602240138db3005a0f3c0794027822a00946e580230112478c0138dbf222236c40c4831c804f113415a8023000a0224419847107a2370c6e383db0072009c85243db81d6332c15a8023011220cc6e1840103ea1f34387871110161f4c2ee84850d0e152c2808dc4822b045495c431d81d6332c1f7803f089a001404483db01063704384846d0f62371c77c83cc822b00946e5802301d6332c04482af005a47b40798db5022a3bf43e28709063a36fc22f840e863b03ac665911301d6332c041804121b100b6157802301d6332c04480f1089a06242078dbf106611c42358dc31b8e37042008d27005a06d40dd81e91b5e36ec6da831d23a6078c6d8440f87de0f02012c02301d6332c04480250572370c07981f5089a11cc23784751b7e37046e391d5013a1ed423c853d07b600fc6d892431b66189c207453d81d6332c12082471b66490c6d844798112008c0128dc301d6332c2378dc108e636fc8ea87bb0e221ed404e84751b8e113420081f5057218ac2078db323d203ac665803f2349103e04489df1b760d8c1a743c99b6e36c41dcc2b324590e2616e826925c90d6e8dc8dc686a336fc6d9835b06a236c21adc2a100d607d42268005011234e46e5846f08ea37046e3809d06f21efc68a914f0f6a3be41e44351858e03c404480eb1c76332a0f9cdcb08ea371c03581f5089a07ac0f98db11b6a0a7c68a91f482c7058c14942d98ac2162a168c11308d2123a111c381086d06261948db703ea370c044880f22c504562998dad06523ef46db402b8f1a36ba012c11522e9001664f81891b7e00146d781310266009422f845d08ae11446e58dc71b82370c2f986590da641ba012c2d11b8e0224012838901e21502012c1891b7e14cc6d682d91b660b446e380250056088c0db8dbb01d6073c6658dcb04560ee46e188d91b6e480c15ec36324d108ae078909084470b646d981891b7e11e46dd8223056e0af41628db71b6a)) (q (ReplayFast.packedGroup 6 0xf3e07d803b093e47521e6c0a704da14121e4c10321510f06160923e877b1a0c36f4389865a0cdc5cf437b88c6105a1b9c45922390d6e02d805703590d4640c86390ae90ce612f938700523baa194c60f02a10c7609281bd032101560828055018505ce09c817325c249aa168c10307ad0b369378c0e857f17fc14c846f24b90aee2e485d1153d0ade3578cf2856b37ac2c442a18c1e097c14c429f867e4b7a12dc32d1bbd095e31c905a848f185414d421f806600840a4413b843e04ec09e89f8843f286c09c8b3283eb029423691fe83e728bc09c8b5c83c73aa4727816b1ae1073e607860518e5072e626852f18d5062663692b518f1060e63f852d1925058e0e492da82bb3aac0ae8e1d02e234120aec16f02da33b20abcb6907ea364a0aac5670ac21782074c6150915003e038800e81a70b9493b40d18a4a04fc3ee84ae819709e43b182f08183184c2c540738c2e4aa2037c0cb05ca315c32880c100e6129c03786ab0332196c33488e31c222094411877d0fce1e1c3ef91b718da126c29b93071c0a133477f84cb02ba0cac1bd82f105e60c8c0f38049028605ec3958513013a1bb2066c49b2601032e4b48c5700de2d0c3348e1110461f7c983896c818301cc34086690c9e03045c08b390a0212ec471813721f903065c6807300de1a0c32780cb066e26cc40f8eff108e133c3be84bb026e42cc4b5407398ae01cc0378651018230e46348fab0a6e384477f80cd0e0d03060688c5700de193406086130b0e16140ff839501a62cb49648ece81a7135430d8ecf212d03060608c5700de19440698e11104a1df40aa849501d22b9c29b8517141e38bc55c40e980de03040698e11104a1df40aa8c57242e125470888250fce2d0c84b85370a1603a41e1415595b6485c5964115a142485a060cc570182315c0378e11104a208c3f3904f14f62a3c24a85170a6e142c82b80e9880e036630b88f881a71a0403c40d180de17148c088230fbe16bc62b86830d0219a429f807909f231b424d85371dfe133417c8f86819b30e49818c6880e719a403988250d161754542866921c2030626a8a7a80e701bc35581990cb619a43c880c1187a01cc1748337019a135424a8e111cb23bfc828881b1046057c0ae85370ab21e1c17d82af06262084129919b030d03360398c3d0f2219a4066806f066e0ba40cc9049134a396477f905102ae0554230853b1041033606689a480e730f43348073134a3124066c4ef167101ce03790491c221a0c0668537136601cc5a140cd892a208c3ef86690ca213340ad89af12e6145c71740cb866e0ba40ad84e31cb103063be8fbf165a1df47df806f0d56425c85b408986662c5a043c495073a148c255407385ca3ad4412904c80df1a0c642403f8ba615e2017c60f04be17fa016c109018100ae30a8cf6804f0b14906402592ee0ccc19b896e800f114c07d84210a12061c3a4912b0f8e1c642048007015d0066317846f0bfd0056208860d0595000600a8001022236dc1518dbb053e36d41528dcb054236cc06985331b5a03ac66580191b7e00943848cb50992073c6e34025800204446db80191b7e00541518dbb054236cc6e98ee68033005414f8db5054a372c1508f7b1b65005600080d9002a033489b4015802a45346dc4015800248140758ccb002a090c11e80271b6207ac6d940158a6636b46dd934101d6332c00a803f1b6207ac00080dd225900562998dad1b7606dc0758ccb00ca000407a80190ff61c240128dbd01ba44dc44180151b61009e00080dd01d6332c11e907c804b00040758ccb004e44da00cc5331b5a36ec93c9340802b03ac6658243000203d406f80831ba636fc20085b2801f07ac73240058b1e0f32000c0151b7e000400284711a2a371a002c0151b7e03ac6658025001e36cc11e80010a6636b40db8dbb011201cc8428db505420ca400287090e1e1f143bc8efd059a0ce42c782691b62441c9144005800a370c00a8dbf01d6332c012800f1b6608f40138a30800300146e18019002a36fc012800f1b660a840758ccb047a0ca40158dbd00820fd43918001013a1d72015c0151b7e0e0400a8dbf2152006400a8dbf004a003c6d9832908e611ac6e58dc1013a0f5c2c78d28804f01041fa87cc800b00546df806f005e370400a8dbf08ca02240398027005a42146da800f1b6607a400c8025054203ac665823d000a3bf43ab91530f82095c186848b083210340c1802a804f00546df8465003201cc012800f1b660a840758ccb047a0ca404480871a96009c69d4087802a36fc037c58f25d500b66dd81bb005900be00a8d50803300546df80191b96116c6504019805e00646e3402f801e36cc2998c9d1b7600546df80730112114c23084591b86372c6e082c52279006606880151b7e00941948d2523f9005600c8dc3002a001404481651b5a06e4016d0931b8d0056002808902ca00646e1801505a2372a00ac025001e36cc6d680191b860a84194845f002a13240164019877a00940078db3054203ac665823d0652022446c835107d211446e583c10b1e00bc6da80a3057e03cc0378dad0032214403287fb1e661c240ad8086803306dc00c8dba805f003c6d980eb1996009411e82a108a20ca41f483c10b1e23646e583bd06a200140138dbb058a00bc00c8dad039602846d781b506b500660dc8018805f) (q (ReplayFast.packedGroup 6 0x1bf437286630a6630c48d18b3517ea34a40438bca979b0f1c6be45db8a56176a37ecbcd17fa28245f786fd16312f365ee8bcd0c1a2fd403c84951a7634e46938bfd1a6e2fba69dc51d17dd34e603c8bfd0cde30c478c8b189a6f02fc6f19042979b2fd403c8d29179a2f72694c60517952f3659a8bcc9a4f181c5654bcd892a30c46938bcd23a22c4a693cc312139349674e85c29a3730c481a47d982b62f72043cbef10321f640438bdc9a2b18548574d0186aa093c16388c699e73a9c31a8cf299ef18540a84cef840e155c17286f71c4d33b605f91f3035a101c90c4ceb827a262a671c6e50cc64162670c615017e0a6266fc5e919ab336c39490770a713346327838f13fe3de2665c5e511bd32d633187a09947159c31086009943408480b85091ddd327e3028bf4993b097c8a4802e98d7188447c92a918d33a749b643c780060f1a432c6212659216e432885a80e7093c0394c398c161af2618c6ad17cd249e31089268f43183c35e45538f42154a612c5670c4217ec35c8926982f1ab48314c13874612e2606c11119bd2fc61ba839e97d307fc7674be39fba3d6c2cc8ff297c3181458b4bdf9e76369411c8f8697af19dc19b8ee897a3183c2fd4bcf9c6633ac11c8e2a8fc3056c17287e0973f4ba47244b8199fe08dc67e47ed84723a021edc7ed1bca05bc1ed4b738c26440a5b4c2e51bad2d061968f89207d2c5e356925a961b136c2ed4adb85ca1f3a123c0bf048d032606480808e071354381852515b52c1e25b814e96071a04352455d8c42397a2adc55b0ab92b6e26a92d49573090c6a44a7d84ca0c9a43cc05d2001132e19f92ab0995055634181550c42249c8ef85c2881b4c4c20647518ea2368c99190268ee7195432886570b7e4b4c43c47518ea21dcc6cb4a31839a45ac2cd489f8c220ea444f4a1b8aca07ac2c34a15982e45f2509c0a119c524ce5a089331685283e5058cbc93d311544f4410182024492505ca0b141b4c2c5fa85d9153d282e5fe9351154d242e1358de087c30f844854a03a03e40b41ee903693ff11b41c749fd86421e324fdc17f25e927b61648afc8327410425f4135832604d24efcbbb065a2e5a32fca0b142a283440b865e933713542738a84931b014410d4977805e11bc6be497380ae086a4b7c51f1825254663e8c5d0a5e323a4a1c4b70299094e0f482a704a524de307856f04ba17ea461c25f22b91ee63dc8a130a4230523e2c0a311851cd606d87348f831f143e089fe92672d4c29b8b38926314b42958be0925f417c5298915840a081c559441d9fee10747af490f8276254409f896c91b3115470648b58dba3d3c36f4895a14e0582445c2db1f4521b602f920a90cb238c5f884dd1319217e12f92a890b7238c4d58bdf09e63162428c6070c0a2b42422c3c90b851ffe0bd87fe9077179c0e248338d5a1abc5834831961a27b40bf8b02862b1e443f383150c82205240ec4f3233d203e275868e90170ccc5b948078c420b2a3fad105267115362e986050a99006e00d934e8cdb19b42e7868a8a9f1fd43ce854f06ad200678e8fa5046e3d6a2a7cc0d0a9d1ffe99483568fe701149c292a88eff0cb4174877e8fe333bc0b78e1e8fbb2de43028b908f9f19c496e419d82fe04fc0ce47c780be45ea3e2c9fb0f830cb419b8a028f7f208458141f383e627123dcc51f0a4e28aa3d9c32d22311d368fd80532676112a0cec74d03390ab65be89fd027e2c22154c2ad05523cfa3d4c235045e0b0c954474f945a2d54620874f19191bbe31086ee8f330cdc36345398ace14e23bbc675100d1dce1f389148ecf1754757476390da3c123aec45525f51c660768718834314940d04759847a486a168c64705a11876228861c8eaf0a1c877474988e2487a3a3c1bf22c51ca62b38d368e4f03dc9a2472580764d62391c4c320d501c6038933280ab06ac02a431d834a0c720e2c60b1eed065e0e28196821304249ba465f8cbe30c22cec66f0b391c7e33a93068e3b181c445471986824a02383c51714f91bf62928f9087170e041c546ed88ca42e2360cbd717d214bc5f144479d3a464c223463f8bf217fc23988b4820b04143b344ff820a13fa0b0c1b102c118e6136934c8c5701641c1843907690d961b286bc8c3f06ec393415782ae2da41f683e507be36220abc1570c3e0fe41f88d908c3f40341ff8d8482af055c807461b9cfe3f6a168c64d0caa0b422b4c147028a15a2160c2c10465153632d88191aae1ffc31989108a1715342858477080e110a30cce210d1d17ce19685b68abb155c2ae87a8881b1b9c20645dd8c2a0c7c769929e8bb7460c70b45c99aae1a2431c892e8b6f0ba486f45b3824604bc25d45ab8c2a440a2d1c55f1cad15d632d8ce08ab3199444c415782ae408a2a4c7fd0fae15dc35a925e8a7b04fc990419d827e14940ce453b840608145aa45398c420b2c300860f0f9514ce32e865f17a114c6304937c89a71d1c2698bcf133613846124409896e1022289c05d1a350f6e1ed8cd51ba105ce0ad817289df15f42f2440d881a1b7a268c671099b196c8c444cb867e103494842d98c160b6224fc20708f11216023839f0e3a02ba23cc661103a1adc40087850c7e15da22fd2671c21021e268808688b7147c8c5440f8b5644ea206c6e706e23d3c36e440980ba3a6c1db43db814e335473982731d1d) (ReplayFast.packedGroup 6 0x19488b419f8a42067a46cc2a511b12cb604f8db287274aac1c942578d62095a069c67101a50f3616383cc879f10841e74007836a001a590c60f27051bde33086f6917f1abc45f4b1f8c163d32042c60f0109268695589a095e73f5c7f083dd1fd92116327884495ab3a742214a1780f23fc22dbc3370b6d1e5e1a383450f2d27be1ca8cec902f2d9454545b38b6646ca1dec6e7067e0ef232fc8171eda197a359c6b313e2148c4f746b38a4a149c58f465f8d66205c50b865e957b2a6c26d8a8a8ed32df45bf832f0ed12ad6751816f1ad120c685f81c7838e44fa3b9cab51579192e32587728397072c2968e248f7f20c43df4a7395aa147c57949d1999a2cb42918b2092df2e941968b7a8c3f25bc539852113a11186230861e969706346a281ad064e02cc1b3926912190a5e14b82948fc31a1c3f0486b860e132a054c0a910d636141f98d90965339747674b1384063b3a53dccf30c7612aa362d1570d89289693f922f0db528261d2938c940f4aa40228627082d28162af9295070248824cec3a92719053e094814e9337044416e45cf9336267226ac4d5140a136c50344d589ce135462a85cf1509281e61d85cf14f5281661485cf14f127864f0860914090a5e7b1829683df19540f78586915b22b46298c2693f70cbc75d41fd83fa000a4fbc6052655086601a8021043126261638988933b29e426d8a7a92af137c27b895693130a544b9829693032ee425d49678cd614542968c0291cb396c4b384e31651238629b8f488bb714542ed48b58a3627ea456c4e309aa267242ec5250a2e2892405d08f1e4a46721e1c52f09b60f0a3f0ca0b0ec220943be8bf516320b94178820714d51e2e1838ff0862b0cdc973852d02fe0c54423447f8d8214b429b8bd8810f021c5fe442582b6435a14fc52d10b9021e505808700122dc45ff83370ec220943c884252231021e505865b00122dc414f8bff066e1d844138b1913ee39848e1817b026e2b2c0d680bf17ce021c58b8bca853f00245fc9181105a1fe45f2829f1d2a2faa212c425141101d623f80bf00e91d86338868a8e5b188c31280f287131cb41c48b608597188c930846b05951cb6196880a8db3349416545db89b6176a004c0091412262c5f78b1917ba05ce26e8172884b05fc5f3429f97ee26245f542918c06440a0ddc621037507560ea85270a422f1a0eaca070a3e28120ddc0e72152336a0c9c0df01de0752043cc9f1a522f22004c08703760024148833f0dce074c0e88193034a3c9c85d83250ca21f1436e41938976193c0c942918376002419f8501053e42442cd415583163662080c6e703a607441b092df0c5a03ca03ac4bb094611ea004c1bb02aa1dac00440118dce0d8c45a400982aa06ec0e8800921160d8466b4009802214a40dd848702aa19fc043800900aa07440e98137099e12dc03a898b020210345a5808317862f14589849b0fc1020e04182910842106c6fc42919f9e109c6fd410186c221bc96f862901e500460dd815503a63f9c2cd83290c4e0042041cdfd1fca10947e84009810e06ec0aa878b094611ec8fd84a10ca6121c65986e70cce1af41a984a703a607448d9924f19ae0d041b083631aaa2d2c4c581e30e5a42f436c935f020209a4148828901061d84004816b1c5a090c72247619d3239dc1218d0482030314300801f04cd020e9af819904d202e41488289006e07840808083001332646bc8d6d1a2e35bc6a98d5b06f206c4004408381fe020c71f87611c89040674c8e7702023a42396c8df25de3f9a041c119007a020c0b5872c8f1712fc9a1866708f619fc02c878a82ab06ec04386670dce1af43068154802300446aa447ba49e06b20aac08703761b9c45684870332129c280885b08f6128466884b500aa05549a985e107ae40dc816901f2066386420d837501f612120aaccd50a72055223dc087115a216c2808147090e4a1c8338d3702ce370c341907b26a640dc23d8ed0915b140423fc4bb0982128c250924f1b7d11ee81980551c3210844c0815b178506ee5ce8bef010e199c0dd86e523462fd46e2898a837706ec5fa8b9d1596349c5f7847b0a2a2f9a23dc65d1a3506ee5ce826917ea2ff44c58b1917de13d40dd8ecf0ce207fc5f68e8c8377197447088e5186234a45e593630a3e22b48a5831110aa0a8c23f847b0376456a6ddcfb503fe36ea6e2c65d0cfe1b946188d2917962f7428f84dd101a153a6e1c667097612e40a3878b8f160ed23f0c67d0fc1370619690eb0b6d36fe43c83b49b7b14548644dbba1a6091a5f6c2c7048d2f6e5f684db17b536e61459298946b4e3c1e448458ca6195c422427384e628d26dbd389093d064e19f86e725224b3c36e40038006064a3e2c0030f89284e0018a12881b000c20644cb8006132a45ac003116918fe001863e8ad3000c2b445dd8006177215ac003056907d600181f49b6b000c89e4673800619ca013c003004d36ce001938a9b63000c97b4daf800637aa6d6c00326ad0876001821c9343000c4d0439380060e4a6ccc0032635355600193129aa3000c98c4255800609526a5c0031e9d351600190cc9a7f000c6f7433b80060cea69dc0031cd134e6001929e9a6f000c75f46f180061bc2486c00312192cd600191ec8f2f000c8c646fd80061e5a079c00301e500de00180368a67000c820408797aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c2b085c289bf1b1426f44af97d620fc16d8d910d0e0c0c16c83951c0a274c2d18e170b9e1a3c41287d7095e14f453f49d3907e2fac16c8d910d0e0c0c16d8e050ac2296c2ae89d31c2f014c42449d392c22aa43dc85748a7b151c29e8a4a895f275c2a389d2855b080c9bb40d1895e151c1568a2701a22d22708cc4318560f145ea4beb97d620fa18bcaaf13d649b44b242e985d20c5a52dc5a920ee23e2106c6850419296633586c50c2e401c127831314b2295c52d8a3f89d6151a428c851147d383633586ab230213344128a3f216e181451b4e058b8a20fa532c4dd220128fe51f860914e9297e8938f1489bf299412d8a5e8713375426f83889b3302a400449ed93da2a9a651c60b0ac23662612cc2513fe328a6c1c6212551344e6898d829bf7058c66c4df9823e350c11b8d5e9bdf159c36c49ed93da2eea6f5c5670c421ca42d68e5e9bcb171439485c69bc710440794de18ac2182c34186210db1377e1ad8c009ba718a431380f294e329c49784dd18ace183c2e1c6830c420f0440390770b85373e6e78a9e8c5b1b9c1a0862c8e0b19c417487048783188499a8fc9078134a63108d291b2239b2694cd290bd1373e3028a7695e70c245794dcb8c1608c46c88a1a92c329043048a768daf258436b4a718a2a147c5384dc98b8a07126d1cad915f91c6638c91c098a30f04394475198a2368c3a84dc79bfe11226ccc20d0b152bce2808d988a473f847eb852315e537162ff85f90c524702133c26720ba03b407886290a821b8a6dec5fb0bfa15b420b4c1ba2d6073436f4ad98c12307a561c415131f189c2fc498398fa181460a49799b0a262a106c387041925c620b93491b7923864b88983131e25e447089848ed32b0c3b449e58c6636fa2cfc5570b3d278e4f185250a362b621e0c5670c421a0c3e58c250bf60f0494949e393c6145c4f245bb8d0616ea5b3ce2325e5280e501833316cd1da660d860915f116ee2b390070f9616ea1a7c32112760d3a381c7c10ed237543818b9a9a83350457e416982d203bc92c45c98c6217225b1c33706662d8a6c4cec3089100961a58024976703c475c4b8f9b8a3232501cb8f065a2eca1f5c0dd01be18ba0e5c1cb1b110f861f083eb1b8e40741f2901287c3280c1f0901907ce403a6e3c3f107be409a6e2c605183d370e9c08294956b2ad47e24995932a18144df4d81a01236041f48ffe9b7f197476c4025804a14fc4d9900a9b7b189c3704b858d5a1abc5c24db38d5a1abc5c34daf982a139c6034d9d88263caa63ac53f18e9363e0d5844898eb06247f74c6190a22bd43048c188397072c63a852b18c136260e58c809a83181c6464d258c1e0a6a50bc5e91416285a679c4130089285e2818a16891b12347f844679a8233ca201c46709150ff62848d9c87ef363c692840307ee0ff46c44da387ea0fa47d74ce799ca08dc6734d8f9a4a363c1fc83f11b45363e6c783ff2039369e54d847d14ed34966928daf07e60fd46d34daf9b3e0fec81b4da588e639ea689cd1305f235326aec537182d33b66768d5c9b0b36144dc4d9992ae3fc26c8d335081e4aa26a9cd531a79362e0b58ea49357017c1da49579356216a270c95709c1361623e899496071ba458149ab91c626aa6bccf5b02de3a0a619d1cf1865353e6a785930b2a3f8a6a7cf550b223d823f7c7ef1a8616446a74d419a82351c1fc8f689a830ffc1f88d409abb3f7496c8d729aa73d541f48f589a533a742d488f89a4f17ec2fe80a5078d349680f90190802362a55ccab9258e34cc11e8f1095733d2c55c8f02876f01741db4d1b9e763eec1218da4973f346c11e8b9e9a3738f40b58e8a8fdf164c3f74cf39a923dac1fa8f7e98b33bec6f382711e7d2fce5f98d4707ca350a5f9c3ed07fe3dba4ddcd491ee20fa47bf495b9f8e3ab417c8f5c9103037407681d68d83472c0eb447f88fe1b044988bf2800300f401d80008ea335741ee8d5e815302a43a844e192b61384546461b8c3622047be8d70935726ec27984d9135526ee4dd84e118b133b66768d7107ca35b2676c3ed259533361d48486993f18448814c53890e055a0c4cc530311326691191fd1fcd30ce6198fd298ab11f460f418998ae321429b818898a74ad49768188910322041ee8d6a987703c48b04c339ae60f8c7ee4b2b9e3635c411c8f58943342b491344f789ee137c4d349f1943227cc28b89f09433149428d8b2a90bb2174619851b143130a6516817f18e527664ec851b151d2c760048b1c892313c47d3849120890d463458825104e1ff41a84c278146027c92a4c0980ee0ea49bf8213000527be9318547026e27ba601c0a3013e0a625fcd1fb1a792fde0ff8bc4978f147c266465f8d6a197a5e1cbc309e2137c6044bc39786136c5e34bed89e2137c62a4beb8d0e179a37bd1fb011e0a6a198c49b0ded057e198815f05f91276295849c97cb081c7da4bd983fe04dc03b4bc985922b8a5e2c247181a33825dcca2d24da2d525bfc147028a36ba53dc0771cae051c0a288711b5d267e11e8f9a921f240469f802a8277243c09d899e8a472ea41f18d7687331824291839914f52dee28f84d096cb0e2c1eb463981ee18e212bc63104ad282626d8dbc829f12d40a745638ac62822285c4a125fd127628a850a8243048424e41fb8cc207ea15fc2bf0bf50d4632e835096c3) (ReplayFast.packedGroup 6 0x1aac5e38a150c6e2ab2156c2ad09be1382156c2ad230220943be853108b62b3a298d181104a1df433586ab0a6218245e38a151f6a2d32298caed0a3e14c2156cb59055a2be2298cc610ae90e668e18399149913865228aa326d6294a26fca9714ea147c70644af8aea12469b190f688b7485c591442f858208ea215c30706e110a6303860517ca2aaa202d38f1bfd0f061018f0c877b194c5bf84be875f00740a3847a87334cac52342bf8dce440a0eac51f0ae905a62b08a5b0ab901ce69c8d3b006e12dc5a5403980e600e40ea861322061a1c014883f073214f437540739c0a19c4343803903aa00a415f868b107e05a40398dd10bcd0afe01c81d50ac2184c16c82bf02d238146ec85cf149e00a42b0927b0c260eba1ccc03903aa3814338868b0052184c0b48665215e01ca106c6870269075670286710d16209c0b4865b12c20752039c8250f2201ca0eaca93162e29da039caa914ba376c039831282d31a1c0b4883f0bce15846c881d50ce2381452d855d0d1620943be921707321b5c1064399907e1a1c16c85e70ac2296c2ae860b16e61bdc1cc86ea841b2bc45688aeb24ca259c57f4169a08e1a1c10686130ac20b6415f883f1b220ef418186f702d10ef67028039041a184c2b082d9057e00a493d81d51bb20ebe3388689104a1f5c3c88259049e0e541d78313238e0cac1de86e703a2374c07985f9158625c21decc790a8e311a1d7cb870a8e2df21ccc36f06da2122106c2d9072a075470290470ce21a2421488250fae2b742a38aea83ab19c401c8e050d0e182c41f820d0732179c34581d50052440c1e086ea83ab1a1c41f85e71b2207546f08969075d0e66343820d0ce23814599868b104a1f5c58a89d10d0e0c0c16c8395107e364430580390cca12ac96a84930c760e6401485e721822f0437b82ef1bd60d2c6ea8a5e8733274470281d524e908364b48e050ce200e4305820d1666440c34586e707320ebe5a7882d0ff220ac3de88250f9220fc34385e70b1e0b641ca8e05164e2d7c58c851f08fa116c2028967085614bc8f743999c0a19c430591030d16208c82786e7169e07540148b5f16121e6459e4389866e4b9a106c4a713a20b641ca86711c0a2d3c34584e7104a1f5c96a8b3c83ab2abc3048b26832704fc48d8ca50d11034609d92a6807319c416c8039072a38143458825105a1df43eb87f91f160344823819325aa4c9c5104193980e2f547d38c3c81a319c401c819311ca0b644e980390d663814338868b104a1f5c1ca80d11665064e01c8e050d16209447287d716322c9c557839916650336086829a80733814338868b104a00e40c986130d0e16341d78dc3253a075201cc20d1c0a1a3c41281930c2600e4343858d019a196c3dc925113a62de2066ce050d1e209435a87910c261a1c2c683af1b86028c12783a7055e30841898b791a72302c0668c0e855f184c33290ae83ab1e440ea420d9c0a1a3c41687f91046413c41287910326184c01c86870b1a0ebc6e1866503aa42bc1068bdd17fe097c3cc8b70841b062422d41d5849e20fc12f85e7171a0c4c6948c848327064c702820d09e20754618865b0ce2134434589e1104a2b2c2988bc2841b08340c98e0512d219c434588250efa0e220c9ce050326170c217820d15e2124456841939c0a19c43448603105a1fe4412877d041a0abc0c980390cca1a1c1de91e105b220fc2f39259100e0dac63a442f9c0a0abc10684298ce23cbc90b42b78d1620943be92168327083470282b7032610a421782ad095e13c461881d509a112be4f38acd0a4e13443568ae6885f121c34788250efa485c3dc8af115962b4493a847d198d064e0c9820d107e0b641d78d91056e423455c442992d20aba15bc20d1c0a133c3478825105a1df43fc82b7077b133c343883f0bce0e2490b8acb15a2116c6948ae30a5e2bfa1c4d21715e10ade26782af8cb638143478825055e43dc3e485c305b20e545a789f9155e2c9c23e842e855f1ac45a789f9155e14c4593420d8c3e38142438961041a2a6c53584f11b4e331c268420d9c0a2584243861f00721a1c267868f0ce220b43fc8a9b14d629dc22d8da70aea49d415b85291552332452e83bd0bcd065678e8d7304863e920c9cbc30c121b5a0bfc17f169100e634382d900720ea403c86871c0a0b6441f84af007204d433886891046413c41287d70f22364418183a9072a182c2b0806906961c0c37b8a5f14b22a0209acd911bc2179a034c25f057d00e601c90470d8a00e416c84af13a620fc6c8868706060b643388e050d16208c8278389099e0d2c34385b300a62ad452f84e111c100e636282d9095e274c5c48687069609a41ca883f0ac238143328671026a2f0486082ef032a328c10685af0b4e0c0c47c87030cbe0e0c83489191d8a34fc7e38df71ea23f0c76e8fcb1aae00e40da806908520abc3a0413585b20e9c3f982d9074e15842578cf90d8a20fc12e813524f600dc29985610cca1a1c25d84e5024e1a142d088f90326105a09ac6711c0a1a24411904f0d0e12bc12e856119f20b641d3927b060a00dc29986c50ce2274c305883f1c0a36442f38053026a194436c861709be05a66068848826b12dc1d386650b4223e420b816901de04d2362c2d9095e1b144e9cb2100b20a82362cbeb07830f046f045c39862075493a453d8bce)) (q (ReplayFast.packedGroup 6 0x1e1c56d93770402082c32e8b6b177a1e4446a86af0efa49b41728671066e0d54189882116360bf42aa825302fa206c09087648a630344338868b105e1e8c3e083571401134606886710d1620bc3d1835d26d625fc1ab8abe86bb0344338868b105e1e8c412879109a22c241968356833f067c1ae82eb1311149e2ab859c89a31efc58844ad84be0d3a18ac265134104ee31085ba81a34c2c18a813b01a2199c0588615215e2d7c9bb820715510346256867101a112b659989f90ce22d24704896c827704ec9b592e326ed04ee058813b0cce0c5430690af16bd0c5e9b58671062e1a2a22dd05f26ed04ee2b8813b26d614c44f18add032627aa09dc5710a6227c43478b331692209424b87d7027612b218bc8250efa0c5a19dc25f1a3a25dc7c7833a862b4604412877d062a27d45f289d90a4245ba1c4c3890a2a146c515438998da14845134315a302208c82788250efa19ac355865d0aea0e2418a937705ca2f942b9845b1035124624d8b8288b72a4c24d8a8a862b27e45a48b4f062a4d74973845b16110e262ba9181104a1aac85b866b0cba2abc575937705ca15cc988881a86ab460441287911bb60c4c30b824f200d02c62b880b084af097c9968625069d02c612b85d5016229da12bc257003a0d460ff937684af2c9c058c01d03fe095c30280b10c6d095e7798605003a07fc87b825681a7101c469401d8072007460c80d3003a00e41a8852706aa1ab463943558cb6206486a85c281a700e400e83510bba3174069899486a3007401c8a2c820f347482a807a803b0074083938906a22c9a083c49106a200742ea81d50ce21a2c412882f0efa1e8c5f284d107120a8403d8107058e47e430f83548713175455585cf0711134601c865b0bba169a248c351003a075433885d51616491c5f2435186a21814248801c86a3181400e85d506a20e6c2ba936300722c7200eca7700720074058c5d30fc1007630280390c6218cc31b84d10a4e02c400e89cb065a252c4ea815b0e0913463028351073630c426846338c6207544e685270c0a4dac2688a330d5e007452a4631807218c429389c88c6318141a8839b0aea2c7230fc32b25890d4632d83510c6618c492b454d89e215322e4c6ab10311536302854d0736172230cc6051b5d17762d08b548b9f181c3028aaa81a7138c06945c3977226fa2c6cb31073a18622b6cb3d21a225b2298cac5115a4dac47244e18ada3672230c4a1182504860338120885f0ac4230442b8cc233ba1a1c5670ddd0d0605085dc855b041c59641fd897e01840fe41d583aa10ac19f91bd0072075427082ad068249cc215842f0686074c6e9442f83aa10ac19f91bd0072075427082ad068210ac93986e70c1e37646aa842f08da433c2fc442f8c1e1b9c6f98e7a88570d0434381d50072138415686e708560b5c298842f0c42141c0e88dd2885f183c373842b05aa0b5c36e86e10c9a07d42fc4341868200e40ea84e10d0e1884314858d060e10ba2c6c34103aa1a1c01c862909c20ab4373842b03a60b721a0c03903aa1384343858d06820cfc1838cdf085f00e463086870bc610bc65f8a7109a110be16085e3085e414c7d4458d8dce10ac37091cd23c21502217c5e3085d1386373868726a6379434186210ace4cd436e8c250bf61aec9b242ad855a075401c858d0c3e373c27084d10d5e29722c6c1d5055a170c2c6820726ed16362c681d5055a170c33885a121ee20cc26645c3807213845088b8509a200e427089830fba073c6148cdd18b9169e9288b048b431814593458d855a0754270c6e7095f0cfc23cc25f1226223a15bd36b14810ab6156803918c211e49b1861f0ce20ada23cca4f21ee2abc1c4c20504ad0ade9b584cd0d5a28ea156c0390ce22a7c5aa82b715e9075601c82ad08f2075421486ab095e17541c485310b42163453884e08713075425785d500720ab421486ab08f21a1c1c4861f0b421634270c963151512be01c82ad03aa10a42708531095d13863438039055a07541c484af98fa2e4419b8cc3102d0e26590802126a6159c2ae41d58712075423c84af26c62aa2257c60518410e260ea8039191d0756257847900720e242d085a703aa138453b45a788f212bc1c4858d971a1d9c54d4389807230642c6851f095e46044118039071215d22c6c03918f912be25782ad0a63183c03d82a11bb2027c05c8155067625dc32a83c7031a3932257c479007214c42c684af0b4318142708dce8b1b28442ba8983132a13d433587dd262e28b200ec25f16420074010855d0caa3b6c7264531a30220943be8479055a00e4298853d095d15760178977082d12be2ba84af0c3d14f65f28dce8a6319ac35580391422133401c89831d62210c22d88da89c31d9c5bc447996be2c9c5a7851f167a14bc586415584be327419292c508de055222dc32b0c2e4b121c4d04f13061f741c48c7284af095c4f284cc873b2c941ce8b30855b00e450682ac88534bf46474399a61a2bd2156c0390cb60ab4214885109c21aac8c0882507321aac51e8b7b146d10a601c82ad08521da448a845b26d62d7a22dc25714e611e4559442980720ab422d91c3164e19ac1569181104a1df421491c310461f7c3558bc712d2137e59c896b0e3e2d0a22dc039055a4604412877d08521aac22d8db71555116e01c82ad230220943be84290cd6) (ReplayFast.packedGroup 6 0x35f40178cf3134234e49bc833b04ad088624a8b9d04422ffc5f7879b0a8a0d5a3ead0eb21bd1e6e1108bff06662e7424aca6b092a2fd458c8be521aa1ba432e866323462f2c3028b1717cd125624a898a8c3f1a0430f46778c26158403482d8892b125458c45458f36413c3638bdc892b2fbc1108bff092a15141998b9d0dd21f622a2c2e504422ffc2128bdc892b08845ff8bef17aa1f545ee42fb8cee0bec2a2881e84970cdc2124221963200241728a6b1316125456592170ef61e1c110881b17f508861258b9d04422dc433f86e5067e168631086dc892b1b943318898849700243f98acb092a17142ef8bfb14d6089c125449594d623dc26787f315961fc45ea8009242e2fbc3c18bdd0a3a1f6c24a85a109551fce33186e511320022125d2170592092a3f8c6e500121f66305910289d3147409e84e90a9e0bfe3be87d70fe1088600482210bbe2fec5358b190dca262c33d822705ce00243f9877b0f0e1f62110ca6b16320b9c186867f0dca0024331898b0fe61dec3c38bdd0cfa437c0ad832b05fe4b7c11082270ed24a545fd481b844e19ec3ecc7d905fd1fce7498bd5152a2dcc5654479805211e23f8c2f30c82428a30cc61917691fb61f28cf102da342a266c4cd137d1f7657582c91525003e250864f0ca6177c91084a30cae199c35084c10d72003c99b47c18426084401b400180020202124c7c10492365c11f8d428493092411e8f748f833edc6af82411e891efe035809d08ae453a3dec6b905b6466459a82988ad315a425f47b99ade35d42848d168f63136c76447978dce0cfc0aa84788b2f393432a802e895b0e7410d42c58cca158442f825f1a1213844d08d39058a393449d84ad1d8e165a3b4ca3521511d9e8338fc0890316a48fe444f889e106c24047418f4a154238fc7310f62132422e894103b51a266f4909e898f1c7c3a0895e823f1a2408f8767046e37e42638cfe8ecf34bc2638cfc823f047c121823d25a11d960e081c30b351d460b8906502de386a3a0c2c912c91c7e164897c8207040c51246898d12131c73a87ed1a051c1696684ba8e0735ec1f28d7e8def390c6ac816b1d2d1bbe5458bc917551b663108dee8daf024484680dd251d1b1607891da8d7730bc3f8817102da341a15dc6bb0576175c64446bb85762a92066d1fb019a0242359d269244d1a266fc8f0e8d0b0b0489d886e8cd7298452b8dc114d1197e1ec83d701be421a31fd0b51fb918f6568847d15e118ee4d98fea8c6f11a4317463380ee00e2318c475240d18967aa845d1eb9187e2ef86a28c332a7c1648af48acb2f0430985650422162a2e7c65319f214ca2e1c21f097916ee56a87508b4f3b549759109088516861ca81c48a1f101c28742d185a244242c2459d88d618fa2c6c65d13ed15e62908515030d15d68f38370850f181c143457385922aba102c20522622902102c2050412293a2b6cd89090d13362668953040e257229ec21f071514c60a38879097d11862308d3b0756051c26044df8d563e32016c0570059111e74e8447089113466418c5517f90a1e3558286899b08244aa42878412197414344918e5a401a239d1fb228a043c225445b97da2f6a165c2cb0375104e7d68444875f02e41d7439d8176359a1c4c25d19c10d563968014862f08a405886870ae20d5418a8ef511c60c5a18ac35511c60c521aec413006d0d5611486870ae217a4579431797ee3b3a114d30b0451009e30686e71be6132c0088026862b175434385711dea40ac5204287903224746df41218ace0a1a013c1d103a6048430690cf004e0dc2090c60d0dce433c6f9812108190c4e306841108d2110a114c2ad0cce08a42b891a306da1a1c28088e3261d0bf623884730dc105560aa88c281cf039c8038265006d0ab63438571060e285a143c72d04a7183480385f904c6378a114c57102fa08a4129860f057d094e0ea81ff050e094c472428783aa07fc9bb82290d1e20943fe81d503fe1b9c2b8817d0162168415689d11de2183c12e82870b1a086c493880700b6058c0d642ad8b4215e4778860f26de0e72114c1d503fe4ddc11442538c3218da114c96903aa07fc34788250efa08a4129863684b700d470342538ae214f2114c1d503fe1684114863d0d1e19c441187df04a62d7c958856c84a7137c5a9420ba70a17fa0cfc3151a8905fe145816505da0c8a0bec21703a904863068dd31e0d009e61d8027121a401a068c86526a502f69b793350e5102c698580b10242034405e937703fe02dc18b40d18ce21a2c41280bd26ee0b94068865d1b6605f440d8573071213320bec17d04b612445c3417d975a126c5d540bd8ce20344345882f104a02c432e80bd13f205f44fa9249169105f63d1860d0ae2181c5878aaf04be067c5a740bd81a227e4338868b104a1e445878b0902fe1eca05bc60d04be0a8405e80b709c2027c69c89a112761e5c6e984110bf9048606880b1024205f4105937703fe080422d420b81a204840be867101a21a2c9b5882f0f4602c49bb81ff0402229c55f420184be01ec15084e1013e02f469c89a117660ab20becb5f0ce21a2c41787a31046413c2b8817d161e4c2474282c70c2e01ec461893712e505f6338868b104a1aac55789f5216d048606880b109a209a41ae86710d1620bc3d185310242096c4538b98824319c434588251046))) (q (q (ReplayFast.packedGroup 6 0x6fc76b8f5d1ea23a0c04c816b1c6a023402a8f43083210d407e82a31eae0ddc22c91f106e5001600391fb008e3d540cb804d03ae06fc74181c31eba13240de8ed7013207047a881af215a0764440845100d6001c23b8cb11a7a354c07f816b1c6a01548bc870d083234547a188d905463d848a7862f0f6a0012026c007035638d4033804c815706d40e68f5c81170d4c69e80ff013232c4055820f212a3d447a1808b05463cfc915833d109216043ab40ab80b2065c8a184411df6490417082891e86212499f8f3e80cf47ec0034047800e47ec00384771a7a011c0268e351d3a45e41678054809b013469e4047800e065c0238e35009b05ac05640478356075c0df89431af1001e6f38007037a3b5c05587211d06011c7a98d3d1af205ac71a84b7023a07047a8804d01c2115403380fb029a06640e8808b181a3cfa055c04702b9024e0cb8092800f01343d3804d06de1c847418cb1032e011c7a980531a7a05ac71a8e391ea206dc0338de701f6075c0cc81a50d7a3b5c08e80ab1eba114c003808b1eae17c479f40ab81f6025c0cb92011eaa11440458f3f05661f140fa8f611eae0ac489a9122809b011c7a98197012634f402680ab015b1c8474140ab815606646f38197008e3d4c0498d3d00763d0c07d816b1c6a01740d28ed7036204947af833d08021f343858715242618e40568efb1e7e09a48d74125896e379c0928d3d00ca3d0c04b82230f8e3d8477d884925f1049669e8de708ee3d546a981250a2617941c1858f079e3d5a092cf431bce16042be8efb10920a6c13940ab832e011c7a980931a7a02ac091c07d030902ae0cb90751eba114c0918f5f008e3d4c0498d3d00ca3d0c6f3809708ee02ac6a982231ec2075c0ec81af06a627a2055c03b01f61f344e7870f0e221de43e980ab0905048e0cb80471ea6024c69e811788020612055c0ab03b20d4c169404d9eb635e40b881671c69011e0cb804707ea024469e40479bce109c1ca8477060a011c0268e39022d013669e80651c72048c656836f04d201343898f5108aa32c409282a9050a1af2092cf5101f6025c09241239c723d4422a8d3d00ca03ec04b81970246066426b871305ba0a74092c7fb036e06cc0994123832e1b0208bcf510142028c05292ab1dae3cfc222830f1191011e1828d3d1bce3d0c08b87ad060a34f47a18de7008e045e21387170f861f44414875d04da3d8479f85f522aa3d5a023cf431a7a01942138047012e1ed48b48725048e0e344248243025a38d402d811702463d540b380651d06049446c84811ec104960ac8bdc824738d41ba845107962fc430e83a10cf2129c2ab814b02ce15240d28e83100a3b5c0d888d90b3d045e71a80650066045c09181251d063b5c0d888d91ec210dc7aa837508a20f2c5f8861d074219e42ad859f0a922012096ccb102d63a0c23d8f55025a46cc019812f0b5a0f5a23dc375074215c442991b282f31cec0bc445588aa114c7b08d4b1eb90e260cb908086fb109c2424355a3f6379a182c197012104b609691b285031c443e9844f03cd065e0cb8184848f1d6439241e79d3a3d5a0cbc19701be079c85a8f5283cf044c7ac83f5021634f20cbc1131eb2354c7aa83dd02bb014c7a941339dae0a2c741412b9436483a042c6630dca468a038d1070ede1292031c69f09a62ae2015c1ff1c09009634086a08043018c30986650ac2468c095813309ca008404286cb0bf5008603180210d662402010c6650256158409984e500c649a4015807106020a048b68145006200848d1802908621604854815d19c61a0434884d30f5200943a2833d0cd5057618085030dd601e43a28683091904ce01085611a1249ec3e08389006d04ae01080bf035a06f493d8c090ac219948d1802900c604ac375847b2006065c01881330cb21a0c36687a909fa01e418292be825702fc0d6927b181219948d180290ac2018c67181e7178a04ac099813122da1964349869102ba134c012407180c62f12010c0bf0c2600d40198021074a243c87f856c805700ac089807083cf018c3e08bc480e3123c01540638cca345405f8613234649ec0388063212a074c0e888c704b203cc20888e70c6e23e2038c6130cca42540e981d1048e231c2c0825923e636d44804063a4f6184c3328563212a074c0e888c70e060d5403892c2802f0b94356866100c61adc41a90e3182e0df43c287e505e214340f38049002d1fc63f8813721661dec3be91650f3a34048e347f1817e1ffc0d6446f865e02fc6b0879d0efa1e448598e7d26490d0668e825f258a327448984e10ca20c947c7846f1b5a41e41a042978c1e097c9628c9d1226336423783eb20f20a5a3f0c52b0a2a2152381c87b0e591a9e6c086a70e051f667bf8fb9047a367a08fc11f15711e6e2f48a0e8933007c24c46a787fe0fb47fe454597e626ea1abd35506ae2d5c8d58ab0892b055c0c2435795422d5c57b43518cca1b9c40842218d021a9a0c2c22117fa06143f085c5107e07fc338835121c220943be8fb516310d46110885a830b0d5c5ff800904422ff41a8803917de158416c8e57072a2f9c0c28bd486a3088458c835117f90d5e1108bfd0fc22c641108bfd230220943be8f4704422ff48c088250fae15841108bfd007218445f78b191cae162c5ea839519d630fa19dc8e31d9d095e2b08d0904be) (ReplayFast.packedGroup 6 0x4ddc557404d80c601ac03f8205042e0b6c0408b0f0ae60132040c06300d64daa03fc2b7149d01ae031821707323bd418180650baa40ac4ac84e3102d019616d861907822a7a031c2db13da085c1ab804d86163c32025c6f300c62122023c2330d064932020d27f271e4b5a009c6e710c1001e7c1903b0b32409a002cf850b2a40a2000c0011eb2004c0cb848e800300047ab80471ea60ddc0038e35060a34f401e800501fe0fd413a808d08362374384870b0ae21e9402080090aa224c47ae4013808e3d4c1828d3d002600047ab800508ca11c47ac8f5d07ea09d40468bdd0e1214ac3a0404780260e04854921d22121c8400984711eba0c1469e91931eb203fc7b0844d0b1e001c71a803d00ca00047ab809d000a3a0c0dc804b008e3d0c152842f1bba2d847a886bf067a212461d875b0b02017c65b404b860a34f407f8f6100023d5c04e8f3f055620247d040479ec2004c2388f5d060a34f407f858f00ca00047ab809d057a10bc7a840138e423d540cb8e830096011c2648f5d20ea06648fd8de72676004a023c04700023d5c7aa837908ae01fc0008f571eaa3a0c023837908ae012c0038e35023201ac04e8005032e32c40b093731dae3d448a28efb0092102c3e186f503c2079479f8f651e820d8c1b38d2505121af2025ce831eaa00047ab80071c6a001469e803d009a020402593308103001c71a80471d0604640008f571eaa0de422b80051aa6424c7ae81db00ff334c399404d9a7a011c7418f5509923d7402690931aa501360038e35007a00047ab8f5508ae00148498f5901fe42ac040404b8f6e1eec39b871101923eca023ce83008e3d6420c8486808f10640008f57032e108420d8de71ea60164082924109fe066476b804701fe024a023c1b1000e38d408c8f5500023d5c023873322721d0c3df8187053a14247ae81c30dfa11d47b082a505563d0c1418f3e808f06c423b80071c6a04640008f571eaa115c035809d000a076c7ae81c300a634f46a9803d0102022c026870880831eac20d83a10ae2002429f4001832e01046f3800108c610d424440019eb204cc0568451025200140008f53008e34f413a87090e6245a407f8065032e076c7ae816303ea3b5c14e80990362453a023c355008300040038e35008e3b5c0cd80132676010474e88b08083001c0008e35008e3b5c0cd8013267634f47a9804b000a010420c80fc808f025c0038e35000a0a2c741811907aa3d740dc804704aa0a7474e8f550c4a13247fc80f701f234f43218f42808f0a2c74183d51eba001c71a811900023d4c0028f5902660f7422881db09921ce43dd88388003001c71a8005014e379c74e8f55008e3d6400980fb03363b5c0298d3d1aa60004384828b1d061c7c03f40a7832e10e405581970872016406183830766129c0038e35014e34f401e81991d3a3d5400283e901fe02043859121024a050a053c059071101fe1ea8f5c80870fe40c24013800e38d409280131eb2001c71a8043000a01fc7ad812f070605040968d3d00821c9c42084190e1644840a184a7246609a40538197021247dc62c414187ca04ce74e8f54825f01fc0098005000e38d40218f591eb63d5c210812f0127024c69e412f87fe010203fc0131eb203ec0038e35008600140968d3d025e3d5c210912300821c5c6a9840122d21cbc1c092011ebe01fc0a181411eba088c25387c707ae13e477d8fe70bbe081c4a8412f825a3a746a98184825b014c009411d88fa0612009cf59014e00147a9801307ba3d5474e84451b09004e7ac8f53000a001c71a811d1eb6004c25384fa8253001c71a81258232046c099401389ae1c5c39780fb00860df40098142823b135c38b872f01f612a438d801306f9042669e8efb000a3d0c42481de808f10c402340fd800e38d476b819b1a7a00140cb8f53030202ae7ac84630911011e2318046811b09d48e4844e809b06c490a87fb21da0a7419a830d06923d42023c1970915010639380f702a5001e020800709a63d6a020c4fb000f00140038f5900823d6c0558987011a3d540238381000e3d640208f5b0a96477c7ae4047809a34f40038f5900823d6c0468f551ea6011c002828104e902ae0cb83f107fe3d4c69e805d210102360208f5b000e3d64033c3e50309011e2a590bd1eb901060208419008d01060038f59096e3d4c03384a7000a065c88a8d3d008209d438587ab17e20e7c7aa837703cd019e0cb83f5222a34f2026c1972229011e0038f59000a25e2003c487008e001c7aa9193196212e432786571d0d001e0238007009a10ec881404d9eb600147a99093063a059c7ae8ed71d06131444a8722808f10642538005175212dc69e8f530082011c7aa88b117e21ebc38887270102379c07e808d1e85011e2329226800f001400384b708623d6c7ab90931eba0c7476b8509135e261426c89a2800f1ae491384631b1e42b2002c197000a3d64003803b8e6a075a003c0051eb2001c6f383051a7a00ec07b81970332123c243844d08ca118c20c8f551eae02bc1bc87130f4a102a005c14d029204a425c400797f200147ac8047086a3d5c21f8419000e069c76b81ab1c6a046c0cc8cb102d63a0c3a380ab039a083c84a8f5d1ea23d0c22c8509054603f40054047800a121c7ac4007832e075c8fd8d3d00ca00147ac81091ea606bc0de81c30382)) (q (ReplayFast.packedGroup 6 0x2ae2048c487030a36142668d311e520fe479a408181021ba404886a10d02317a048c76b17ba020462f85df012225b44c8815d134d02462438bdd01d601f462b84f31b3e11f460540818dd2163c5ee8091056e17940108613220602042b2823103f50ade374866320b2121c12680530cbe0f82126c74522120fda048c24d0dd2163c32786a10bca380c5ee8b3d135201f424382b715be18f42798090856f1744101822710e6485a126cbdd00b62cf44d4807d0ba20af416782b704990b3e25d8bdd0ba2163c3318ad7044e13b409e8e6b1c7a1a5c0fb42bd97ba2cf44d4807d0ba204dc571824d84060bdc3c0868d044e09320fdc487044e06142c781fa812302446cf42b7826e04f415e42b3a5d6119a155c093150d0a1e429910a80b70adc02d41098876121a07bc3d707b200d42da405b960631fc8458b0305560b4c649805b18be14bc26c8e511fde482491191151865016e374908b16060aac169805b19261a9432686510c9e2f74084832b066e03dc5b74109921212e45e940f786420dc4159811105ba0ee4060405b8dd21a9432782d302120b3c1558b030d52422c02d8269042e0a1c64580f705ca181c65790e2850f1aac1438c7b05ca181c871428784d2085c2e2828718b62a74297820321363c7a084c4b916cd016e05582cf05561ba435286690c9a1944581908b05c2081c44382f7108e1dec8b2805b19022bbc0848b8d066e471c127927d17a104264bb8d7d1c26347202dc2cf05c2081c581908b00b60bec26e89c3059e0b8410386e90556221c42382fb0d4a1b1c3bb879906560c1410b909b02110c1637486a51606194468e8b9285f72c0c1948ae080b73c7442982ab1ca2016c16986e90d4a193c94242e196063222169cb0318fe1ba43548b030bca160416982cf18be2bec552818509b2080c78e42d38dd2156437486a916061792167cb0316b50aae58182b716b60aac15b8b03138204f462142bd897630aa15bc6e9160602ac113800105630b0442b837085571ba4352864f17150aa610389be854b14f4854429d89ee002214bc29d0ea20a5c0b68b8085473a840b58d62853b2f3c6738243047a38a214bc7511e010a262d491df1fcd0a0e1218f1685031bcc0554275925635c20eec76503b909ce03e8a8e846f0b948738333256608dc17d426da11e2e3212bc4d909bd092e2b1825a848f063427091a3078e18344d081c70bf5088e172913324d507ee23391090a8907d6338802ba1aa209c7da802b0d15061e2ab8be5040e172c938400b80161302056c257015a061a0f3d2a11a75079628a852d0d91077e10380aa83ab181428f849e8377212405541ab80ba087c0a4910f0af613920d1c561133902ae0d18017802e06ac52e80ab1b9e00a44b04017949e005c09b926b21aa02ac53b8661162e2a4a0d7c15f154d06ae00b8137149e06ac3bf8a628357256454d8a4f002e04dc9358785105e23fc55386e90d5e02ac53881af05224ab2055c017026e293c54d860d0156468c881866314fe2d9c7208aa68157005c09b8a4f153602ac531815f154e0214554926b0ef6413c6378a8a82bf293c00b81371536256427a8d0c802f06ac333801702be468c055c6e9154e08a40558a9e82bf005c0dd815f154e1ba40ea867f067e4a4495286dc83ab2a2c00b81ab02be2a9c4ac8a9b09ba1ba41488a4f0cc22aa435587e11525057e00b8a4f157a2fa40ea401795162a6c0dd81a314c62a4c28a86ad149e0b940cc830d0cc2226c44b867d093614ac0ef8017101a1e240af41df8356180c8818a63153614ac0ef8aa70dca213455441df8bb62a6a055ca9303562a6c0558a8a834725640d18a4e83772a4c52e8a8b1536293c17389590376092c55441bb953606ac0ef8aa714ba2a2c29581e5037629c452786af0cc21b94148885483cb061454d84d91515077e0dd8a5d157a29c43578a4f24223b3c6e781ff0071076e03b804c837729740dd8aa71516076c5318dc112b1076e0d586e9253506ee0d58a4f062e2a7c03b83a903fe37249bb41af96ce06bc53f4015802a06ea0e1c649108904ae207812a838304c486141b78226100a0dac871181106ce0538b5c802b188c00a416982d21ca2034c60f00d1057e33e815e835f2a2c5b48a4e835729fc52789590356145c54941ab85ca375c54541a3953627740b98a8a8337109432087e28123074c04841978ce2436c19981ff1c0a1c020c9c341052d022e3eb87e70115061e01082c4811b18843418013011906060fa85390c6105c6263895882c7393c34f8e6682bb0e6c30285d7040e45445f24159992a0cbc5dd40a9815206120a9c61b0309052e2e681848283374c5e6413383f6068a097ce57007104b60ff81370c6504a62388da4824b422c1b0859a804b177c0124115927a161a084cf0b1e3d0416304881881ff267c6b440fd95762c041978ac081f7353c20e40f999222a341e28a6c81ef24bc5518af904062d62066c3571e4103262928192818726741d488710779023637386650c4218b44938683011902b619f86e708f1029e59e80a7169d02ae33783a91b9228243d88477080e432a053c5db1691024e1138000811b182c6c18f130f9621149a5408b892e27ba040d16d019901fe307898e80d707049b040658cc20452031c3332475013610b804d15ea2d541858064809b01ac0318205009a) (ReplayFast.packedGroup 6 0x15c43438229062a0ab433380b10f420c5c9518167250e419c9a1816f010e174c0a68605072a01b43078671171a1a2c412882f0ffa1e443d1803f03fe01bc72a8bae80df05342b8868704520c54156866701621e8418b92a302ce4a1c833934302de021c2e986710d1620943fe89110aaa01bc42c414d829a0c5c56880b1055a199c18b82290ae21a1c3d092a302ce4a1c9a1906702de0574043416f82da18ac33982a082db097c3078c9d0b2e071c2fe415d81620c5c15682292546059c343815d0a0226020aec0b10d0e0ab411483170ae24a8c0b3928702ba13c483393430c1e34fc1e385f90bfe185c127816d0786149c0b781ab11ea2dda0d5c2ad0cce1e8430782290d0e201c375416f974a18845d1416d974223d45ba41678ca6128c25080910aba0ebc01b415d862e30520abc687009901063068443089602ec020414d84521a1c13485710099038e05180a501c603942f5412999da0612092c22718fd047e8da829a812300d4307856f012100ee051803a81d3183c10d81f10123097401d405b806e34e49b44055a1ca086a025c2f103650106052835c8077082c2fd4025840a2bd200dc26d169d002e00d86d700821ba434086a1003616c43b58487004a002c1d884948037016c025916d0ed6121c00584d30156006c4bc83690fb1006e01d86e9008200940258853236645b402a800b09a6006c0ad8d10809703ac02d800b0095015602a800b0dd20104012915f0ed6121c1d8812880ab016c00586e900820094143915f009702ac1b4804a808303ac374803b01561dac00584d3030a01043908ca88083061424389791382089c1e28f7f0456408a00dc0ab00b60da45cf400b8ed6002c00d84c100aa051c02d908d06d2047c0a687210dd2121c194809100824cd411583db02ae2b2a020c05b007602ac005801b09821c840a6811f028e42341b081d119ae14fc092832902da1dac048836900822f7c0748d34825306141158156823f006c37484b90ed607ec250812880371ba40b3801b0afa440a00dc1670036103c3b5933520ce08c489685a501e24964300401b80b6014c0a6800b00761c843b580ab0dd205bc012848700360da4080811f0702477c887815d008225e41118f3682df059c37484ef2205059e029876b0dd21a843408185090e09320a6c6e9029a059c25c85830b0237cc3504167829a1ba432786a10afe440a0a6c329042d010601d8721015611fc65489b28017002c8b6800b0ed6010402f9197001601043749245097620f42c181508083170c005876b0dd20614020883d098101060128040825300940a6404187ae314a005c041098201040058128829b0f5c24384948253126410f8167029901060d586e90ed604a4116805300820734884823d0e0a05ba11ec76b00b604a4331821f221e182c1b5416f815600ec02d815d02de26cc0c284d9136e0f141138f7283571ba402d876b025208b40298041039a02ac33186810d42121c2d981ab02ba26cc4bc8f371b4208e47c0422d90ae08b4012906682531dac3748129056e00948338881225908ae07b86810b621a82094c053015600ec39090ad216a047a027c4d9030901060e680ab0076016c374866311ee19fc2cd8fe72522306c1af840f0082047c029805b039a166c1af803b0dd219fc60d80ab11ee3f9c20786632522010408f84c10017013c0054041825216a402041cd80b60da411e822b0a7e12840e68883225a09ac24c84c0839b08f429f86e90c9e1a8485884a109461dac0e691c504a213042ac8766839b00ec8ef81cd015609ac08f9115098109ae01d81cd0ed602ac374805323be047c34280250c5a419c8964251842e47142c084c0847b12ec25c876b0dd2198c84d81ab0d41088e154896c824b00ec02d896d169e13740558369024a24cc68d41e1a66a215c14a416f8156016c1b48ab88207198c33f810282db457c266820319522b2a0a6c0ab0076016c1b48881215a44b4854811e8293080c1038af481031ab4198403b807602aa02ed3351dc500ee5ee81e1167a052402e803b0dd21a0435085df01020ca410b820701d633940b689a8829300ec37486810d42177c62e405d80760534040805d02921a04331856709c90536040803b0dd21a0435085df107a457c10f8bdd029a05bc0f0c07d13510536040814d00761ba434086a1167a19842ef8207134e287c625926d0d5a146c3c282910d6d05be6998d2d07be0fc469790051a6105b609c8a2082bb0da40ae40e982de39c411e8e74809308d448b82c1064100ee5ee8c5f009225b433d822701d2088c0b6803b0cbe4424159416d86561a1411a8917135a0c840b640e9809202044a6896d026e04fc4cc803b07ae442425e403b81022f7402480eb18be089c074803b17ba15143428235122e0b044d683210d4e05b619b897481d3037411981130a8901265ee8c5f010201f414b822701d604dc5ee805b06c20af411a89170462213c119885701ee0c8401881e101ba03b4078818f23661aec9af815101d2364c68882a30dee34cc69083bf0232026c13580490df60942074c13717ba05b46748f010fda33ec67e826b1a1e0c3c0748ab6857b35240b6872119fd0ade4408232852f2cf45ee807d18be174411382e505ea081c14b86e90ab2317214bc2e517ba174403e822705ea080c57141fb80a6457c260415d852e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a245708b3b0406116c767402b8d5a0004031865b04520aac1138a85147229248a0851514f200ac64f810514dd018e0498a8c80af1b9c3418069045201b4031805718b5018e3418c5f0c261b9c33f86830bce018a037cc4d01262a0a036c06904521b9c03682af0d06015c638406d80d208a437386830bb60abc02b8c7a80d31b9c33f868319220abc02b406380021a0c326858500d20bf407d86d300c501a6848854300c73fd42ca8fde80af19fc34193530bc6015c7fa82fd2121015e33f868326a6178c7fa86d301f5003619f86e70f2e097c44792c501660c940e48dd2800701b40af8057129201b40d08003104a19b449f8567001a211c3ce8e850112185c6be88ae80af06840368003104a19b449f800d10ca029c06588ae801b2344462809b034240fc3c990d500da1e3c00188250ce21a2c3c4931f047e031c00680cf00ae3c8c7df8e1480af026c03681a1207e1e4c0fa8003104a19c4345878f0f124c7c11f88928007015c0ff806900e60a8403d8677010e000c0368687012a007405c821b0d16438426780d103420d4c04882c704be01bc30b82b9069e19540178d3700c6241204ac1a106a602dc10040738f22068404c80730f6622ca039c05703fe021c03480030f221df4036809511aa232c338904324d61a2c26781371c0a087c18b80b102ce12ea02bc0ad0efa0274128809700d2183c001806d0ce2410c7da868b099e171402b80b111821584950855c80af01a430787e703420d4c04a80572206059c25c809102da43941c18072812f025c05680690efa06841a9806d012a0b140588222812f02b4034825f03420d4c0368687012e026c05f83091bd902b63c8877d034202643d980ac813b1f9c253877d1f6a06aa043c4a700d206841a9809d010e0804105409d813a02643f38cc10f920a1c11588ec810f129c03480b7041501a6001806d00d2021c07381c704d609e47028112810f01a408388a5010e22e2083c06d03fe041c70280030227203c0c24107838e01a60348107115e23141048938820f01a43b680970136039c13e8607127101a63b6806d0ac204bc0ff806881cf1df413640ad9f6a22ca034c1a1012e026c4578f930155015e12f8099013a338445b88bb117a14645634003918a1e4446a88d1000601a403688270eda196c04b809b00ae00e449c871d1146181458b88a880af1df47a3400380d202b408380030752085a001c0ad0efa068408381ff05ee04dc178864100d21db404b809b0006015c4548f931119015e3f3876d0132027404b809b0a221ad428d827d10e9000e25f84a30ca6142c306866703420d4c04a86bd00ae000c0738831033d015e02b839d022615b20e6c60d08220c4c2fc410785ca01a40d0806d015a1df41a9868705e604dc0ed4069834202b441787a30efa07340ff81070cae0b8c32a82f300d243ea0e6c77d1f6906d633b81ff05ee0bc409b82e3036a0ce2056c791012a09340e681f111d208b4465827f015a23f213fc06d03e2093418b88e883e309343f3806d0132027466081f104fe0c5c48f427f813a02643f38cc111d907c604e80990fce33040e688ed0042158404a80ad03e109e60ff876d034201b43438097013609e416481ae84d71db40d080970136229413c82c91111071e3b681a1012e24e40e388a504fe22220e3c9390eda068404b809b038e1c7413f887e838f027404c87e7038d07363f38099013a07343b681a1012e026c13588b9232a2222135c09d01321f9c6608920849b0934135426d9f6a2282135c09d01321f9c1358cc108320a1c0ff826c850f01b401c891e84db1df47da87e7035509ae20c877d00da23f401c81ff04a33ed445c424d904e1f24302822b049901be0d083530c1e097c03792c4849b01b432d8b1711f5068603681a1015619c4345823d8bb2061210dc67100d9068646b81a1043508b646a88b88457027404b86051cdd088e7da88c0843f230446a88ce84171f9c3c88099013a06ac10f88d50415087e3f38791119623540d5421b80da08a449c41a1904a1df43a5806d118a0684457921702bd06860368099012e3ed493581ff026e00e4010807710fa0684481420b998223320d5c099013a06aa0f8c7910132026c0f882e9116507c63c888d50efa1d2c0368099012e21dc7da81a103fe04bc46541cd914a071e66088a8835722e466088bc829b080c05540cb85ca025c04d82c90406032a037cbb31b7901b64a2806d124206ac04286e5029a071c28a842d220607343568099013a228445b88b90c1201ba0e6c1ab0dca053404281c70a2a10b488186ad039a2294474860900ca22220e6c6610dca02140e385150d5a026404e8cc10fd21fac86a8837115e485c3048884838f026404e88ab169e23bc28c842d220630f466087e921aa485c44841ab91ae05340d5893511562d3c19982e5172a22420d5c14d11ae071c45488bd03560b945ca888c838f25241998099013a24a48bf92e683570ccc492414d829a1b9465a416f87ba06120aece4d04be0bb419283470281053604c809d125a235c4a48921125214b48f2408784062222037d099198101b6496894500da1454216815080db241c45e886300da23ec37486632206468c3b8406d8a3a2da201fc5710d0e08a40588317055a199c0a683150f424a8c0b392872686419c0b780870ba600fc28f854c807f) (ReplayFast.packedGroup 6 0x34e43388659092601e487088250fae12ac533807e813f025412f860b0ac21a1c5f585e7019502560318c6b012701445b380b1115a0252048c0a3014a3caa045c2eb14f901c605d860d03160634050805f073a112487f82551ba6098c1a282530caa27f202dc60d031a02841238265063e05b401b405180e201440048687009a016c0048687026a013202dc60b24f6158433281c5107e04540f78b1f0ede46bc69383270c4e091c92c40518332002434382690c1e00a412f8865010e230c14c92430bc6171c1818ccf184e096c4298f951c02000415381e922b235dc02880e9048e016a043c09f016602e40ae818d03160502038c0c900e2021c0108039012244b40ff8169020a006e34384d50ce21a2c412877d0036139c5be908f0365021e1568b67170a021c8c382ad00122ed404388eb00e2021c307800901161e7c413904281170ab45c28b6701261e443be80c71b76022c5a240c7822607fc72a8b9081271df41568c3d174e2cbc0638dbb1809021e15688ac80e31a1c004804d208e01c42e28e05027607fc0a58ecf16b501c6347882f0f4620943c880090d0e01c45d3808700fd01c6347882f0f4620943c8800900e2029c049937680e320943eb8547072a0b6403186650ac201c2064c0630c5203240668103255209841334103801218a40648157019b03c4307893704b223cc6de89011c1e3382064c0f101ba123a063c58d1881026627580c6812b1a1c3a7409395d62e1c5a08bac810f2b745a08b7c80ff4ddc0d9406380c6024c03f80870cd2438441187df187a1a0c6158c43186a02042958e1104ed024e33f81b2810f025403182ad00fe029c0438f0917d200e2043c08700fe018c5b382ad012a024c639408796ce01fc0438062812719fc334864d092e02640d990e1104a182c0494099892e19a487088250fae1f9c2558c7d014e1ab43348f1918ba3064211903c812b018c156807f16ce19a43068095092e02648708825105a1f5c3f387f909560e5463e849d18b902665b3807f00c60ab404a8497010f19a487088250fae12ac1ca8086812b183433f864d18e606cc73c88eb01271df43eb84ab1c8e3ed2043c67f0d0620ea031c67f036619fc622808716ce025433f80ab0d0632446e5809306060cfc03140958cfe318c04c8b96810f021c33f8c8c810f19fc553867f0d063244564842b0d62061a03fc67f00f1011e0558979004f46147d140078dce001c341862d0ace249c31086dd067e01fc06f80270cc6011c3b48ec0808f14e44ff804680ff1a0c37386210dba0d8419f889d124e159c31681810819009e00386830dce188436e83610012009a02bc6ad2581009e280848709a2255c7f440118a0a021c4858df0800f009c003801100ae4d4c00486e7197a1e8410b80cc80af001c01385e280230c1c003c0270dce002c33f8765000e0cfc95584cb0d0a1b740088dd30d3e0034085802b842e0a02003c0070c521d9433f800b004e1b9c283913b0022374c6a8810b00561a7c14086290eca189c37e821704b6214c307811f13560bbc0818d988057009c665400790de009c1b08cca800b001400340278cca1b9c61c400980120abc015802700121994373803900ae182c2b08dc519a2101484f8267140d01c63b7868900e2216202bc0272352132a015c3510011009e01380090d062fac38c92a90daa1a1c02b40278012182c3288687217637ec0838b1e801300240e880090d0e1b9c01591a3072e0c1c013402b82fa025434383070012074c30786e706e20b540158c0300fe03ca04ac0090dce0cfc0e991bd24e6355403fc0df0f42374c32286470db611b403f40098dce0024257822900121b9c04a85ab115a002404a86e70b5608a409f868726a628b405380c91881025611486e70012025409f868726a60a740c9402b86c60da4929802b0021064e00e81ff170a044c93a40098452002457a80a705ca317487c80aa82db0e1c6e34095812a284209fd347027e183c05e413f827e0cfc9a3813b8276335209fc6e70d061682089cecf0bb9041e6c885e70d061b62082c6871d9e06ca07dc6870f1501b63f7806c800b00142c985911edd039e199914681a31ab440940cf87da0612065c115235d031e2788c3c8007000c7fc40b7875614ca056c84f03c1026e70185e480ef31e44d880ad1692198404d8c730dca19fc0c28c6d09e602dc5d684e90a9e30d43be926b1f6a313c60d813703fe056c5b9807715d6303c24382cd195637d205bcc6d1362026c6398c790dca19fc0c28a9300fa313c60d815b06a203ac24382cd1a1d02b604d8c7318f21b94636851f1c06303a04ec7dd1759026e63c809b1362313c63681851462056c8b88085013a121c166869f1d51027662789b102b631e45188c6d010a121c1668ecc813731e4845800b0601026643489c4812f04fc3e740958b562172006c33f001a21940c94089827a0bfa043c505079a09c4786407b87be0612039c11f131901be15d818480db35346cb85991b55018e33f8057860e00aa025c2e5009500ae01586830dce0ac4341867f0e420abc9a985e30ebd00ae373802b06e214a437082b9133500ae37386830562015c334867f0056018c034c001044e02aa031c67f0d06324403480631532176c5484069969e176c5a340638d0619fc6488c7f0bb6136c5898ae880570ac4037802b1922)) (q (ReplayFast.packedGroup 6 0x55a0aac6c30295042e12f860f017e044c46386eb0216055214bc1230155008e0118fe4852b1afc0c9815903e21fc40d942778fca413c2b381c903f209dc20385f9100e185c3bb81b681a70724432932d01a606da0bed06104ed039607780df01ca16720bbc01b02fa28a40bb427f860e09fa148c5c903550a1e0918d2a84ff02cc2f4821714163c82095cda907fa348a011cfeb0a123b92007c023001e0e9c2e2812b0d0217148548a0501e2031a007c4b50962003a095c681252a38dc2af864b02561ae4922809884fb09f413f85c500de1a048c9922701e211a406385bc84ff01bc13e86810b8a194c92286b90dca464c83485b90b7e4cd423482c3246909f66668a0a84f31f9413bc1c9207a07e2103c01b040e06ca0cdc4dd0a5e0ccc0cd406f999a01ba101c26d015506a60528fec8343080c0d0852b035106161f3818484e70f8c0c2427187de0612136c5d1030909ae2eb818484cf0fcc0c2426187f6061212ec3ff030909661e2818484af19745f04141870a050212ac6ad0fc1094e2dd818482ab4aac0aa41f7a07a07da128c50108c1004e3108683002509360ed851b0011091e0c283a9113e0c1c2914241814e015211fc5b11091034e30b80d2847b14b45eb401b80363232116c01b1389056600d81588457006c60840fd803603f207cc01b01f108a600d8c908447006c982421f80362b6210dc01b09a1086600d8da28427006c5c7421180363502107c01b13d9083600d89de83e7006c0f9420b80362e6a101c01b234d080600d894683f3006c63141f780362cfa0fac01b16d907c600d8bba83cf006c56941e18036307a0edc01b145d073e00d8ac08393006c64141c780362efa0dbc01b192906ae00d8c228353006c63341a18036321a0cbc01b1575064e00d8b96831b006c572418980362a320c0c01b156105f600d8a4282ef006c52841758036311204fc01b15f90066307856f126e097404f801880e747ec84180728123159c04880dd01da098c2484173813225dc1c7802e82db17a400a416789fa125201dc4a10ca6183c01d816682d315a404c416596c625ba0afc1850e9206dc30d4139a43a3f9c4a840d389361ddc862884702f61f9c0698596826704e4099415d87a6437a0abc6ab0a2a14b414f88350c6a1f9440a414b8cc220d20a4c0870541047e08f829b073a214c4874141896a0eda09fc5a50b5e026209dcfd51f9e142476f41359a3214246c340a18c2a1d3202dc0a100b504be0508dfe825b02842d6411581423452089c0a12345042e0508364820b02841e4410381421be207dc0a126c903a6050820e81cf02840fb40cd81421392065c0a10de10326050836a818f028492640bd814207e2058c0a12129029e050909e813b028435e40998142196203fcd65015501e63ba8165094612fa00dc01b11c601e201fc44708ca489200dc01b007e38142b0812f030a0b641ca800900fe1d8441687f901323a5461e401b807e38142b0812f030a0b641ca800900fe006c623407f89d64af451f4051a42e02aa01fc03f00a101de29b800880a31a1c4da8a0b0bd2140407d40179fc209046b640098012005a00ec0eb1a090026004801d13621c840288419030a31e429f807f169e2cdc958815b08fa01da03fcc6d189e0144004800b18f2061423e851f0cc213ec37491030c06095a03bc4871d950146607876b0011005e5d68017169100e62798184802f005c19989b105ca1f54627401d8d7e01da00bc0770013005c0048c77175a02ac01c809d003a065c5a4401d803a31e40c280510bb201fc5a4403998ee00740108039169207fc11e9376802f31dc0558c73062e073c9b18b48801331dc1148c7300122bac00e8c771692061400b82030bb24dda004cc77003a008401c8213042207fc309800918f2248c5a48029170e31b40d4845f0b8a133c27381e71869025e1968552803b025c03b801d0d7e2eb45a480ab031208da04bc0b1003a289c63b80bd014e08f404b40b182be31da03ec0a120b1007603e801d18ee02c4639401d80fa31dc5a480c7003a07fc19d40c79692289c04b8dc91c0a0ea40ff8b291869025e172807f012e30d203ec0c700fa01da063c185166e312450e89a324da04e43c1873f103a2a0a03ec1850016133c06380c913e625b4532815b0fee1cf40bb807d1495032606380c9136204e451340c98192253c29086ab255a180c0a840c9830a002c267817302b649ac3c1873f02ea01f44eb40c7830a002c2678b4f144626bc09c926d02b61e0c39f827302e902f605e80b1176902f605e858f0d0e178c05380b118ba032400d80c70d0e02f48c88adb026e142c2c7818507ae0f141818fe0818f00740ff80bd23224ddc05340bd818e02f421480ca817b028406585c70b8a1a0c3108cdb017a1ae4306860f124e1b7400e8c5108e208641a18319079102f606585c5017a171a065c0b1014e32249bb81ff003a183434380c90d0617a416540c98162323c063ca0d0ce21a2c073882e8143028433286630f3502ee1f8818481730fd40c240b38366052405540a587d20612050c663060d027e12c924b22b90256197914a8127212c5a7407fa6ee04b456d40458bce030a00dc093012a011400d8beb00f307fc082401b97d607fc00d40458d0e1584031860b24f6199404a8b67013e0114106883f022a16141c881ff072a) (ReplayFast.packedGroup 6 0x2ac0ea81e1017e0064128404b8036155c0598211036615dc40187850095018e07690f2809b003402640598d560252014c60d005101563018029032501461a6826f1015011e0d981f902ea2d9c5b4822c805f07e40e4822d09ba00bc0d9866104aa0022017c009008e1e0c3ed802f02ea06cc0e48c9b0459011e023802f02ea018c10c82130366076c028819d0325011e0d9805703260b9c0e48071005f084c10c81b30d6a180c01782bf008d00be2b0802f036a101c13c877a808f07c40fc81c90436013c10685528007000c374803b8226121a001c5df01d6002c34f86e90006054c2d8876b000e057c01d81531d3a010488181d100f2008c65981e3016a011c1478285051a07f2011c1a50046002201dc0eb0016000c3b5869f000e057c0a98e9d0076002402081a5006d010685682a480771dac2ef80eb0016000c34f800702be054c2d88481097e0e2c25181c32366024c856803b042d000e00185df01d6002c34f86e9096e01040eb90ad20ea06f40df82a500120154056876b24b1015601180b50b564962020c00b096212dc2ef80eb0d3e1ba488181d1008206b41458059240216c41c0812d000204c43c682eb02260c6c02a80931d520be47e1409392f2024c729813903be34ac73b816b1c590166374811300b102d610b81e3099a3c6a02cc00b096e177c34f80eb09621ba48818041035a0a2c833800700aa01640f180e480b30a2c2ef8979012601646828d6d1a5602d4264853f1ae902d6894811d181501660528d8b1c950106220862b00b2069c0038009076a14fc1c080b4800703ac005869f01ae037406f8003096e054c02082a48007002c34f86e90006037c06d80dd01ae01042ba400381be03ac005869f0d0202dc26592090006054c74e810500120bac0e08074800702dc005869f0e421a04265920901ea037c2ef80eb099e12c485a80fb0002000c05e831b013215ac02a81110375000e7ed81631fd63aa40f1845d0372132408c80ab044a000a05bc5df01d6002c34f8681016e12c40658d71015603ec000918504723e8c78d82d7042d032e005869f0bbe03ac05b84b101b6032c42981d3017a04c48f3813f0375032e06f80b701b6037406b80bd0082063a05ec00901be42d406d8541015a0e0c20b860d01d102de06f8153071642a203ac023006f04ec05c87b880630e8c1d58cf70c2a177c340809d184e1a7434d8075097600c401b812710a607ec096813f037633140944031806202f405380cb19c2373203ac615013a1a6c34e86e519ee01d45e281d880eb185461380b70bbe0504039807501ba03c485a80d080eb07b42ef8657069e01d40ec40e5815625b4071c2a91e3503462478128816b008c056c7b9014a3f7c77085091fb100fe01f848680b7016c13881851ae1016e0d48d76801b06cc006805a81473bdc81c8509206102466cd85091b41022e12e8d6c80e305d44e3822c80b707c40db81db06b208b202bc0130c1600a2028c56102e63cb433b40458b120d6c10a40298366015c02d817b008a05d4004802900a206dc0d781c9242e382c383405783e206cc028805706660b945ca81ae80af00a40db4045836601140a68050808b004c01480e30012014402b86b5043e06dc0d983a900e2016c0e4804502f6062c29681211f6a02d43bd850f0891015e009802901c601c42b08057075201140e680910081015e038822b0052016c0bd8009034206cc35686610d6e3a2402b40878a320782040c661036501c688180290dd5004e068800d0366006c02882090026002408986e70a7e068410b8a0b0bd23cf2009c0510366006c30380ab242e061c00990d50456014400d86070cba0a4412b80088027004c114405b80e200a4071809d010203bc02d808b00120d9c1b6832302fe19542fc862308ea08bc0d0895a81031054231846b06ce0c8c0cf865710f21bfc298816680e300a4071804100b7098c19383250caa4dea020c1d11b6100a6004802900c6003404082010422086404e80410d9e1b4495488f904ca3d04043404186a215840208c9706460c841318265014607342c580f300e202d402d404185d60104051c3a5075a3512020c2eb05da01042b081cd21fe123a040c0ad01a2028c040800d0bce07ba056c02900c621aa051c00d0146101c0148b6701ca0c8c05686cf013902b635680ac81cb07240148cf516ce1ab441b87eb02f641c40fc40d1801a0132056c8f9003606cc1118eb2814700a45b386ad19ea05f2043c02900c60204006826504c6028c2fa85f70dc60d1c18c8099025e02b420b837b01ca021c1ad86ff10f20b642f18d98815b104407990ff016a053c0d64087a14a03346004029805202069b78683100e18846348407001a002435682111d3e02045a78515106e1fac0fb4081801a084400d800900a2072410490dd01a10146006809e8053003404f81b3001a00a400d8045043200240d986610392034486a8050805308a40048607005214540e440298aae19843568835010207e2006c10b005209a40cc860f10ca052412f808726a602b42f192531186003418180011f2a380415381e922b2420c6bb410b801206dc3558029003619740aa810b04be39341928655065635f40e482130c2e07920aac1c9036614540db817b0d5600a4085821302ae4b1430b815482af00a40858213036e05ec00d865d0656))) (q (q (ReplayFast.packedGroup 6 0x1e006800b000e008c321869f000a1ba403583708047003400480070006002c34f8005004614fc01481531d3a0f641eb80ef0066064403a4029801a001c00186e90bca327c2434023801a002c00380030d3e001464c8a1902a5001e0758005003e02a400382a4803f001450c4007a15a00160e8800d0016008c0758699005e00a4374836103a623c400281010dbe001c64c908901863662002c00d004600bc47881d300161a640148005003e192c0b4800d0ca61cb4718401f801a0014004853f01d600bc01486e91d3a00ac00f81130dd900ae006800b00461a640178029034a12fc1c586530cae4a5c02e9220803f007c015802d006e09840488d1e806f40542848eec805b045c1338134805700ac08b82671b1900ae6d0826120350016004853f00460da4075802f0052001474e92eb07ae03dc1c581a5003e080c0c1807e803f04ac65080b90145001600680090dd200ec006802306c203ac01780290dd214fc01681832206007c0248203000a17b40e2860f0bde085c1928393034a069c0304005800a01b405c80a52025007e0068023005e002c01b802901d623c41b48699003e05140a384b3034a039c194802b077a0ad40538044803f00a425f9297001a008c01781d306d203ac19481ad1bbe031400f8231050100de3b5800c8047003401b8029005e1ba4351864f097e237c8af80090a7e008a01bc00d005e1e5497580290dd21a8c32784bf175237cc46f84870e6a10cc8368009034a04ec3dc826104e63f82017c00d0dd2000c017809b090d00be006800b01d61a7c001802902a6488c1eb80090716008e0a98e9d034a00dc011402d805a36346d0816f1b2900b601680b9014a4042016d01b04e64092014c00d02a2182c00686e902260034017800b005a1a6401484b709624d0c833860f0ace431c04c864b05de3a741c0921d063e1802017c109001a002c0168699096200a40738047007200bc0268583009501360068039005e002c0168699096200a407380470482012e3b180aa808f0da4016403986c200b2017c00d001600b434c84b100524424075872101ce00bc68981851a8e35fc17c8d0e805f342c6538d42802f005c6b6402d801a00a43ca910901d600b4084801780b6005c7f0402d9aee35b413e805a8053003400184ee801f00a40078b67005e00b409180390406011c621402d801a171446f802c808f04f40448178805f00342e2904b001e13ea016cb3d161e066c5af400f801a00a42e288df040600b434086a30d7209ac0078951176a2d5411b8c8e801f003400785c0805b003446f8c93176e066c62f4029801a2d3c5d885c511be321462b82e50666056c0ae8245083d004e0098b511379004e29b8012803735a478a82431f35006602d8fe0802f045c7ed40158002005c19e8cc500b5004e29689a4801b00541168047002600642b08cf900361afc006830b211a082c1a580ab024635a200dc0130032011c00d802910e24dfc2e78064805300bc0d5401b883200a200cc01b003100a601781b68037002400d8603043200a40db8013008e041c0d140298026011c00d82190752027c16c81ff0ac206cc35a86030d5a07e4028805503b600a443386170bf2101c75e87e921aa07cc17b4029908e1d2c099822c8037006c04381b3003607e401780290a6e06da014c49b0d5a19840a5904f005e305c0148867036d00a620380d90025006e04f801b0052004c023804d0eaa00b402585c5034500b60d98661008e07e424d824d00260ea430880150b46083c23982db03fe094c13d802d049e1124203936f1aba06da025c0130c22169c2f3804a809b1ab4014824d077606ca00dc01b009a064c0db824d0026011c01781b314f607fc847877b03f208b43c385f2809b006c0db802f0366064c35682e70026011c8718bd9117d006e00d819303f202044fd401b8d7e00540098047049a146400d818d03ce065c07e81810cea14dc53d90e905ce07fc75b401b832614641268013008e06cc03b81ff14f60782009c057002a013403181930026078400982130036197400c80590a320022009c08d036609fc049801308de018a009c01300ae00540e38295002600540fa82e700ae071c5d5801b039e082411682f10ef61e1c2db40938026064a03bd08f0ef6413c173832f172a062433a807721d1023613f808d0126018c0ed8009116a07e2049c08d00ae00540ac408d80ae0054006819280c706dc02bc0570452018c02b802f0bc24d4c13f86150b4e14044ab902c80af05b4017401983e2005602b802f022a006400a808d0bd1015e0fc81b700ae00240e48515009e08f202bc05703250196280931480af019400c8057049a07e4069800880cb015c1268019036e02ac0d9809f0d56019490b86030ef609dc00440798a7e3faa038cd731fa609cc7ee4019803201e430982290bce080c168804b00e101e600c85e7107e08a410185e70032441c1eb804b0452080c2f38071890e086c813806384b207e2025c247008d00669a985e3003200bc08a8211009606cc114801b005e04541088186809708a400d85570166085c02380f902ee3cc409b8b64803306dc00c824d0d5608a49a985e3009606cc00d855703f20724055852f03aa081c6df81e10c06169c12c8f311fc240bc03980c900c648e412440198d5608a49a9804b0366006c02382010392) (ReplayFast.packedGroup 5 0x103c1f580371f62451440040078a5201a47ee8be3000e0b0461b40078066001a034c0f700d101ae03280632212022c7ee406580ca02ec12e8d6a80cb3f4c05c8d7280c7019c0528d728087018c6b680431f99018e03d80cf1ad500c608e8062802b09740338d6c8007000c00a400d80620032031c00302c9018600186ee80bb000c0b8405b810a003202cc0030f79015e001861880ab000c3594051800632b2026c0030d89012e110800c808f1a14006404580063312020c61f001900f60018a028077000c3b94039800625fa01bc003263900ce845800c805f412c006402d8d520032015c681001900a6001834a804f177c006402380060b6a00fc6a50019005e34d800c802701cc10b400980123fa4009802b001a00247f4801f20960884055801701d635c402180cf1fa23f6c1c085b1000209d4886805f00620ed2009cfdb019e01ec6b880531fa1002627d8003001a009c01580230012054c0ee801280470034001802700563f6c25380231c9e133c00f80290d36014c6b8803d24d207641bf8199005e09644db897b005a3b9408d81430e5648540198ea9036243b42bc80968067000c6dc81d8805f000c0ec819906fe49a4727803d094e007c4d2802d1dca046c0a1872b0e6205846dc8ea8805b06642538cb91976007c14581a714263aa46fe80f5013a0464301814306221cbc28f8717015d00a6014800c804f0034013802991be004c0044027801a000c01384b10d02177c02980ab048235c478d8243195a3e8a013c00d003e25b400480130dca237c30f80ab004e054c8b680e2804f0034372868109020a2436d86dd07a214d2009c01f002601e2011c00d003e00a401188df1fda13ec25b802b1d3a3f4434082610d4635c435c91fb222a110c0419209132e264c4c8852f1fd5008e006800300521a6c0118fd122be02ac0168c2d005e0f6407880df05260b7c013402f801a007c2ef801700fa1d4a016c00d015600a48af8695096600ac2ef85b102062caa015c00d003e488c64c863a80533f6c014802322be054a011cb0700461022014d15f00b5008e00686950af6033200fc0eb052e35c200bc00302e2222a007c0030246003c6bb400b80060c02003c25918c900160ec8003801a000c27d800a8007003400b80070016000c34f8699096200144408041018e4ada00bc00d0652005c8e6800d0016001c25880030d32005c070869f00a603b4119801e802f0034001800b000e014c34f8699096223c40738017003f0a043b780a70439005e001800513b5000e00f800d0016001c029801700061a5425880ab09de039c2f285810162212200bc00d000e1e5402d9109002d)) (q (ReplayFast.packedGroup 4 0x8430a80170476000c12d8ffa804f0004014802301fe089c01d4025804a02ac1138c1c804b047409280aa803f085c266805d1e1900562af80271339004e24389790011003629d8024800f001c01180150026001c0069083011e007c016864d01821792009c013002b00ac00f8007009a01140068009006e019485a8014801b013402c4007801a014c0068007005e121c0048067017647ec7e68e9d0106302c0278c14805f00348fd80070066014c021802f00ce00fc837800880873a74209403fa3f6019c03d80091faa3e7408784c3091e018423180d4805f003402980071f9a02ec99d8008801b0034009c01300d60022009c00725d6121c2698043075201bc2f28fe1019e35da006c007006600ac025802f003e1ae4055805700121cd4243803f20da010c006801280af00bc0258065002a003411f4013887a0a6c0098d6d05063e7a009c0cf1aea356c2618060801b096c02f83b5001a085a003c0070056012c00f86b900d2004c00487f5007e01c402b80aa801b003488640579f6221b40ca40138056007c35c802f009602ac00980631f6216c47ee40139f4a47ec0098f1d0536081402b4069800e00ac00f804d008a002401b8059821a420c8fd8058806f018c31f8064800f00cc003853f1fdd001e01981cb04063fc400380ab0066) (q (ReplayFast.packedGroup 3 0x56c62b400d842e007c50a8286800f185405f811e800702ac001848700260024091811d1816056c00e4003800a001c00080ab09f6005400680a10c2a02fc8818011088e005c0014011800202ac002800709f600540068615266a015467081eb095900360118217003e003409180eb1a55003e003801701d6003a000c0eb0022121c00480250002011c1608857109e0124055801b006200f2008c05b015603ac00380110226012400b823b00060cf4125804d2451004600280eb000e00a4010823510ae08cc4278231118e0374078801b006a123c914803b0072054c13680110882006400b809c8043001c013807d017e) (ReplayFast.packedGroup 1 0x161c840558003000203ac0028041001e26e2002c05100aa00240018005001a001c4bc81231a0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29287 : (runProg 6 (evenMask 217) (s29287,get4 s29287 0) p29287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h112 h117 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,Z7780,(R u1 Z4 1)⟩,⟨Z873,(R (R Z4988 u56 56) u120 120),Z873,Z873⟩,⟨Z1837,(R Z5709 u109 109),Z1837,Z1837⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6999 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z163,(R (R Z4142 u84 84) u100 100),Z163,Z163⟩,⟨Z1103,(R Z5156 u84 84),Z1103,Z1103⟩,⟨Z2052,(R Z5846 u112 112),Z2052,Z2052⟩,⟨(R u121 Z3046 121),Z7216,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4578 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5312,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z6752,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3333,Z7496,Z3333,Z3333⟩⟩,⟨⟨Z611,(R (R Z4838 u76 76) u100 100),Z611,Z611⟩,⟨(R u65 Z1689 65),(R (R Z5552 u107 107) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6852,Z2602,Z2602⟩,⟨Z3568,Z7624,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3854,Z7815,(R u65 Z23 65)⟩,⟨Z917,(R (R (R Z5026 u56 56) u107 107) u120 120),Z917,Z917⟩,⟨Z1928,(R (R Z5751 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u117 Z2862 117),Z7046,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5181 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z6031,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3118,Z7244,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5366 u90 90) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),Z6775,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3384,(R Z7529 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z677 u30 30),(R Z4866 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1735,(R Z5599 u107 107),Z1735,Z1735⟩,⟨Z2640,Z6875,Z2640,Z2640⟩,⟨Z3618,(R Z7691 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R (R Z5070 u56 56) u84 84) u120 120),Z980,Z980⟩,⟨Z1969,(R (R Z5776 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u57 Z2947 57),Z7112,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R Z4291 u90 90),Z294,Z294⟩,⟨(R u71 Z1172 71),Z5245,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u110 110),Z6577,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3231,Z7275,Z3231,Z3231⟩⟩,⟨⟨Z461,(R (R Z4700 u56 56) u120 120),Z461,Z461⟩,⟨Z1588,(R (R Z5389 u90 90) u107 107),Z1588,Z1588⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6810,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3441,Z7572,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1770,(R Z5653 u100 100),Z1770,Z1770⟩,⟨Z2664,Z6895,Z2664,Z2664⟩,⟨Z3663,(R Z7735 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4014 u76 76) u107 107),Z87,Z87⟩,⟨(R u117 Z1062 117),(R (R Z5115 u84 84) u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1997 7),(R Z5810 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7156,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4501 u56 56) u100 100) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5280 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2251,Z6729,Z2251,Z2251⟩,⟨(R Z3261 u125 125),(R Z7355 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z515,(R (R Z4775 u76 76) u107 107),Z515,Z515⟩,⟨(R u80 Z1638 80),(R Z5509 u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6834,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3517,(R Z7596 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z811,(R Z4925 u100 100),Z811,Z811⟩,⟨Z1821,(R (R Z5679 u100 100) u107 107),Z1821,Z1821⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6949 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3718,(R Z7752 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3795,Z7787,(R u1 Z10 1)⟩,⟨Z882,(R (R (R Z4999 u56 56) u100 100) u120 120),Z882,Z882⟩,⟨Z1893,(R (R Z5718 u107 107) u112 112),Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z7017,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4151 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1112,(R (R Z5160 u84 84) u107 107),Z1112,Z1112⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z5854 u56 56) u120 120),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R Z3092 u64 64),Z7222,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4592 u107 107) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2310,Z6756,Z2310,Z2310⟩,⟨Z3351,Z7505,Z3351,Z3351⟩⟩,⟨⟨Z625,(R (R Z4843 u76 76) u100 100),Z625,Z625⟩,⟨(R u65 Z1698 65),(R Z5565 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z6858,Z2610,Z2610⟩,⟨Z3574,(R Z7633 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,Z7826,(R u65 Z27 65)⟩,⟨(R u27 Z932 27),(R Z5036 u112 112),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1940,(R Z5756 u107 107),Z1940,Z1940⟩,⟨(R u117 Z2866 117),Z7082,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z263,(R Z4223 u109 109),Z263,Z263⟩,⟨(R u7 Z1143 7),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6202,Z2151,Z2151⟩,⟨Z3123,(R Z7252 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z422 65),(R Z4654 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1499 u125 125),(R (R Z5373 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,Z6795,Z2401,Z2401⟩,⟨Z3390,Z7541,Z3390,Z3390⟩⟩,⟨⟨Z683,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z683,Z683⟩,⟨Z1755,Z5616,Z1755,Z1755⟩,⟨Z2645,Z6881,Z2645,Z2645⟩,⟨Z3632,(R Z7695 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R (R (R Z5079 u84 84) u90 90) u107 107),Z989,Z989⟩,⟨(R Z1975 u110 110),(R (R (R Z5789 u107 107) u109 109) u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2952 121),Z7124,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4380,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,(R (R Z5251 u100 100) u112 112),Z1193,Z1193⟩,⟨Z2207,Z6683,Z2207,Z2207⟩,⟨(R Z3235 u64 64),Z7283,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4727 u56 56) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1600 u91 91),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6814,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3449,Z7583,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4905 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R Z5657 u100 100),Z1787,Z1787⟩,⟨Z2669,Z6899,Z2669,Z2669⟩,⟨Z3672,(R Z7739 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1076,Z1076⟩,⟨(R u71 Z2013 71),(R (R Z5817 u109 109) u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z7165,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),Z4515,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5287 u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2255,Z6736,Z2255,Z2255⟩,⟨(R u126 Z3303 126),Z7364,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u80 Z1649 80),Z5516,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2547 121),(R Z6839 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z7607,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),Z4931,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R (R Z5686 u100 100) u109 109),Z1825,Z1825⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6964,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3737,(R Z7759 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,Z7800,(R u1 Z15 1)⟩,⟨Z897,Z5006,Z897,Z897⟩,⟨(R u117 Z1900 117),(R Z5730 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z2815 126),Z7022,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4163 u84 84) u112 112),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1121,(R (R Z5167 u84 84) u109 109),Z1121,Z1121⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5866 u56 56) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3103,(R Z7228 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4600 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1464,(R Z5351 u90 90),Z1464,Z1464⟩,⟨Z2320,Z6760,Z2320,Z2320⟩,⟨Z3359,Z7518,Z3359,Z3359⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4850 u76 76) u107 107),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1704 65),(R (R Z5574 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6864,Z2619,Z2619⟩,⟨Z3591,(R Z7647 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z7835,(R u65 Z31 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5059 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1951,(R (R Z5761 u109 109) u112 112),Z1951,Z1951⟩,⟨(R u57 Z2938 57),Z7090,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z270,(R (R Z4244 u56 56) u120 120),Z270,Z270⟩,⟨(R u7 Z1149 7),(R Z5206 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,(R Z6410 u28 28),Z2164,Z2164⟩,⟨(R u62 Z3181 62),Z7258,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4666 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1559 27),(R Z5377 u90 90),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2408,Z6801,Z2408,Z2408⟩,⟨Z3422,Z7550,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1759 u100 100),(R (R (R Z5635 u56 56) u112 112) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2649,Z6887,Z2649,Z2649⟩,⟨Z3642,Z7707,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3903 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R Z5086 u84 84) u90 90),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R (R Z5794 u107 107) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7133 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4411 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u56 56),(R (R Z5265 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2243,Z6718,Z2243,Z2243⟩,⟨Z3247,Z7288,Z3247,Z3247⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4748 u56 56) u76 76) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1605 u91 91),(R (R Z5401 u90 90) u112 112),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6818,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3489,(R Z7588 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z787 80),(R Z4910 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1803,(R Z5666 u100 100),Z1803,Z1803⟩,⟨Z2676,Z6905,Z2676,Z2676⟩,⟨Z3691,(R Z7743 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4040 u56 56) u76 76) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5140 u84 84) u109 109),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5823 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7202,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4528 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5295 u56 56) u112 112) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,Z6741,Z2259,Z2259⟩,⟨Z3319,Z7377,Z3319,Z3319⟩⟩,⟨⟨Z561,(R (R Z4814 u76 76) u100 100),Z561,Z561⟩,⟨(R Z1654 u94 94),(R (R (R Z5529 u56 56) u100 100) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2560,(R Z6843 u28 28),Z2560,Z2560⟩,⟨Z3533,Z7614,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z847 65),(R Z4942 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R (R Z5691 u100 100) u112 112),Z1829,Z1829⟩,⟨(R u117 Z2755 117),(R Z6982 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3756,(R Z7764 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,Z7808,(R u65 Z19 65)⟩,⟨(R Z913 u84 84),Z5015,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R (R Z5740 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R Z2848 u53 53) u56 56),Z7032,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5173 u84 84) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2091 57),(R Z5989 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3107,(R Z7238 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z389 1),(R Z4614 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1484,Z1484⟩,⟨(R u62 Z2356 62),Z6771,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,(R Z7525 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z652,(R (R Z4859 u76 76) u107 107),Z652,Z652⟩,⟨Z1723,(R (R Z5585 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2632,Z6868,Z2632,Z2632⟩,⟨Z3613,Z7673,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7846,Z35⟩,⟨Z973,(R (R Z5064 u84 84) u107 107),Z973,Z973⟩,⟨Z1957,(R Z5768 u112 112),Z1957,Z1957⟩,⟨(R u57 Z2942 57),Z7101,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z290,(R Z4275 u90 90),Z290,Z290⟩,⟨(R u71 Z1165 71),(R Z5228 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2183 u110 110),(R Z6549 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3201 126),Z7267,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z452,(R (R Z4683 u56 56) u120 120),Z452,Z452⟩,⟨Z1577,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1577,Z1577⟩,⟨Z2415,Z6806,Z2415,Z2415⟩,⟨Z3430,Z7559,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4886 u56 56) u76 76) u112 112) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,Z5646,Z1763,Z1763⟩,⟨Z2660,(R Z6891 u28 28),Z2660,Z2660⟩,⟨Z3649,Z7723,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3988 u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1053 117),(R Z5105 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1992 7),(R (R Z5800 u107 107) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7141,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4478 u100 100) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R Z5269 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2247,Z6722,Z2247,Z2247⟩,⟨Z3257,Z7326,Z3257,Z3257⟩⟩,⟨⟨Z500,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z500,Z500⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5407 u90 90),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z6825,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3501,(R Z7592 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R Z4914 u84 84) u112 112),(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R u80 (R Z807 u76 76) 80) u112 112)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5673 u100 100) u107 107) u112 112),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2686,Z6912,Z2686,Z2686⟩,⟨Z3710,(R Z7748 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z159,(R Z4092 u109 109),Z159,Z159⟩,⟨(R Z1097 u30 30),(R (R Z5148 u84 84) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2031,(R (R (R Z5836 u56 56) u109 109) u120 120),Z2031,Z2031⟩,⟨(R u57 Z3032 57),Z7208,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4543 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u27 Z1358 27),Z5302,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6746,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3324,Z7490,Z3324,Z3324⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4826 u76 76) u100 100),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1672 1),(R (R Z5539 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2586,(R Z6847 u28 28),Z2586,Z2586⟩,⟨Z3550,Z7619,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R Z5697 u100 100),Z1833,Z1833⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6993 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3762,Z7770,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,Z7782,(R u1 Z5 1)⟩,⟨Z875,Z4990,Z875,Z875⟩,⟨Z1838,(R Z5710 u112 112),Z1838,Z1838⟩,⟨Z2772,Z7003,Z2772,Z2772⟩⟩,⟨⟨Z164,(R Z4146 u84 84),Z164,Z164⟩,⟨Z1105,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1105,Z1105⟩,⟨(R Z2053 u56 56),(R (R (R Z5850 u56 56) u112 112) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3055 121),(R Z7217 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4579 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5327 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6753,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3337,Z7497,Z3337,Z3337⟩⟩,⟨⟨Z615,(R (R (R Z4840 u76 76) u100 100) u107 107),Z615,Z615⟩,⟨(R u65 Z1692 65),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6854,Z2605,Z2605⟩,⟨Z3569,Z7625,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3858,Z7823,(R u65 Z24 65)⟩,⟨(R u27 Z919 27),(R (R Z5029 u109 109) u112 112),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1930,Z5752,Z1930,Z1930⟩,⟨(R u117 Z2863 117),Z7047,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4211,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5182 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6146,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3119,(R Z7248 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5367 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),Z6777,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3385,Z7532,Z3385,Z3385⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4868 u76 76) u107 107) u109 109),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1743,Z5603,Z1743,Z1743⟩,⟨Z2642,Z6876,Z2642,Z2642⟩,⟨Z3619,(R Z7692 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5071 u84 84),Z982,Z982⟩,⟨(R Z1971 u110 110),(R (R Z5780 u56 56) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2948 57),Z7114,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z295,(R Z4294 u90 90),Z295,Z295⟩,⟨(R u71 Z1174 71),Z5246,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z6578,Z2194,Z2194⟩,⟨(R Z3232 u64 64),Z7276,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z462,(R (R Z4722 u56 56) u120 120),Z462,Z462⟩,⟨Z1589,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1589,Z1589⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z6811,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3443,(R Z7578 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4897 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1771,(R (R Z5654 u100 100) u107 107),Z1771,Z1771⟩,⟨Z2665,Z6896,Z2665,Z2665⟩,⟨Z3665,(R Z7736 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4019 u76 76) u109 109),Z88,Z88⟩,⟨(R u117 Z1064 117),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2007 71),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7158,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1235,Z1235⟩,⟨Z2252,Z6731,Z2252,Z2252⟩,⟨(R Z3263 u125 125),(R Z7356 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4777 u76 76) u112 112),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u80 Z1640 80),Z5510,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2541 121),Z6835,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z7598,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z4927,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R (R (R Z5680 u100 100) u109 109) u112 112),Z1822,Z1822⟩,⟨(R (R Z2714 u84 84) u120 120),Z6953,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3722,(R Z7753 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,Z7791,(R u1 Z11 1)⟩,⟨Z884,Z5002,Z884,Z884⟩,⟨(R Z1894 u53 53),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7018,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4154 u84 84) u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1114,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1114,Z1114⟩,⟨(R (R Z2079 u100 100) u120 120),Z5856,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7223,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4594 u107 107) u112 112),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5341 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2316,Z6757,Z2316,Z2316⟩,⟨Z3352,Z7508,Z3352,Z3352⟩⟩,⟨⟨Z628,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z628,Z628⟩,⟨(R u65 Z1700 65),(R Z5566 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6859,Z2611,Z2611⟩,⟨Z3575,Z7636,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,Z7827,(R u65 Z28 65)⟩,⟨Z940,(R (R (R Z5039 u56 56) u112 112) u120 120),Z940,Z940⟩,⟨Z1945,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1945,Z1945⟩,⟨Z2868,Z7084,Z2868,Z2868⟩⟩,⟨⟨Z267,(R Z4227 u112 112),Z267,Z267⟩,⟨(R u7 Z1145 7),(R Z5197 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,Z6215,Z2157,Z2157⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7253 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R (R Z5374 u90 90) u109 109),Z1553,Z1553⟩,⟨Z2402,(R Z6796 u28 28),Z2402,Z2402⟩,⟨Z3412,Z7546,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4874 u76 76) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1756,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1756,Z1756⟩,⟨Z2646,Z6883,Z2646,Z2646⟩,⟨Z3633,Z7698,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z992 u28 28),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1976 u110 110),(R (R Z5790 u107 107) u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2953 121),(R Z7130 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4383,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1203,Z1203⟩,⟨Z2210,Z6713,Z2210,Z2210⟩,⟨Z3242,Z7284,Z3242,Z3242⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4733 u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1601 u91 91),(R (R Z5396 u90 90) u109 109),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2459,Z6815,Z2459,Z2459⟩,⟨Z3452,Z7584,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z748 71),(R Z4907 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1788,Z1788⟩,⟨Z2670,Z6900,Z2670,Z2670⟩,⟨Z3677,(R Z7740 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R (R Z5818 u109 109) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z7168,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4520 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z6737,Z2256,Z2256⟩,⟨(R (R Z3315 u112 112) u120 120),Z7371,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨Z548,(R (R (R Z4792 u76 76) u90 90) u112 112),Z548,Z548⟩,⟨Z1650,(R (R Z5518 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R Z6840 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,Z7608,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4934 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,(R (R Z5687 u100 100) u112 112),Z1826,Z1826⟩,⟨(R u117 Z2746 117),Z6965,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3739,(R Z7760 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,Z7801,(R u1 Z16 1)⟩,⟨Z909,(R (R Z5009 u56 56) u120 120),Z909,Z909⟩,⟨(R u117 Z1903 117),(R Z5732 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z2816 126),Z7023,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4167 u84 84),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1123 u94 94),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R (R Z5867 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3104,Z7231,Z3104,Z3104⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4602 u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1469 u30 30),(R (R Z5352 u90 90) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2321,Z6762,Z2321,Z2321⟩,⟨Z3372,Z7520,Z3372,Z3372⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4852 u76 76) u112 112),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1706,(R (R Z5578 u56 56) u120 120),Z1706,Z1706⟩,⟨Z2620,Z6865,Z2620,Z2620⟩,⟨Z3593,(R Z7649 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z7838,(R u65 Z32 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5060 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1953,(R Z5762 u109 109),Z1953,Z1953⟩,⟨(R u57 Z2939 57),Z7096,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,(R Z4259 u90 90),Z287,Z287⟩,⟨(R u71 Z1158 71),(R Z5207 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,(R Z6545 u28 28),Z2166,Z2166⟩,⟨(R u62 Z3182 62),Z7259,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4670 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1560 27),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2411,Z6802,Z2411,Z2411⟩,⟨Z3424,Z7552,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4882 u76 76) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u100 100),(R Z5637 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2655,Z6888,Z2655,Z2655⟩,⟨Z3644,Z7713,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1046 u53 53),(R (R Z5087 u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1986 7),(R (R Z5796 u107 107) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7134 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4412 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1208 u56 56),Z5266,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2244,Z6719,Z2244,Z2244⟩,⟨Z3254,Z7313,Z3254,Z3254⟩⟩,⟨⟨Z493,(R (R Z4751 u76 76) u84 84),Z493,Z493⟩,⟨Z1606,(R (R Z5402 u90 90) u112 112),Z1606,Z1606⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6819 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3491,(R Z7589 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u80 Z798 80),(R Z4911 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5667 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2680,Z6906,Z2680,Z2680⟩,⟨Z3696,(R Z7744 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R Z5141 u84 84) u112 112),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),Z7203,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4532,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5297 u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2260,Z6742,Z2260,Z2260⟩,⟨Z3320,Z7383,Z3320,Z3320⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4819 u76 76) u112 112),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1659,(R Z5531 u100 100),Z1659,Z1659⟩,⟨Z2567,(R Z6844 u28 28),Z2567,Z2567⟩,⟨Z3545,Z7615,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4944 u90 90) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R (R Z5692 u100 100) u112 112),Z1830,Z1830⟩,⟨(R u117 Z2757 117),Z6985,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3757,(R Z7765 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z7809,(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5018 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1925,Z5742,Z1925,Z1925⟩,⟨(R (R Z2849 u53 53) u56 56),Z7040,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5990 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3114,Z7241,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z392 1),(R Z4620 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R (R Z5361 u90 90) u100 100),Z1485,Z1485⟩,⟨(R u62 Z2358 62),Z6772,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3378,(R Z7526 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z657,(R (R Z4861 u76 76) u112 112),Z657,Z657⟩,⟨Z1724,Z5586,Z1724,Z1724⟩,⟨Z2633,Z6869,Z2633,Z2633⟩,⟨Z3614,(R Z7688 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,Z7848,(R u1 Z36 1)⟩,⟨Z974,(R (R Z5065 u84 84) u109 109),Z974,Z974⟩,⟨Z1962,(R Z5769 u112 112),Z1962,Z1962⟩,⟨(R u57 Z2943 57),Z7102,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z291,(R (R Z4279 u90 90) u107 107),Z291,Z291⟩,⟨(R u71 Z1167 71),Z5233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u110 110),(R Z6551 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3204 126),Z7272,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z453,(R (R Z4684 u56 56) u120 120),Z453,Z453⟩,⟨Z1581,(R (R Z5385 u90 90) u107 107),Z1581,Z1581⟩,⟨Z2423,Z6807,Z2423,Z2423⟩,⟨Z3433,Z7561,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4887 u76 76) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u100 100),(R (R Z5650 u56 56) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2661,Z6892,Z2661,Z2661⟩,⟨Z3651,Z7727,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3996 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1054,(R (R Z5107 u84 84) u109 109),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R Z5802 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7147,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4486 u100 100) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5270 u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2248,Z6724,Z2248,Z2248⟩,⟨(R Z3258 u125 125),Z7346,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4766 u76 76) u84 84),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2521 57),(R Z6829 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3505,(R Z7593 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R u80 Z808 80) u112 112),(R Z4915 u84 84),(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨(R Z1817 u107 107),(R (R Z5675 u100 100) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2689 u56 56),Z6919,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3713,(R Z7749 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,Z4100,Z160,Z160⟩,⟨(R Z1098 u30 30),(R (R Z5150 u84 84) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2032,(R Z5838 u112 112),Z2032,Z2032⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7209,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4559 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u27 Z1363 27) u28 28),(R (R Z5304 u56 56) u120 120),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z6748,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3325,(R Z7491 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z599,(R Z4833 u76 76),Z599,Z599⟩,⟨(R u1 Z1675 1),Z5541,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2589,Z6849,Z2589,Z2589⟩,⟨Z3563,Z7620,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),Z4966,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1834,Z1834⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6995 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3763,Z7776,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,Z7784,(R u1 Z6 1)⟩,⟨Z877,(R Z4991 u100 100),Z877,Z877⟩,⟨Z1839,Z5711,Z1839,Z1839⟩,⟨(R u62 Z2789 62),Z7010,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z165,(R Z4147 u84 84),Z165,Z165⟩,⟨Z1106,(R (R (R Z5158 u84 84) u107 107) u112 112),Z1106,Z1106⟩,⟨(R Z2055 u56 56),(R (R (R Z5851 u56 56) u112 112) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7220,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4587,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5329 u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2297,(R Z6754 u28 28),Z2297,Z2297⟩,⟨Z3339,Z7499,Z3339,Z3339⟩⟩,⟨⟨Z620,(R (R (R Z4841 u76 76) u100 100) u109 109),Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z5560 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z6856,Z2607,Z2607⟩,⟨Z3570,Z7626,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,Z7824,(R u65 Z25 65)⟩,⟨(R u27 Z922 27),(R Z5030 u109 109),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1931,(R (R Z5754 u107 107) u112 112),Z1931,Z1931⟩,⟨(R u117 Z2864 117),Z7048,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4215,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6149,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3120,(R Z7250 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z418 65),(R Z4647 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5368 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),Z6793,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,Z7533,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1744,Z5607,Z1744,Z1744⟩,⟨Z2643,Z6878,Z2643,Z2643⟩,⟨Z3620,(R Z7693 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R Z5072 u84 84),Z983,Z983⟩,⟨(R Z1972 u110 110),(R (R Z5786 u56 56) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2949 121),(R Z7118 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,(R (R (R Z4303 u56 56) u90 90) u120 120),Z296,Z296⟩,⟨(R u71 Z1175 71),(R Z5248 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z6579,Z2196,Z2196⟩,⟨(R Z3233 u64 64),Z7278,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z473,(R (R Z4723 u56 56) u120 120),Z473,Z473⟩,⟨Z1594,(R (R Z5391 u90 90) u109 109),Z1594,Z1594⟩,⟨(R (R Z2451 u109 109) u112 112),Z6812,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3446,Z7581,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R (R Z5655 u100 100) u109 109),Z1773,Z1773⟩,⟨Z2666,Z6897,Z2666,Z2666⟩,⟨Z3666,(R Z7737 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4020 u76 76) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5126 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2010 71),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7162,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5283 u107 107),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2253,Z6734,Z2253,Z2253⟩,⟨(R u126 Z3291 126),(R Z7357 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4781 u56 56) u76 76) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1641,Z5511,Z1641,Z1641⟩,⟨(R u121 Z2542 121),Z6836,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,Z7599,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R Z4929 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,(R (R Z5681 u100 100) u109 109),Z1823,Z1823⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6955,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3733,(R Z7754 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3818,Z7798,(R u1 Z13 1)⟩,⟨Z885,(R Z5003 u107 107),Z885,Z885⟩,⟨(R Z1895 u53 53),(R (R Z5725 u109 109) u112 112),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7019,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4159 u84 84) u109 109),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1115,(R (R Z5163 u84 84) u107 107),Z1115,Z1115⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5860 u56 56) u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7225,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4596 u107 107) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,(R (R Z5344 u90 90) u109 109),Z1447,Z1447⟩,⟨Z2318,Z6758,Z2318,Z2318⟩,⟨Z3353,(R Z7512 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z631,(R (R Z4847 u76 76) u100 100),Z631,Z631⟩,⟨(R u65 Z1701 65),(R (R (R Z5569 u56 56) u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2612,Z6860,Z2612,Z2612⟩,⟨Z3579,Z7639,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,Z7828,(R u65 Z29 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5044 u56 56) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1949,(R Z5759 u107 107),Z1949,Z1949⟩,⟨Z2869,(R Z7085 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z268,Z4236,Z268,Z268⟩,⟨(R u7 Z1146 7),(R (R Z5201 u90 90) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2159,Z6270,Z2159,Z2159⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4663 u56 56) u112 112) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1554 27),(R (R Z5375 u90 90) u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2404,Z6798,Z2404,Z2404⟩,⟨Z3413,Z7547,Z3413,Z3413⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4875 u76 76) u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1757,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1757,Z1757⟩,⟨Z2647,Z6884,Z2647,Z2647⟩,⟨Z3635,Z7699,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z994 u28 28),(R (R (R Z5081 u84 84) u90 90) u112 112),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1977,(R (R Z5791 u107 107) u109 109),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z7131 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4391 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u56 56),(R Z5261 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2212,Z6714,Z2212,Z2212⟩,⟨Z3244,Z7285,Z3244,Z3244⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4742 u76 76) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1602 u91 91),(R (R Z5397 u90 90) u112 112),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2475 u64 64),Z6816,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3454,Z7585,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z749 71),(R Z4908 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,(R Z5661 u100 100),Z1790,Z1790⟩,⟨Z2674,Z6901,Z2674,Z2674⟩,⟨Z3689,(R Z7741 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4032 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R Z5136 u84 84) u100 100),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R (R (R (R Z5820 u56 56) u109 109) u112 112) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z7181,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4523 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R Z5292 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2257,(R Z6738 u28 28),Z2257,Z2257⟩,⟨Z3317,Z7372,Z3317,Z3317⟩⟩,⟨⟨Z550,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z550,Z550⟩,⟨(R u80 Z1651 80),Z5519,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6841 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3528,Z7612,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),(R Z4939 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R (R Z5688 u100 100) u112 112),Z1827,Z1827⟩,⟨(R u117 Z2748 117),(R Z6972 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3752,(R Z7761 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,Z7803,(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5010,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1909 117),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 Z2818 126),Z7025,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z194,(R Z4172 u84 84),Z194,Z194⟩,⟨(R Z1124 u94 94),(R (R Z5171 u84 84) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),(R (R Z5872 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3105,Z7232,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z370 71),(R Z4604 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1470 u30 30),(R (R Z5353 u90 90) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),Z6766,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R Z7522 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨Z2623,Z6866,Z2623,Z2623⟩,⟨Z3596,(R Z7650 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,Z7843,(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R (R Z5061 u84 84) u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1954,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,(R (R Z4266 u90 90) u100 100),Z288,Z288⟩,⟨(R u71 Z1161 71),Z5222,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,(R Z6546 u28 28),Z2171,Z2171⟩,⟨(R u62 Z3191 62),Z7261,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z436,(R Z4671 u112 112),Z436,Z436⟩,⟨(R u27 Z1564 27),(R Z5380 u90 90),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2412,Z6803,Z2412,Z2412⟩,⟨Z3425,Z7557,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4883 u76 76) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1761 u100 100),(R (R Z5640 u56 56) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,Z6889,Z2658,Z2658⟩,⟨Z3645,Z7714,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1047 u53 53),(R Z5102 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1987 7),(R (R Z5797 u107 107) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z7138,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4442 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z5267,Z1210,Z1210⟩,⟨Z2245,Z6720,Z2245,Z2245⟩,⟨Z3255,Z7314,Z3255,Z3255⟩⟩,⟨⟨(R u27 Z496 27),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u27 Z496 27),(R u27 Z496 27)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6822,Z2507,Z2507⟩,⟨Z3498,(R Z7590 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4912 u84 84) u107 107),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R Z1814 u100 100),(R (R (R Z5669 u56 56) u100 100) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2681,Z6910,Z2681,Z2681⟩,⟨Z3707,(R Z7745 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,⟨Z1092,(R Z5142 u84 84),Z1092,Z1092⟩,⟨(R u71 Z2023 71),(R Z5831 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),Z7204,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z334,Z4536,Z334,Z334⟩,⟨(R Z1312 u28 28),(R (R Z5300 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2261,Z6743,Z2261,Z2261⟩,⟨Z3321,Z7385,Z3321,Z3321⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4823 u56 56) u76 76) u120 120),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1663 1),(R Z5533 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R Z6845 u28 28),Z2581,Z2581⟩,⟨Z3546,Z7616,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4945 u90 90) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1831,Z1831⟩,⟨(R u117 Z2761 117),Z6988,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3759,(R Z7766 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,Z7810,(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R Z5021 u107 107) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1926,(R (R Z5744 u56 56) u120 120),Z1926,Z1926⟩,⟨(R Z2850 u56 56),(R Z7043 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5178 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2097 57),Z6029,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3115,Z7242,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4624 u109 109) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R (R Z5362 u90 90) u100 100),Z1487,Z1487⟩,⟨(R u62 Z2360 62),Z6773,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,(R Z7527 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4862 u76 76),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1729,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1729,Z1729⟩,⟨Z2634,Z6872,Z2634,Z2634⟩,⟨Z3615,(R Z7689 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R (R Z5066 u84 84) u112 112),Z976,Z976⟩,⟨Z1963,(R (R (R Z5771 u56 56) u112 112) u120 120),Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z7103,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,(R (R Z4283 u90 90) u109 109),Z292,Z292⟩,⟨(R u71 Z1169 71),Z5234,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,(R Z6562 u28 28),Z2186,Z2186⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7273,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z456,(R (R Z4698 u56 56) u120 120),Z456,Z456⟩,⟨Z1582,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1582,Z1582⟩,⟨Z2427,(R Z6808 u28 28),Z2427,Z2427⟩,⟨Z3434,Z7564,Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4888 u76 76) u112 112),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1765,(R (R Z5651 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2662,Z6893,Z2662,Z2662⟩,⟨Z3656,(R Z7733 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4002 u76 76) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1995 7),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7153,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4490 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5274 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2249,Z6725,Z2249,Z2249⟩,⟨(R Z3259 u125 125),(R Z7353 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u27 Z509 27),(R (R Z4768 u76 76) u90 90),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6831,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3506,(R Z7594 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R u80 (R Z809 u76 76) 80) u112 112)⟩,⟨Z1819,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z1819,Z1819⟩,⟨(R Z2691 u56 56),Z6923,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3715,(R Z7750 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4111 u56 56) u120 120),Z161,Z161⟩,⟨(R Z1101 u30 30),(R Z5152 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,(R (R (R Z5840 u56 56) u112 112) u120 120),Z2041,Z2041⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7210,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4567,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R Z5310 u56 56) u120 120),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6750,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3326,Z7494,Z3326,Z3326⟩⟩,⟨⟨Z602,(R (R (R Z4835 u56 56) u76 76) u120 120),Z602,Z602⟩,⟨(R u1 Z1678 1),(R (R Z5548 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2598,Z6850,Z2598,Z2598⟩,⟨Z3564,Z7621,Z3564,Z3564⟩⟩,⟨⟨Z859,(R (R Z4976 u56 56) u120 120),Z859,Z859⟩,⟨Z1835,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1835,Z1835⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6996 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3776,Z7777,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,Z7785,(R u1 Z7 1)⟩,⟨Z879,(R (R Z4995 u100 100) u112 112),Z879,Z879⟩,⟨Z1871,(R (R Z5714 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u62 Z2790 62),Z7016,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z166,(R Z4150 u84 84),Z166,Z166⟩,⟨Z1108,(R (R Z5159 u84 84) u107 107),Z1108,Z1108⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5852 u112 112),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3071,Z7221,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4591 u107 107) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5332 u90 90) u109 109),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2306,Z6755,Z2306,Z2306⟩,⟨Z3341,(R Z7502 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z621,(R (R (R Z4842 u76 76) u100 100) u112 112),Z621,Z621⟩,⟨(R u65 Z1695 65),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2608,Z6857,Z2608,Z2608⟩,⟨Z3572,Z7627,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,Z7825,(R u65 Z26 65)⟩,⟨(R u27 Z926 27),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1937,(R Z5755 u107 107),Z1937,Z1937⟩,⟨(R u117 Z2865 117),Z7062,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z247,(R Z4220 u107 107),Z247,Z247⟩,⟨(R u7 Z1141 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z6151,Z2136,Z2136⟩,⟨Z3121,(R Z7251 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z421 65),(R Z4648 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2368 62),Z6794,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3388,Z7540,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4870 u76 76) u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1746,(R (R Z5614 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2644,Z6879,Z2644,Z2644⟩,⟨Z3627,(R Z7694 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R (R Z5077 u84 84) u90 90),Z986,Z986⟩,⟨(R Z1974 u110 110),(R (R Z5787 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2951 121),Z7123,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R (R Z5249 u100 100) u107 107),Z1182,Z1182⟩,⟨Z2198,Z6675,Z2198,Z2198⟩,⟨(R Z3234 u64 64),Z7280,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z484,(R (R Z4724 u56 56) u120 120),Z484,Z484⟩,⟨Z1595,(R (R Z5392 u90 90) u109 109),Z1595,Z1595⟩,⟨(R (R Z2452 u107 107) u112 112),Z6813,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3447,Z7582,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),(R Z4904 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1777,(R (R Z5656 u100 100) u112 112),Z1777,Z1777⟩,⟨Z2668,Z6898,Z2668,Z2668⟩,⟨Z3670,(R Z7738 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4022 u76 76) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R (R Z5128 u84 84) u100 100),Z1070,Z1070⟩,⟨(R u71 Z2012 71),(R Z5816 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7163,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R (R Z5285 u109 109) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z6735,Z2254,Z2254⟩,⟨(R u126 Z3294 126),(R Z7359 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4789 u76 76) u90 90),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u80 Z1642 80),(R Z5514 u112 112),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6837,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3522,Z7606,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z821 1),(R Z4930 u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1824,(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),Z1824,Z1824⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6961 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3735,(R Z7757 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3821,Z7799,(R u1 Z14 1)⟩,⟨Z887,(R Z5004 u109 109),Z887,Z887⟩,⟨(R Z1897 u53 53),(R (R (R Z5729 u56 56) u109 109) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7020,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4162 u84 84) u112 112),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1118,(R (R (R Z5165 u84 84) u109 109) u112 112),Z1118,Z1118⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z5861 u56 56) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7227,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4598 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1461,Z1461⟩,⟨Z2319,Z6759,Z2319,Z2319⟩,⟨Z3357,Z7515,Z3357,Z3357⟩⟩,⟨⟨Z646,(R (R Z4848 u76 76) u100 100),Z646,Z646⟩,⟨(R u65 Z1703 65),(R Z5571 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6861,Z2613,Z2613⟩,⟨Z3589,(R Z7646 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,Z7830,(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z5054 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1950,(R Z5760 u107 107),Z1950,Z1950⟩,⟨(R Z2876 u120 120),Z7089,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z269,(R (R Z4243 u56 56) u120 120),Z269,Z269⟩,⟨(R u7 Z1148 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,(R Z6363 u28 28),Z2162,Z2162⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7255 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4664 u56 56) u112 112) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1557,(R Z5376 u90 90),Z1557,Z1557⟩,⟨Z2407,Z6799,Z2407,Z2407⟩,⟨Z3415,Z7548,Z3415,Z3415⟩⟩,⟨⟨Z705,(R (R (R Z4876 u76 76) u109 109) u112 112),Z705,Z705⟩,⟨Z1758,(R Z5633 u112 112),Z1758,Z1758⟩,⟨Z2648,Z6885,Z2648,Z2648⟩,⟨Z3641,Z7705,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3895 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7132 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4399,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1206 u56 56),Z5262,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2242,Z6717,Z2242,Z2242⟩,⟨Z3246,Z7287,Z3246,Z3246⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4743 u76 76) u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1604 u91 91),(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6817,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3458,Z7586,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4909 u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,(R (R Z5665 u100 100) u112 112),Z1791,Z1791⟩,⟨Z2675,Z6903,Z2675,Z2675⟩,⟨Z3690,(R Z7742 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,(R (R Z5139 u84 84) u107 107),Z1080,Z1080⟩,⟨(R u71 Z2019 71),(R (R Z5821 u109 109) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z7182,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4527 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5293 u112 112),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2258,Z6739,Z2258,Z2258⟩,⟨Z3318,Z7375,Z3318,Z3318⟩⟩,⟨⟨Z555,(R Z4813 u76 76),Z555,Z555⟩,⟨(R u80 Z1652 80),(R Z5527 u100 100),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6842 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,Z7613,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R Z4941 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z1828,Z1828⟩,⟨(R u117 Z2749 117),Z6978,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3753,(R Z7763 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7806,(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5014 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1919 u109 109),(R Z5736 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2825,Z7027,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5172 u84 84) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3106,Z7234,Z3106,Z3106⟩⟩,⟨⟨Z387,(R (R (R Z4610 u56 56) u107 107) u120 120),Z387,Z387⟩,⟨(R Z1472 u30 30),(R (R (R Z5356 u90 90) u100 100) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2354 62),(R Z6769 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R Z7524 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z651 u109 109),(R Z4858 u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1717,(R (R Z5584 u56 56) u120 120),Z1717,Z1717⟩,⟨Z2629,Z6867,Z2629,Z2629⟩,⟨Z3608,Z7654,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,Z7844,(R u65 Z34 65)⟩,⟨Z971,(R Z5062 u84 84),Z971,Z971⟩,⟨Z1956,(R Z5766 u109 109),Z1956,Z1956⟩,⟨(R u57 Z2941 57),Z7100,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,(R Z4271 u90 90),Z289,Z289⟩,⟨(R u71 Z1163 71),(R Z5226 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,(R Z6547 u28 28),Z2177,Z2177⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7265,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z440,(R Z4672 u112 112),Z440,Z440⟩,⟨(R u27 Z1566 27),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2413,Z6804,Z2413,Z2413⟩,⟨Z3427,Z7558,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4884 u76 76) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u100 100),(R (R Z5644 u56 56) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2659,Z6890,Z2659,Z2659⟩,⟨Z3647,Z7716,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3978 u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u53 53),(R (R Z5103 u84 84) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1990 7),(R (R (R (R Z5799 u56 56) u107 107) u112 112) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7139,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4459 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R Z5268 u107 107),Z1222,Z1222⟩,⟨Z2246,(R Z6721 u28 28),Z2246,Z2246⟩,⟨Z3256,(R Z7322 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u27 Z499 27),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5406 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R Z7591 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R Z4913 u84 84) u109 109),(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R u80 (R Z806 u76 76) 80) u112 112)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5672 u100 100) u107 107) u109 109),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2682,Z6911,Z2682,Z2682⟩,⟨Z3708,(R Z7746 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z156,Z4067,Z156,Z156⟩,⟨Z1095,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1095,Z1095⟩,⟨Z2030,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2030,Z2030⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7205 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4542 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5301,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2262,Z6744,Z2262,Z2262⟩,⟨Z3323,Z7390,Z3323,Z3323⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4825 u76 76),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u1 Z1666 1),Z5537,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,(R Z6846 u28 28),Z2582,Z2582⟩,⟨Z3547,Z7618,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R Z4946 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,(R Z5696 u100 100),Z1832,Z1832⟩,⟨(R u117 Z2764 117),(R Z6992 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3760,(R Z7768 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,Z7813,(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5023 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1927,(R (R Z5750 u56 56) u120 120),Z1927,Z1927⟩,⟨(R Z2851 u53 53),Z7044,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),Z6030,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3117,Z7243,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z401 1),(R Z4627 u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1490,(R Z5363 u90 90),Z1490,Z1490⟩,⟨(R u62 Z2362 62),Z6774,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,(R Z7528 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R Z4865 u56 56) u76 76) u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1734,(R Z5597 u100 100),Z1734,Z1734⟩,⟨Z2635,Z6874,Z2635,Z2635⟩,⟨Z3616,(R Z7690 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z977,(R Z5067 u84 84),Z977,Z977⟩,⟨Z1966,(R Z5772 u112 112),Z1966,Z1966⟩,⟨(R u57 Z2946 57),(R Z7108 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R (R Z4284 u90 90) u109 109),Z293,Z293⟩,⟨(R u71 Z1171 71),(R (R Z5244 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u110 110),(R Z6563 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3211,Z7274,Z3211,Z3211⟩⟩,⟨⟨Z459,(R (R Z4699 u56 56) u120 120),Z459,Z459⟩,⟨Z1583,(R (R Z5388 u90 90) u107 107),Z1583,Z1583⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z6809,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3437,(R Z7568 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1768,Z5652,Z1768,Z1768⟩,⟨Z2663,Z6894,Z2663,Z2663⟩,⟨Z3661,(R Z7734 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4006 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1058 117),(R Z5114 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1996 7),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7154,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4494 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5278 u107 107) u112 112),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2250,Z6726,Z2250,Z2250⟩,⟨(R Z3260 u125 125),(R Z7354 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4771 u76 76),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1637,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z6832,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,(R Z7595 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u112 112),(R Z4921 u90 90),(R (R u80 (R Z810 u76 76) 80) u112 112),(R (R u80 (R Z810 u76 76) 80) u112 112)⟩,⟨Z1820,(R (R Z5678 u100 100) u107 107),Z1820,Z1820⟩,⟨Z2694,Z6926,Z2694,Z2694⟩,⟨Z3716,(R Z7751 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4127 u84 84) u90 90),Z162,Z162⟩,⟨(R Z1102 u30 30),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2045,(R (R (R Z5844 u56 56) u112 112) u120 120),Z2045,Z2045⟩,⟨(R u121 Z3045 121),Z7213,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4570,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R Z5311 u56 56) u120 120),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6751,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3328,Z7495,Z3328,Z3328⟩⟩,⟨⟨Z609,(R Z4837 u76 76),Z609,Z609⟩,⟨Z1680,Z5550,Z1680,Z1680⟩,⟨Z2599,Z6851,Z2599,Z2599⟩,⟨Z3566,Z7623,Z3566,Z3566⟩⟩,⟨⟨Z864,Z4978,Z864,Z864⟩,⟨Z1836,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1836,Z1836⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6998 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3778,Z7778,Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29287 ok29287)
