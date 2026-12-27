import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25727 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130534358420930582) (lf 155653) (lf 155653)) (node (lf 12819226791) (lf 6051207677487115059220) (lf 12819226791) (lf 12819226791)) (lf 190221820444698) (lf 3391803)) (node (node (lf 1187857) (lf 1130525564072607792) (lf 1187857) (lf 1187857)) (node (lf 1144019321196232862) (lf 936833390257373210) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 9003074085041039229124) (lf 3359103)) (node (node (lf 18143888187405) (lf 7231817306008113594376) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973352517) (lf 8191327236412815376420) (lf 5973352517) (lf 5973352517)) (lf 13503584176538181550126) (lf 126454307012636)) (node (node (lf 15436406946) (lf 8191246156226359771144) (lf 15436406946) (lf 15436406946)) (node (lf 16040714443) (lf 909834889216999492) (lf 16040714443) (lf 16040714443)) (lf 141304358953199) (lf 139653010145376))) (node (node (node (lf 2483134469) (lf 137999849668640) (lf 2483134469) (lf 2483134469)) (node (lf 105564995944592) (lf 7305649324896429572116) (lf 105564995944592) (lf 105564995944592)) (lf 8523604047) (lf 3391829)) (node (node (lf 14027202705) (lf 1130534361105285182) (lf 14027202705) (lf 14027202705)) (node (lf 5033746499) (lf 891803990382395424) (lf 5033746499) (lf 5033746499)) (lf 135805324288199) (lf 116559775957036)) (node (node (lf 6375858207) (lf 6493992579054663139336) (lf 6375858207) (lf 6375858207)) (node (lf 647243) (lf 1044936279760633894) (lf 647243) (lf 647243)) (lf 2023635) (lf 125355869110316)) (node (node (lf 102816082665643) (lf 6272559594774731063308) (lf 102816082665643) (lf 102816082665643)) (node (lf 123159329734800) (lf 1044949475108126800) (lf 123159329734800) (lf 123159329734800)) (lf 17248821441) (lf 138001058430984))) (node (node (node (lf 73733) (lf 1130512369127571492) (lf 73733) (lf 73733)) (node (lf 34638576050203) (lf 7453367392674450538516) (lf 34638576050203) (lf 34638576050203)) (lf 123710025179345) (lf 3424613)) (node (node (lf 1220629) (lf 1130531064717836382) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 6494001601647080685604) (lf 55531042086981) (lf 55531042086981)) (lf 8121032805) (lf 125358016593996)) (node (node (lf 2886000675) (lf 8560036922513145774088) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 7969786166841337839658) (lf 114912724082885) (lf 114912724082885)) (lf 2039929) (lf 126456320278586)) (node (node (lf 97318390292621) (lf 7674539165976971395084) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098997070630109332) (lf 8191246189211708604484) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3326221) (lf 1130494775330652172))) (node (node (node (lf 112710479093893) (lf 1130534359494672422) (lf 112710479093893) (lf 112710479093893)) (node (lf 8523341883) (lf 8191147084731138834454) (lf 8523341883) (lf 8523341883)) (lf 15369789603) (lf 3252619)) (node (node (lf 1294487) (lf 828743704423596040) (lf 1294487) (lf 1294487)) (node (lf 127007486173379) (lf 882806693040783396) (lf 127007486173379) (lf 127007486173379)) (lf 1630363545496207402) (lf 1884262)) (node (node (lf 6778363941) (lf 999900281473581064) (lf 6778363941) (lf 6778363941)) (node (lf 5436465227) (lf 8560172052492199690288) (lf 5436465227) (lf 5436465227)) (lf 9445854497302812229816) (lf 9150539935839179931724)) (node (node (lf 3288719399) (lf 7305676342096147333132) (lf 3288719399) (lf 3288719399)) (node (lf 6510288981) (lf 8191327260602071187536) (lf 6510288981) (lf 6510288981)) (lf 3244321) (lf 1130512368053829652)))) (node (node (node (node (lf 1204357) (lf 1130496975293464602) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 7231817312605183361044) (lf 1450033) (lf 1450033)) (lf 761885) (lf 3408193)) (node (node (lf 5435957261) (lf 138002266783818) (lf 5435957261) (lf 5435957261)) (node (lf 175926223028256) (lf 891813891624452122) (lf 175926223028256) (lf 175926223028256)) (lf 9003074085041038983332) (lf 3506559)) (node (node (lf 10537353356) (lf 747672307484590088) (lf 10537353356) (lf 10537353356)) (node (lf 5973254153) (lf 828755801064947750) (lf 5973254153) (lf 5973254153)) (lf 139654017630382) (lf 9371783753541599313964)) (node (node (lf 2617548809) (lf 7969930263337716285448) (lf 2617548809) (lf 2617548809)) (node (lf 8781650092566125297862) (lf 1044942878038360132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141304358756543) (lf 136354877866086))) (node (node (node (lf 9463472261) (lf 138001460477984) (lf 9463472261) (lf 9463472261)) (node (lf 2523172) (lf 6494001592850987663380) (lf 2523172) (lf 2523172)) (lf 123160269275294) (lf 3539285)) (node (node (lf 1812111379) (lf 1130517868967493702) (lf 1812111379) (lf 1812111379)) (node (lf 15235326147) (lf 114361557975072) (lf 15235326147) (lf 15235326147)) (lf 127008828350631) (lf 136350985551916)) (node (node (lf 12819095703) (lf 7674584199774221926408) (lf 12819095703) (lf 12819095703)) (node (lf 113263389532354) (lf 7969876236634862157862) (lf 113263389532354) (lf 113263389532354)) (lf 2056371) (lf 9372062976718496792620)) (node (node (lf 95669055742114) (lf 7231790286609372577804) (lf 95669055742114) (lf 95669055742114)) (node (lf 1744981) (lf 7305793463174249873470) (lf 1744981) (lf 1744981)) (lf 3227907) (lf 1130514566271811592))) (node (node (node (lf 1122436) (lf 1130534359360454692) (lf 1122436) (lf 1122436)) (node (lf 105015911276699) (lf 7674737328758622568468) (lf 105015911276699) (lf 105015911276699)) (lf 1153045214564909264) (lf 3359083)) (node (node (lf 117108525670533) (lf 5682227753418909384712) (lf 117108525670533) (lf 117108525670533)) (node (lf 125908377247941) (lf 8191102056431446442020) (lf 125908377247941) (lf 125908377247941)) (lf 136904835916005) (lf 123159530176596)) (node (node (lf 15235063971) (lf 828759097586614280) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 972878685991010346) (lf 112713566560397) (lf 112713566560397)) (lf 206716307046488) (lf 8486421113790339317824)) (node (node (lf 130303739125901) (lf 891789696731185164) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376071239) (lf 7969930296323065118788) (lf 6376071239) (lf 6376071239)) (lf 3260687) (lf 1130507969470382092))) (node (node (node (lf 918820095555379332) (lf 1130511270018580522) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106115691405487) (lf 972878684648833046) (lf 106115691405487) (lf 106115691405487)) (lf 57731139264581) (lf 3449251)) (node (node (lf 10404224882845128286226) (lf 7969660047360073564168) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 15436726471) (lf 1044936279626416164) (lf 15436726471) (lf 15436726471)) (lf 893005) (lf 7527046286976412385308)) (node (node (lf 125355869642914) (lf 7305766411889671651336) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 8560181059691454447664) (lf 5302214727) (lf 5302214727)) (lf 2056379) (lf 125358016593996)) (node (node (lf 4228243499) (lf 7305703363693911605260) (lf 4228243499) (lf 4228243499)) (lf 136904298930389) (lf 3309867) (lf 1130493676490096662)))) (node (node (node (node (lf 1597587) (lf 1130511268944838682) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681342992) (lf 101165002129428) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6241820749) (lf 3408201)) (node (node (lf 3288604689) (lf 134705745166440) (lf 3288604689) (lf 3288604689)) (node (lf 141300197744817) (lf 8560226083593100328986) (lf 141300197744817) (lf 141300197744817)) (lf 57731273252903) (lf 116558702215196)) (node (node (lf 2214846491) (lf 891787497707929608) (lf 2214846491) (lf 2214846491)) (node (lf 7047094281) (lf 8560081975002093977638) (lf 7047094281) (lf 7047094281)) (lf 1144045712428351662) (lf 112161729380396)) (node (node (lf 7046750217) (lf 8560262102494514708488) (lf 7046750217) (lf 7046750217)) (node (lf 12396644407632502292496) (lf 972886383511928902) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9445881521099734106302) (lf 1130484879457419272))) (node (node (node (lf 10000375941) (lf 138002668584992) (lf 10000375941) (lf 10000375941)) (node (lf 4228177943) (lf 8560036929110215540756) (lf 4228177943) (lf 4228177943)) (lf 139652943691934) (lf 3490139)) (node (node (lf 12013707411) (lf 1130517869235929162) (lf 12013707411) (lf 12013707411)) (node (lf 14161633475) (lf 1044942872669356064) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394278) (lf 139650460008506)) (node (node (lf 53330676293661) (lf 8781388844198808289288) (lf 53330676293661) (lf 53330676293661)) (node (lf 1679437) (lf 7969930279830390702118) (lf 1679437) (lf 1679437)) (lf 9224480056518695862450) (lf 8486367067296275890234)) (node (node (lf 1417261) (lf 7969660049559096819724) (lf 1417261) (lf 1417261)) (node (lf 1531272257522401300) (lf 7969885257028256448574) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3449251) (lf 1130531058946473992))) (node (node (node (lf 9887652997286160605188) (lf 138001058676774) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1126004372998078618) (lf 693636808134836246) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 140752589619408) (lf 3506539)) (node (node (lf 116558232961156) (lf 6272523563778688778248) (lf 116558232961156) (lf 116558232961156)) (node (lf 1026937276964839618) (lf 7305676355290286866468) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7449976907) (lf 136353669906516)) (node (node (lf 12013887651) (lf 7969786148149640167432) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323533) (lf 936849889374634032) (lf 130306155323533) (lf 130306155323533)) (lf 136905775456441) (lf 125357211287616)) (node (node (lf 130303739076749) (lf 7305649320498383061004) (lf 130303739076749) (lf 130303739076749)) (node (lf 188022797303878) (lf 8560289157077627813956) (lf 188022797303878) (lf 188022797303878)) (lf 3227925) (lf 1130525561656688652))) (node (node (node (lf 1216014783430770704) (lf 1130525563669954602) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 140200686117023) (lf 7969876227838769135638) (lf 140200686117023) (lf 140200686117023)) (lf 13134568226422339960868) (lf 3219847)) (node (node (lf 86871888846994) (lf 6493929528659879837704) (lf 86871888846994) (lf 86871888846994)) (node (lf 7047012421) (lf 8191237164420267802660) (lf 7047012421) (lf 7047012421)) (lf 7315497005) (lf 7527109337371195686940)) (node (node (lf 125355869642884) (lf 7305793433487435923464) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 8560262124484747264048) (lf 7449731143) (lf 7449731143)) (lf 2056429) (lf 123159530176596)) (node (node (lf 7449600047) (lf 909828289194442764) (lf 7449600047) (lf 7449600047)) (lf 16644833497) (lf 3391797) (lf 138001058545686)))) (node (node (node (node (lf 872488965) (lf 1130525562596212762) (lf 872488965) (lf 872488965)) (node (lf 105564995961004) (lf 6125057704176870785044) (lf 105564995961004) (lf 105564995961004)) (lf 794719) (lf 3490125)) (node (node (lf 11879456909) (lf 1130514569895690302) (lf 11879456909) (lf 11879456909)) (node (lf 140750441922744) (lf 999889283538255904) (lf 140750441922744) (lf 140750441922744)) (lf 128108608643239) (lf 1277980)) (node (node (lf 2080595991) (lf 999873890375434248) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 909828290939273254) (lf 1663051) (lf 1663051)) (lf 2007251) (lf 9150539918246993887276)) (node (node (lf 7046832137) (lf 5682263784414951669772) (lf 7046832137) (lf 7046832137)) (node (lf 1008921229322190992) (lf 936859785516154954) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249067233) (lf 1130493675550572552))) (node (node (node (lf 13221666949) (lf 1130496975964553252) (lf 13221666949) (lf 13221666949)) (node (lf 16644571321) (lf 882806691967041556) (lf 16644571321) (lf 16644571321)) (lf 53332287299617) (lf 3490145)) (node (node (lf 14161207443) (lf 1130534361910591562) (lf 14161207443) (lf 14161207443)) (node (lf 5704884293) (lf 999907975236206624) (lf 5704884293) (lf 5704884293)) (lf 9076870067985174806694) (lf 1572928)) (node (node (lf 10625756967207516225552) (lf 7305658325498614562824) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535388872717) (lf 8560289140584953397286) (lf 44535388872717) (lf 44535388872717)) (lf 17114800375) (lf 9371864826031473524794)) (node (node (lf 26941055082509) (lf 6051225687487578062860) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 8560226103384309628990) (lf 119311307530389) (lf 119311307530389)) (lf 3195149) (lf 1130485979237498892))) (node (node (node (lf 95118293082253) (lf 1130514568285077542) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362592315) (lf 6493992586751244533782) (lf 4362592315) (lf 4362592315)) (lf 811075) (lf 3359091)) (node (node (lf 253975) (lf 666607513789169672) (lf 253975) (lf 253975)) (node (lf 8412670172895966150788) (lf 7305703376888051138596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449894955) (lf 1835104)) (node (node (lf 3020202019) (lf 891813890416492552) (lf 3020202019) (lf 3020202019)) (node (lf 1062963875027697804) (lf 1071957878195994672) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 141303956054201) (lf 139650862661696)) (node (node (lf 1062944631225090188) (lf 828753600296828940) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901717) (lf 8560262136579375169606) (lf 8120901717) (lf 8120901717)) (lf 3277083) (lf 137998641659924))) (node (node (node (lf 1433759) (lf 1130511270421233712) (lf 1433759) (lf 1433759)) (node (lf 1144019871287689390) (lf 101165404782618) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 130307766132933) (lf 3441021)) (node (node (lf 1286173) (lf 7969669054559328321544) (lf 1286173) (lf 1286173)) (node (lf 5436399625) (lf 8560181053094384680996) (lf 5436399625) (lf 5436399625)) (lf 130307430383788) (lf 8486457122796149047324)) (node (node (lf 843815) (lf 8191237149027105013768) (lf 843815) (lf 843815)) (node (lf 14966989007) (lf 972881985465417790) (lf 14966989007) (lf 14966989007)) (lf 69826438225983) (lf 125359358771296)) (node (node (lf 16040468655) (lf 8560172032700990390284) (lf 16040468655) (lf 16040468655)) (lf 6375956507) (lf 3522869) (lf 1130514567211335702))))) (node (node (node (node (node (lf 286725) (lf 137999044313114) (lf 286725) (lf 286725)) (node (lf 16040452263) (lf 828744804740546580) (lf 16040452263) (lf 16040452263)) (lf 794717) (lf 3473723)) (node (node (lf 1140957193) (lf 1130531061630828592) (lf 1140957193) (lf 1140957193)) (node (lf 1581121) (lf 7969732114849716273178) (lf 1581121) (lf 1581121)) (lf 9003074085041039229092) (lf 3383707)) (node (node (lf 86322065875085) (lf 7674539163777948139528) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047094341) (lf 8560262117887677497380) (lf 7047094341) (lf 7047094341)) (lf 140203773452495) (lf 9371981903129110954012)) (node (node (lf 15436464295) (lf 8560181037701221892104) (lf 15436464295) (lf 15436464295)) (node (lf 14966972615) (lf 936856486981271620) (lf 14966972615) (lf 14966972615)) (lf 141304358953183) (lf 126459138850916))) (node (node (node (lf 4630618117) (lf 138000118136864) (lf 4630618117) (lf 4630618117)) (node (lf 12550824099) (lf 7674584206371291693076) (lf 12550824099) (lf 12550824099)) (lf 140202833862863) (lf 3424597)) (node (node (lf 936845489248239752) (lf 1130525565414785092) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 13356277955) (lf 1044926379994693664) (lf 13356277955) (lf 13356277955)) (lf 135805324288167) (lf 123156845821996)) (node (node (lf 10671579287) (lf 828752500516749320) (lf 10671579287) (lf 10671579287)) (node (lf 614467) (lf 1071957877524906022) (lf 614467) (lf 614467)) (lf 2023603) (lf 126455380754476)) (node (node (lf 102815948431523) (lf 6493920523659648335884) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 999917876880851032) (lf 14295916739) (lf 14295916739)) (lf 1157564758855778496) (lf 1130507969201946632))) (node (node (node (lf 9664798852) (lf 1130514568150859812) (lf 9664798852) (lf 9664798852)) (node (lf 172627486793770) (lf 7674728321559367811092) (lf 172627486793770) (lf 172627486793770)) (lf 141302345490649) (lf 3457381)) (node (node (lf 5704491029) (lf 1130534363252768862) (lf 5704491029) (lf 5704491029)) (node (lf 117111747289283) (lf 828753601907441700) (lf 117111747289283) (lf 117111747289283)) (lf 8121032805) (lf 126457528238156)) (node (node (lf 11208532131) (lf 8781397851398063046664) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323595) (lf 8560081977201117233194) (lf 130306155323595) (lf 130306155323595)) (lf 206716307046488) (lf 9371981919621785370682)) (node (node (lf 130304007577771) (lf 738667307118886924) (lf 130304007577771) (lf 130304007577771)) (node (lf 9002984002601856041108) (lf 8560181070686570725444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162383) (lf 1130496974353940492))) (node (node (node (lf 112711552835717) (lf 1130500274902138922) (lf 112711552835717) (lf 112711552835717)) (node (lf 8523341871) (lf 855785094336987158) (lf 8523341871) (lf 8523341871)) (lf 15504007363) (lf 3375481)) (node (node (lf 1269787) (lf 7231790284410349322248) (lf 1269787) (lf 1269787)) (node (lf 13826056386) (lf 891813892295540772) (lf 13826056386) (lf 13826056386)) (lf 1630362445313294378) (lf 2031736)) (node (node (lf 125905692565667) (lf 1044936277747367944) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 7674737344151785357360) (lf 5436465223) (lf 5436465223)) (lf 9187586568371679461560) (lf 123158993305676)) (node (node (lf 4228259887) (lf 7969759128750899150860) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 8560262142076933308496) (lf 66526963769429) (lf 66526963769429)) (lf 3277089) (lf 1130514567077117972)))) (node (node (node (node (lf 1335429) (lf 1130500273828397082) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 7305604288900155785236) (lf 3288719405) (lf 3288719405)) (lf 6510321749) (lf 3440961)) (node (node (lf 2214731785) (lf 138002669437008) (lf 2214731785) (lf 2214731785)) (node (lf 175926222913568) (lf 936849887898239002) (lf 175926222913568) (lf 175926222913568)) (lf 1892455) (lf 94568469331996)) (node (node (lf 86321998758028) (lf 792708304429383688) (lf 86321998758028) (lf 86321998758028)) (node (lf 7046995977) (lf 828759099599880230) (lf 7046995977) (lf 7046995977)) (lf 131407076245678) (lf 9371810775139363586092)) (node (node (lf 7046750245) (lf 8191291192222633558024) (lf 7046750245) (lf 7046750245)) (node (lf 1712209) (lf 1071964475802632260) (lf 1712209) (lf 1712209)) (lf 140204310257855) (lf 139653412798566))) (node (node (node (lf 10000343173) (lf 138001863180320) (lf 10000343173) (lf 10000343173)) (node (lf 2523156) (lf 828753600833699860) (lf 2523156) (lf 2523156)) (lf 139653010940062) (lf 3424599)) (node (node (lf 1812127763) (lf 1130525565549002822) (lf 1812127763) (lf 1812127763)) (node (lf 13624729795) (lf 118759604551712) (lf 13624729795) (lf 13624729795)) (lf 131407143297191) (lf 139649520484396)) (node (node (lf 14966579351) (lf 7969732104954111623176) (lf 14966579351) (lf 14966579351)) (node (lf 13826097355) (lf 7674737338654227218470) (lf 13826097355) (lf 13826097355)) (lf 1859795) (lf 7527136375461634375738)) (node (node (lf 102266259734699) (lf 7305577262904345001996) (lf 102266259734699) (lf 102266259734699)) (node (lf 48933972254741) (lf 7674728344649111994430) (lf 48933972254741) (lf 48933972254741)) (lf 3260675) (lf 1130517864806744072))) (node (node (node (lf 1179785) (lf 1130496976098770982) (lf 1179785) (lf 1179785)) (node (lf 105015911211163) (lf 8560181044298291658772) (lf 105015911211163) (lf 105015911211163)) (lf 123709958062288) (lf 3391851)) (node (node (lf 85771907383428) (lf 630578716770140168) (lf 85771907383428) (lf 85771907383428)) (node (lf 117111747289221) (lf 8560036937906308562980) (lf 117111747289221) (lf 117111747289221)) (lf 15638249700) (lf 125358553464916)) (node (node (lf 11476983971) (lf 7231916385199915925512) (lf 11476983971) (lf 11476983971)) (node (lf 130305886871693) (lf 855785096081817648) (lf 130305886871693) (lf 130305886871693)) (lf 141303956300009) (lf 9371864829330008408128)) (node (node (lf 97318390243469) (lf 936825693675978764) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376071191) (lf 8191291225207982391364) (lf 6376071191) (lf 6376071191)) (lf 3293455) (lf 1130512367516958732))) (node (node (node (lf 918828891648401540) (lf 1130512369530224682) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106115691405471) (lf 7305766419586253045782) (lf 106115691405471) (lf 106115691405471)) (lf 13134568226422340206660) (lf 3473785)) (node (node (lf 102815008792731) (lf 8559955857719852957704) (lf 102815008792731) (lf 102815008792731)) (node (lf 126457663250626) (lf 7305793448880598712356) (lf 126457663250626) (lf 126457663250626)) (lf 892973) (lf 8264916049926136627228)) (node (node (lf 1026915284114751620) (lf 7674701293364533772296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 7969930285327948841008) (lf 6375989323) (lf 6375989323)) (lf 893021) (lf 126457528238156)) (node (node (lf 7449468971) (lf 7969786150348663422988) (lf 7449468971) (lf 7449468971)) (lf 136354476007636) (lf 3457325) (lf 1130494776001740822)))) (node (node (node (node (lf 1597603) (lf 1130512368456482842) (lf 1597603) (lf 1597603)) (node (lf 106114751783085) (lf 882786895388737556) (lf 106114751783085) (lf 106114751783085)) (lf 6241820701) (lf 3457353)) (node (node (lf 5436088337) (lf 138004682702958) (lf 5436088337) (lf 5436088337)) (node (lf 141300197695665) (lf 747687700647411744) (lf 141300197695665) (lf 141300197695665)) (lf 61029808136231) (lf 123155772080156)) (node (node (lf 2214846487) (lf 909801896485847048) (lf 2214846487) (lf 2214846487)) (node (lf 7047159817) (lf 855785095410728998) (lf 7047159817) (lf 7047159817)) (lf 3031138) (lf 9150503889449974857772)) (node (node (lf 3288637449) (lf 8560289124092278980616) (lf 3288637449) (lf 3288637449)) (node (lf 123709085573325) (lf 999907981276201030) (lf 123709085573325) (lf 123709085573325)) (lf 9445881521099733975230) (lf 1130485978969063432))) (node (node (node (lf 11074117765) (lf 138003608223776) (lf 11074117765) (lf 11074117765)) (node (lf 20804255782) (lf 7969786154746709934100) (lf 20804255782) (lf 20804255782)) (lf 1843297) (lf 3318163)) (node (node (lf 14161191059) (lf 1130522267282505802) (lf 14161191059) (lf 14161191059)) (node (lf 15235375299) (lf 909835981346619424) (lf 15235375299) (lf 15235375299)) (lf 8781695141208057757862) (lf 116561118134336)) (node (node (lf 10625612834976808796176) (lf 6494001586253917896712) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535388921925) (lf 8191291208715307974694) (lf 44535388921925) (lf 44535388921925)) (lf 2040053) (lf 105565599039546)) (node (node (lf 26941055131685) (lf 8191020978444014092300) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531274456545656852) (lf 8191246185913173721150) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3514795) (lf 1130534357481406472))) (node (node (node (lf 9887797112474236461060) (lf 1130507971215212582) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1126004372998013082) (lf 7010456384819777716246) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1859683) (lf 3285391)) (node (node (lf 954848892909928580) (lf 6493884492663606050824) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 954875284410613892) (lf 7969759141945038684196) (lf 954875284410613892) (lf 954875284410613892)) (lf 7449976875) (lf 139652204838996)) (node (node (lf 15235113123) (lf 8560081958509419560968) (lf 15235113123) (lf 15235113123)) (node (lf 130305886822541) (lf 972878686393663536) (lf 130305886822541) (lf 130305886822541)) (lf 136905775325369) (lf 9371972915721065496640)) (node (node (lf 792728653582860428) (lf 7969732107153134878732) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777753) (lf 7969930297422576746566) (lf 1777753) (lf 1777753)) (lf 3277077) (lf 1130534357749841932))) (node (node (node (lf 1302673) (lf 1130531061228175402) (lf 1302673) (lf 1302673)) (node (lf 140200551866543) (lf 7969930271034297679894) (lf 140200551866543) (lf 140200551866543)) (lf 128108474425541) (lf 3375485)) (node (node (lf 102265185861787) (lf 828744803935240200) (lf 102265185861787) (lf 102265185861787)) (node (lf 4765294601) (lf 8560172045895129923620) (lf 4765294601) (lf 4765294601)) (lf 15906676941) (lf 9371810766343270563868)) (node (node (lf 1368103) (lf 7453367386077380771848) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 882809992917844030) (lf 7449862223) (lf 7449862223)) (lf 2105581) (lf 9150593983432754987092)) (node (node (lf 11879702699) (lf 936849886958714892) (lf 11879702699) (lf 11879702699)) (lf 6376104011) (lf 3424565) (lf 1130507970141470742)))) (node (node (node (node (lf 1409359877) (lf 1130531060154433562) (lf 1409359877) (lf 1409359877)) (node (lf 97318457409680) (lf 6493992585651732906004) (lf 97318457409680) (lf 97318457409680)) (lf 8523620447) (lf 3178833)) (node (node (lf 14026940557) (lf 1130517868430622782) (lf 14026940557) (lf 14026940557)) (node (lf 140750441922736) (lf 1044925280483049504) (lf 140750441922736) (lf 140750441922736)) (lf 135805726957799) (lf 139648446742556)) (node (node (lf 4228112411) (lf 1044909887320227848) (lf 4228112411) (lf 4228112411)) (node (lf 5167996995) (lf 936849888703545382) (lf 5167996995) (lf 5167996995)) (lf 2007219) (lf 8412724198492798189612)) (node (node (lf 1400875) (lf 666609712812425228) (lf 1400875) (lf 1400875)) (node (lf 114912791199888) (lf 972888582535184458) (lf 114912791199888) (lf 114912791199888)) (lf 17249067201) (lf 1130494775062216712))) (node (node (node (lf 13221798021) (lf 1130500274499485732) (lf 13221798021) (lf 13221798021)) (node (lf 16644571321) (lf 891813891221798932) (lf 16644571321) (lf 16644571321)) (lf 12986944728738600517712) (lf 3514795)) (node (node (lf 12013756563) (lf 1130525566220091472) (lf 12013756563) (lf 12013756563)) (node (lf 6778626117) (lf 1044943972181000224) (lf 6778626117) (lf 6778626117)) (lf 1908841) (lf 139650862661696)) (node (node (lf 10625756967207516209168) (lf 7674593206973476683784) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 100344827939109294114947140) (lf 8781695105466144456742) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16712130791) (lf 123157785346106)) (node (node (lf 11068532859376786292772) (lf 828747003226963980) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 117112149942421) (lf 8191327250706466537534) (lf 117112149942421) (lf 117112149942421)) (lf 3244301) (lf 1130488178260787212))) (node (node (node (lf 112710479126669) (lf 1130517866820010022) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362592303) (lf 6494001593950499291158) (lf 4362592303) (lf 4362592303)) (lf 811043) (lf 3391859)) (node (node (lf 10604437650) (lf 6051198663690790535176) (lf 10604437650) (lf 10604437650)) (node (lf 1026937276964839556) (lf 7969786163542802956324) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7449698347) (lf 139653010145376)) (node (node (lf 368677) (lf 909828288926007304) (lf 368677) (lf 368677)) (node (lf 1062962225558880396) (lf 7305793455477668479024) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 136904835801273) (lf 8265096220299510841420)) (node (node (lf 1062946280693858444) (lf 7305658327697637818380) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 794713) (lf 8781695123058330501190) (lf 794713) (lf 794713)) (lf 3293467) (lf 1130494775867523092))) (node (node (node (lf 1695903) (lf 1130512369932877872) (lf 1695903) (lf 1695903)) (node (lf 1144019871287689374) (lf 855768595756744730) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 130307766132901) (lf 3473789)) (node (node (lf 18143888236565) (lf 8559964864919107715080) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047159879) (lf 7969930278730879074340) (lf 7047159879) (lf 7047159879)) (lf 1957999) (lf 116558702215196)) (node (node (lf 127005338427555) (lf 8560172030501967134728) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040730831) (lf 999903583229689918) (lf 16040730831) (lf 16040730831)) (lf 210015244632158) (lf 126458870415456)) (node (node (lf 11745452199) (lf 7674737324360576057356) (lf 11745452199) (lf 11745452199)) (lf 190221820592202) (lf 3359031) (lf 1130517865746268182))))) (node (node (node (node (node (lf 286739) (lf 1130493676758532122) (lf 286739) (lf 286739)) (node (lf 16040583343) (lf 6051225691885624573972) (lf 16040583343) (lf 16040583343)) (lf 761941) (lf 3277119)) (node (node (lf 2214731789) (lf 1130534360165761072) (lf 2214731789) (lf 2214731789)) (node (lf 35738356162593) (lf 828753601236353050) (lf 35738356162593) (lf 35738356162593)) (lf 9003056068993060733092) (lf 3408255)) (node (node (lf 86321998758028) (lf 8559982879317617229832) (lf 86321998758028) (lf 86321998758028)) (node (lf 5436383241) (lf 8560289139485441769508) (lf 5436383241) (lf 5436383241)) (lf 140203773452463) (lf 139648446742556)) (node (node (lf 126455515504802) (lf 7674755336560062316552) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040714439) (lf 972885284000301124) (lf 16040714439) (lf 16040714439)) (lf 141304358953151) (lf 136354743648356))) (node (node (node (lf 2483200005) (lf 138000520839200) (lf 2483200005) (lf 2483200005)) (node (lf 12550824083) (lf 7969732111551181389844) (lf 12550824083) (lf 12550824083)) (lf 140202833862815) (lf 3473749)) (node (node (lf 1204243) (lf 1130534361507938372) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 107764488110112) (lf 13624713411) (lf 13624713411)) (lf 128108608413863) (lf 125355869110316)) (node (node (lf 12819095707) (lf 7231862342004387381256) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455107) (lf 7305793449980110340134) (lf 113813212455107) (lf 113813212455107)) (lf 2056419) (lf 136350985551916)) (node (node (lf 102816082649251) (lf 828743704692031500) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295916691) (lf 1071975470918910040) (lf 14295916691) (lf 14295916691)) (lf 3187075) (lf 1130511267736879112))) (node (node (node (lf 9664798852) (lf 1130517866685792292) (lf 9664798852) (lf 9664798852)) (node (lf 172627486793754) (lf 7969876226739257507860) (lf 172627486793754) (lf 172627486793754)) (lf 141302345490641) (lf 3506533)) (node (node (lf 10182981046450943836164) (lf 1130534363923857512) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125907840311491) (lf 7305658340891777351716) (lf 125907840311491) (lf 125907840311491)) (lf 860261) (lf 1671244)) (node (node (lf 11476967587) (lf 6494019600652427411464) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 882806693443436586) (lf 114912724082829) (lf 114912724082829)) (lf 25233924200) (lf 139650460008506)) (node (node (lf 95119232770189) (lf 101164465258508) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098995421161226388) (lf 7674755369545411149892) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211535) (lf 1130500272888872972))) (node (node (node (lf 112711552966797) (lf 138001058709546) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341855) (lf 891813891356016662) (lf 8523341855) (lf 8523341855)) (lf 15504007331) (lf 3408249)) (node (node (lf 1946378259) (lf 7305577260705321746440) (lf 1946378259) (lf 1946378259)) (node (lf 126457663250626) (lf 936849888569327652) (lf 126457663250626) (lf 126457663250626)) (lf 1941613) (lf 2080894)) (node (node (lf 125905692565637) (lf 1071957875511640072) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 7969885249331675054128) (lf 6376005711) (lf 6376005711)) (lf 9445854496202495295672) (lf 9150593979034708475980)) (node (node (lf 7449485359) (lf 8560054939110678544396) (lf 7449485359) (lf 7449485359)) (node (lf 8120901717) (lf 8560289163674697580624) (lf 8120901717) (lf 8120901717)) (lf 3195179) (lf 1130488178931875862)))) (node (node (node (node (lf 1597573) (lf 138001058578458) (lf 1597573) (lf 1597573)) (node (lf 4362477615) (lf 7674539170375017906196) (lf 4362477615) (lf 4362477615)) (lf 6510321741) (lf 3506497)) (node (node (lf 3288473609) (lf 138003206307928) (lf 3288473609) (lf 3288473609)) (node (lf 106115691389105) (lf 7674728324857902694426) (lf 106115691389105) (lf 106115691389105)) (lf 61029942616135) (lf 105563585773596)) (node (node (lf 10537304204) (lf 101164196823048) (lf 10537304204) (lf 10537304204)) (node (lf 7047159889) (lf 7305703377987562766374) (lf 7047159889) (lf 7047159889)) (lf 139654017433774) (lf 7822338316140471222316)) (node (node (lf 3288653833) (lf 8560226073697495678984) (lf 3288653833) (lf 3288653833)) (node (lf 6510223437) (lf 909835988728627270) (lf 6510223437) (lf 6510223437)) (lf 140203773386943) (lf 139654620758136))) (node (node (node (lf 11074084997) (lf 138001997414432) (lf 11074084997) (lf 11074084997)) (node (lf 20669825044) (lf 7305658332095684329492) (lf 20669825044) (lf 20669825044)) (lf 1144037465621381278) (lf 3359067)) (node (node (lf 10134659219) (lf 1130531063107223622) (lf 10134659219) (lf 10134659219)) (node (lf 14161600707) (lf 127555697704992) (lf 14161600707) (lf 14161600707)) (lf 135805189808295) (lf 105565599039546)) (node (node (lf 14966841503) (lf 8191093033839028895752) (lf 14966841503) (lf 14966841503)) (node (lf 13691871426) (lf 7969885243834116915238) (lf 13691871426) (lf 13691871426)) (lf 1859763) (lf 8265006138411358617658)) (node (node (lf 102266125508770) (lf 7453151215494289850380) (lf 102266125508770) (lf 102266125508770)) (node (lf 1531274456747122756) (lf 7969876249829001691198) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 3318163) (lf 1130522262853320712))) (node (node (node (lf 9664798852) (lf 1130500274633703462) (lf 9664798852) (lf 9664798852)) (node (lf 102816351084699) (lf 7674755343157132083220) (lf 102816351084699) (lf 102816351084699)) (lf 140752589668568) (lf 3441003)) (node (node (lf 954848892909928580) (lf 6051162634893771505672) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840311429) (lf 8781397866791225835556) (lf 125907840311429) (lf 125907840311429)) (lf 16644907238) (lf 126458065109076)) (node (node (lf 12013854883) (lf 7305703361494888349704) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323589) (lf 882806693846089776) (lf 130306155323589) (lf 130306155323589)) (lf 141303956299993) (lf 123158187999296)) (node (node (lf 130304007577765) (lf 6125057699778824273932) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973270551) (lf 8560226106682844512324) (lf 5973270551) (lf 5973270551)) (lf 3326223) (lf 1130514566540247052))) (node (node (node (lf 918828892453707908) (lf 1130514568553513002) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 140200686117051) (lf 7969849206241004863510) (lf 140200686117051) (lf 140200686117051)) (lf 13134568226422340206628) (lf 3506553)) (node (node (lf 102814874558611) (lf 6051207670890045292552) (lf 102814874558611) (lf 102814874558611)) (node (lf 5436399685) (lf 7674728330355460833316) (lf 5436399685) (lf 5436399685)) (lf 7315693645) (lf 8412490002516081475612)) (node (node (lf 125355399856260) (lf 7969849198544423469064) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 8560226095687728234544) (lf 7449731147) (lf 7449731147)) (lf 25502253148) (lf 136353133035596)) (node (node (lf 4228243495) (lf 8560081960708442816524) (lf 4228243495) (lf 4228243495)) (lf 15034163412) (lf 3309873) (lf 1130496975025029142)))) (node (node (node (node (lf 106663500726404) (lf 1130514567479771162) (lf 106663500726404) (lf 106663500726404)) (node (lf 106114751766673) (lf 891794094777696276) (lf 106114751766673) (lf 106114751766673)) (lf 6241755165) (lf 3391821)) (node (node (lf 5436219409) (lf 1130511271360757822) (lf 5436219409) (lf 5436219409)) (node (lf 106115624272048) (lf 792723697592205344) (lf 106115624272048) (lf 106115624272048)) (lf 131407277777123) (lf 125354795368476)) (node (node (lf 4228128799) (lf 936823494652723208) (lf 4228128799) (lf 4228128799)) (node (lf 12101532535098593296452) (lf 882806693175001126) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 2023669) (lf 8412670155297269645356)) (node (node (lf 7046832165) (lf 8781695088973470040072) (lf 7046832165) (lf 7046832165)) (node (lf 123709085556881) (lf 1044943977549987910) (lf 123709085556881) (lf 123709085556881)) (lf 9445881521099197104318) (lf 1130488177992351752))) (node (node (node (lf 13221601413) (lf 138004682096672) (lf 13221601413) (lf 13221601413)) (node (lf 20804255766) (lf 8560081965106489327636) (lf 20804255766) (lf 20804255766)) (lf 53332690018385) (lf 3408225)) (node (node (lf 10403111059) (lf 1130525565817438282) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 936857579513495584) (lf 1613893) (lf 1613893)) (lf 9076843046387410583718) (lf 125357211287616)) (node (node (lf 10625756950164884652048) (lf 828753600028393480) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535388921869) (lf 8191327237512327004198) (lf 44535388921869) (lf 44535388921869)) (lf 2007269) (lf 9371810782835944980538)) (node (node (lf 26941055131661) (lf 8559955859918876213260) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544200349672429617172) (lf 8560181067388035842110) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3383707) (lf 1103463281961631756))) (node (node (node (lf 9887797121270329483268) (lf 1130511269750145062) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1126002723126591642) (lf 855766396733489174) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 827491) (lf 3309935)) (node (node (lf 116558702747780) (lf 8559919828922833928200) (lf 116558702747780) (lf 116558702747780)) (node (lf 1026932878448541828) (lf 8560054952304818077732) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7315480619) (lf 125359358771296)) (node (node (lf 8338730055520019054755) (lf 855785093397463048) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062963875027697860) (lf 999900284157935664) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 141303956185305) (lf 126456722931776)) (node (node (lf 1062946280693907620) (lf 8191093036038052151308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510288981) (lf 8191291226307494019142) (lf 6510288981) (lf 6510288981)) (lf 3195163) (lf 1130485979774369812))) (node (node (node (lf 1433745) (lf 1130534359763107882) (lf 1433745) (lf 1433745)) (node (lf 140200551866527) (lf 8560226081394077073430) (lf 140200551866527) (lf 140200551866527)) (lf 128108474425509) (lf 3391869)) (node (node (lf 102265051635858) (lf 7305586267904576503816) (lf 102265051635858) (lf 102265051635858)) (node (lf 5973352519) (lf 7674737337554715590692) (lf 5973352519) (lf 5973352519)) (lf 15906676909) (lf 8486421093999130017820)) (node (node (lf 319523) (lf 7674728314962298044424) (lf 319523) (lf 319523)) (node (lf 14027448523) (lf 891817192172601406) (lf 14027448523) (lf 14027448523)) (lf 140754267570412) (lf 126458065109076)) (node (node (lf 11879702695) (lf 7305793435686459179020) (lf 11879702695) (lf 11879702695)) (lf 6376103963) (lf 3473717) (lf 1130511268676403222)))) (node (node (node (node (lf 2483101701) (lf 1130534358689366042) (lf 2483101701) (lf 2483101701)) (node (lf 864788446912544912) (lf 828752501322055700) (lf 864788446912544912) (lf 864788446912544912)) (lf 8523620447) (lf 3342673)) (node (node (lf 11879456905) (lf 1130522266477199422) (lf 11879456905) (lf 11879456905)) (node (lf 140750441873584) (lf 792724797103849504) (lf 140750441873584) (lf 140750441873584)) (lf 131407277777095) (lf 102266124582956)) (node (node (lf 6375596059) (lf 6125057697579801018376) (lf 6375596059) (lf 6375596059)) (node (lf 5167996995) (lf 972878685722574886) (lf 5167996995) (lf 5167996995)) (lf 2056439) (lf 8486511174787770613804)) (node (node (lf 3959791659) (lf 6051198665889813790732) (lf 3959791659) (lf 3959791659)) (node (lf 1008921229322190992) (lf 972891881070067792) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249018081) (lf 1130496974085505032))) (node (node (node (lf 7231862348606289805445) (lf 138001058660388) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2031801) (lf 936849887495585812) (lf 2031801) (lf 2031801)) (lf 12986944728738600517664) (lf 3375461)) (node (node (lf 14161240211) (lf 1130531063778312272) (lf 14161240211) (lf 14161240211)) (node (lf 5167947781) (lf 1044949469739221024) (lf 5167947781) (lf 5167947781)) (lf 7047274597) (lf 116561923440716)) (node (node (lf 1335331) (lf 7969741112153366380552) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114947084) (lf 828759099868315690) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114783975) (lf 9371954898024021098554)) (node (node (lf 11068532857727317475340) (lf 7231817308207136849932) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307415701) (lf 7674737355146901635140) (lf 119311307415701) (lf 119311307415701)) (lf 3260685) (lf 137998104789004))) (node (node (node (lf 112711552868493) (lf 1130525563401519142) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362592287) (lf 828753600967917590) (lf 4362592287) (lf 4362592287)) (lf 15504023779) (lf 3424627)) (node (node (lf 10604437650) (lf 6124985639985762959368) (lf 10604437650) (lf 10604437650)) (node (lf 1630279) (lf 8560081973902582349860) (lf 1630279) (lf 1630279)) (lf 6644391979) (lf 1867876)) (node (node (lf 6778363941) (lf 936849886690279432) (lf 6778363941) (lf 6778363941)) (node (lf 1062963875027648652) (lf 7674728336952530599984) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9445854497302812360920) (lf 8486457149184428113996)) (node (node (lf 1433647) (lf 8560036924712169029644) (lf 1433647) (lf 1433647)) (node (lf 8120967257) (lf 8191291228506517274698) (lf 8120967257) (lf 8120967257)) (lf 3178785) (lf 1130496974890811412))) (node (node (node (lf 1695919) (lf 1130514568956166192) (lf 1695919) (lf 1695919)) (node (lf 9371810785588751483038) (lf 882790193923620890) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 128108474179749) (lf 3506557)) (node (node (lf 18143888236557) (lf 693629111553441800) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973270537) (lf 8191291207615796346916) (lf 5973270537) (lf 5973270537)) (lf 8523735143) (lf 123155772080156)) (node (node (lf 11678310562) (lf 7674737322161552801800) (lf 11678310562) (lf 11678310562)) (node (lf 13893198023) (lf 1044939579503476798) (lf 13893198023) (lf 13893198023)) (lf 210015244632126) (lf 9371981940512506298464)) (node (node (lf 12819226795) (lf 8560181039900245147660) (lf 12819226795) (lf 12819226795)) (lf 190221820592154) (lf 3408183) (lf 1130525562327777302))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1130494776270176282) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8781505959783715651750) (lf 828747003763834900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 761933) (lf 3350935)) (node (node (lf 3288473613) (lf 138001998348358) (lf 3288473613) (lf 3288473613)) (node (lf 175926223028272) (lf 882806692369694746) (lf 175926223028272) (lf 175926223028272)) (lf 9003074083391570215076) (lf 3441023)) (node (node (lf 10537353364) (lf 738665108095631368) (lf 10537353364) (lf 10537353364)) (node (lf 7047159877) (lf 8781695104366632828964) (lf 7047159877) (lf 7047159877)) (lf 139654017630414) (lf 7084387488397454164012)) (node (node (lf 3288653861) (lf 8560199052099731406856) (lf 3288653861) (lf 3288653861)) (node (lf 16040845519) (lf 999906881764573252) (lf 16040845519) (lf 16040845519)) (lf 141304358887615) (lf 139653278580836))) (node (node (node (lf 4630683653) (lf 16845832224) (lf 4630683653) (lf 4630683653)) (node (lf 102266595197074) (lf 8560027921910960783380) (lf 102266595197074) (lf 102266595197074)) (lf 139653010940110) (lf 3490133)) (node (node (lf 1543675923) (lf 1130514570432561222) (lf 1543675923) (lf 1543675923)) (node (lf 14161584323) (lf 108863999754272) (lf 14161584323) (lf 14161584323)) (lf 131407143526599) (lf 1409068)) (node (node (lf 14966579355) (lf 7305649318299359805448) (lf 14966579355) (lf 14966579355)) (node (lf 113263389532354) (lf 7674728331454972461094) (lf 113263389532354) (lf 113263389532354)) (lf 2056403) (lf 139649520484396)) (node (node (lf 837765199746654370) (lf 7010429357724455305228) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 116562394103954) (lf 1071984267011932264) (lf 116562394103954) (lf 116562394103954)) (lf 3195139) (lf 1130512367248523272))) (node (node (node (lf 9664798852) (lf 1130525563267301412) (lf 9664798852) (lf 9664798852)) (node (lf 172627285327898) (lf 8560172037099036901396) (lf 172627285327898) (lf 172627285327898)) (lf 141302345441489) (lf 3539301)) (node (node (lf 117108525670547) (lf 5460866824533992112136) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377182403) (lf 7969741127546529169444) (lf 125908377182403) (lf 125908377182403)) (lf 991337) (lf 139651667968076)) (node (node (lf 12013838499) (lf 828755799051681800) (lf 12013838499) (lf 12013838499)) (node (lf 130305886871749) (lf 891813892698193962) (lf 130305886871749) (lf 130305886871749)) (lf 25233924184) (lf 8265060184905422045248)) (node (node (lf 130303739125925) (lf 882782497342226444) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098997070629994644) (lf 8560199085085080240196) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3244303) (lf 138001058463756))) (node (node (node (lf 774704907479523460) (lf 1130507971483648042) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96114251527134608856825886) (lf 936849887629803542) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1876069) (lf 3424633)) (node (node (lf 3959660571) (lf 7674512142180183867400) (lf 3959660571) (lf 3959660571)) (node (lf 15436669122) (lf 972878685588357156) (lf 15436669122) (lf 15436669122)) (lf 893029) (lf 7084324429206577840156)) (node (node (lf 94569074278532) (lf 7231979435594699227144) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 8191246178216592326704) (lf 7449747535) (lf 7449747535)) (lf 2089211) (lf 9371954907919625748556)) (node (node (lf 3154468903) (lf 828759097855049740) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 8560289168072744091736) (lf 8120967257) (lf 8120967257)) (lf 3244331) (lf 137998775877654)))) (node (node (node (node (lf 1335443) (lf 1130507970409906202) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 738671705165398036) (lf 4362477613) (lf 4362477613)) (lf 6510321693) (lf 3547567)) (node (node (lf 5435957257) (lf 138003608961118) (lf 5435957257) (lf 5435957257)) (node (lf 141300197744825) (lf 8560172040397571784730) (lf 141300197744825) (lf 141300197744825)) (lf 61029942616103) (lf 112160655638556)) (node (node (lf 1302559) (lf 882780298318970888) (lf 1302559) (lf 1302559)) (node (lf 5973352457) (lf 7969786164642314584102) (lf 5973352457) (lf 5973352457)) (lf 1144045712428351662) (lf 8265060173910305767468)) (node (node (lf 7046832167) (lf 8191327221019652587528) (lf 7046832167) (lf 7046832167)) (node (lf 6510223377) (lf 936857586492899398) (lf 6510223377) (lf 6510223377)) (lf 9445881521099734106334) (lf 1130480481410842632))) (node (node (node (lf 13221568645) (lf 138002265882656) (lf 13221568645) (lf 13221568645)) (node (lf 20669825044) (lf 7969741118750436147220) (lf 20669825044) (lf 20669825044)) (lf 1144037465621381278) (lf 3391835)) (node (node (lf 10403094675) (lf 1130534361642156102) (lf 10403094675) (lf 10403094675)) (node (lf 15235342531) (lf 891820483057057824) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394310) (lf 1523770)) (node (node (lf 999903581552459926) (lf 8560027915313891016712) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13826089154) (lf 8560181054193896308774) (lf 13826089154) (lf 13826089154)) (lf 1728691) (lf 8412580091001303466042)) (node (node (lf 102266259726498) (lf 7674512144379207122956) (lf 102266259726498) (lf 102266259726498)) (node (lf 1531274456747122708) (lf 8560172060188781084734) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 3350935) (lf 1130525561388253192))) (node (node (node (lf 1155085) (lf 134702523793446) (lf 1155085) (lf 1155085)) (node (lf 1126004372998078634) (lf 8560226080294565445652) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 140752589668560) (lf 3457387)) (node (node (lf 116558702747794) (lf 6124949611188743929864) (lf 116558702747794) (lf 116558702747794)) (node (lf 125908377182341) (lf 828755800930730020) (lf 125908377182341) (lf 125908377182341)) (lf 16644907236) (lf 1736788)) (node (node (lf 15235080355) (lf 7674638242969750470664) (lf 15235080355) (lf 15235080355)) (node (lf 114912724033677) (lf 891813893100847152) (lf 114912724033677) (lf 114912724033677)) (lf 136905775456473) (lf 9371954901322555981888)) (node (node (lf 130304007577741) (lf 828752500785184780) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375923735) (lf 8560262135479863541828) (lf 6375923735) (lf 6375923735)) (lf 3195157) (lf 1130517865075179532))) (node (node (node (lf 647215) (lf 1130517867088445482) (lf 647215) (lf 647215)) (node (lf 140200686117039) (lf 8191210135125922136086) (lf 140200686117039) (lf 140200686117039)) (lf 13134568224772871192612) (lf 3187075)) (node (node (lf 837756402579759250) (lf 6124994647185017716744) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5973270597) (lf 7969876235535350530084) (lf 5973270597) (lf 5973270597)) (lf 7315693613) (lf 94568469331996)) (node (node (lf 1026915284114751620) (lf 8560145008904202862600) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 8191327243009885143088) (lf 6375989319) (lf 6375989319)) (lf 2105595) (lf 139651667968076)) (node (node (lf 7449468967) (lf 882806691430170636) (lf 7449468967) (lf 7449468967)) (lf 16644776148) (lf 3375413) (lf 1130500273559961622)))) (node (node (node (node (lf 1089541) (lf 1130517866014703642) (lf 1089541) (lf 1089541)) (node (lf 864788446912544912) (lf 936830091722489876) (lf 864788446912544912) (lf 864788446912544912)) (lf 1826911) (lf 3457357)) (node (node (lf 9731940489) (lf 1130512370872401982) (lf 9731940489) (lf 9731940489)) (node (lf 1153027620231119024) (lf 972867685371379744) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 128108608643271) (lf 126454307012636)) (node (node (lf 6375612447) (lf 972852292208558088) (lf 6375612447) (lf 6375612447)) (node (lf 12101532535098593280008) (lf 891813892429758502) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 2056437) (lf 116559775957036)) (node (node (lf 7046733833) (lf 5534689831825006821388) (lf 7046733833) (lf 7046733833)) (node (lf 123159329751244) (lf 1071965575314260038) (lf 123159329751244) (lf 123159329751244)) (lf 17249067257) (lf 137997836353544))) (node (node (node (lf 11074183301) (lf 1130494776941264932) (lf 11074183301) (lf 11074183301)) (node (lf 1573049) (lf 855785094202769428) (lf 1573049) (lf 1573049)) (lf 53332689952801) (lf 3440993)) (node (node (lf 12013723795) (lf 1130531063375659082) (lf 12013723795) (lf 12013723795)) (node (lf 5167947843) (lf 972886377069330464) (lf 5167947843) (lf 5167947843)) (lf 9076870068535266164902) (lf 126456722931776)) (node (node (lf 87046201075363972919820304) (lf 7231871349203642138632) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 42336231399437) (lf 8560262118987189125158) (lf 42336231399437) (lf 42336231399437)) (lf 2007253) (lf 112162668904506)) (node (node (lf 24741897609229) (lf 8781316788803793485836) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 7969930293024530235454) (lf 119311307530437) (lf 119311307530437)) (lf 3178765) (lf 1130484879725854732))) (node (node (node (lf 9887797121271134814221) (lf 1130512369261789222) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1564735) (lf 6125057705276382412822) (lf 1564735) (lf 1564735)) (lf 843875) (lf 3482023)) (node (node (lf 1237015) (lf 5682263782215928414216) (lf 1237015) (lf 1237015)) (node (lf 1026937276495052932) (lf 828759099465662500) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7449894987) (lf 126458870415456)) (node (node (lf 1351717) (lf 882806691161735176) (lf 1351717) (lf 1351717)) (node (lf 936861435992506508) (lf 1044936280431722544) (lf 936861435992506508) (lf 936861435992506508)) (lf 141303956185273) (lf 9371981922920320254016)) (node (node (lf 1062946280693907596) (lf 8560027917512914272268) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 729173) (lf 8560226107782356140102) (lf 729173) (lf 729173)) (lf 3244315) (lf 1130488178797658132))) (node (node (node (lf 1695889) (lf 1130507971886301232) (lf 1695889) (lf 1695889)) (node (lf 864796144299262110) (lf 738675003700281370) (lf 864796144299262110) (lf 864796144299262110)) (lf 130307497681093) (lf 3416479)) (node (node (lf 102265185853586) (lf 7674521149379438624776) (lf 102265185853586) (lf 102265185853586)) (node (lf 7047094343) (lf 7969885242734605287460) (lf 7047094343) (lf 7047094343)) (lf 15906480301) (lf 112160655638556)) (node (node (lf 385063) (lf 7969876220142187741192) (lf 385063) (lf 385063)) (node (lf 14027448519) (lf 936853188446388286) (lf 14027448519) (lf 14027448519)) (lf 2089087) (lf 139652204838996)) (node (node (lf 12819243183) (lf 7674728317161321299980) (lf 12819243183) (lf 12819243183)) (lf 6241738779) (lf 3506485) (lf 1130512368188047382)))) (node (node (node (node (lf 1409392645) (lf 137999715434528) (lf 1409392645) (lf 1409392645)) (node (lf 105564995960976) (lf 7231862348601457147924) (lf 105564995960976) (lf 105564995960976)) (lf 1040479) (lf 3375445)) (node (node (lf 14026940553) (lf 1130525565012131902) (lf 14026940553) (lf 14026940553)) (node (lf 1597507) (lf 101166210138144) (lf 1597507) (lf 1597507)) (lf 131407277777063) (lf 105564659515436)) (node (node (lf 4228112407) (lf 6272631650169745866760) (lf 4228112407) (lf 4228112407)) (node (lf 630859) (lf 999900283486847014) (lf 630859) (lf 630859)) (lf 2023651) (lf 123156845821996)) (node (node (lf 10994520702001000833058) (lf 6124985642184786214924) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 123159329751184) (lf 999913478834339920) (lf 123159329751184) (lf 123159329751184)) (lf 17249018049) (lf 1130500272620437512))) (node (node (node (lf 1122313) (lf 1130507971080994852) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 999900282278887444) (lf 1531963) (lf 1531963)) (lf 12986944727638820388896) (lf 3391845)) (node (node (lf 7748434236364146507923) (lf 1130534362313244752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6778691653) (lf 1044953867785797664) (lf 6778691653) (lf 6778691653)) (lf 860263) (lf 123158993305676)) (node (node (lf 2885984291) (lf 8191102041038283653128) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114897932) (lf 7305703380186586021930) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139654621749478) (lf 9371972912422530613306)) (node (node (lf 97318390292645) (lf 7305604284502109274124) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098997070630109380) (lf 7969885260326791331908) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293453) (lf 1130493675819008012))) (node (node (node (lf 95118293049477) (lf 1130531060959739942) (lf 95118293049477) (lf 95118293049477)) (node (lf 8523358271) (lf 7305703369191469744150) (lf 8523358271) (lf 8523358271)) (lf 15369789635) (lf 3539315)) (node (node (lf 1237138) (lf 6493920521460625080328) (lf 1237138) (lf 1237138)) (node (lf 843847) (lf 855785095276511268) (lf 843847) (lf 843847)) (lf 1630363545496207434) (lf 139653278580836)) (node (node (lf 827429) (lf 972878683709308936) (lf 827429) (lf 827429)) (node (lf 1695823) (lf 7969876242132420296752) (lf 1695823) (lf 1695823)) (lf 9445854497302812360888) (lf 116561923440716)) (node (node (lf 3288719403) (lf 828755799320117260) (lf 3288719403) (lf 3288719403)) (node (lf 991321) (lf 8560226109981379395658) (lf 991321) (lf 991321)) (lf 3211553) (lf 1130500273425743892))) (node (node (node (lf 113261375897744) (lf 1130517867491098672) (lf 113261375897744) (lf 113261375897744)) (node (lf 1144019871287591070) (lf 891797393312579610) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 130307497435301) (lf 3539325)) (node (node (lf 15944730714125) (lf 828747002958528520) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047012361) (lf 8560226089090658467876) (lf 7047012361) (lf 7047012361)) (lf 8523735119) (lf 125354795368476)) (node (node (lf 126455515504802) (lf 7969885227341442498568) (lf 126455515504802) (lf 126455515504802)) (node (lf 14966972619) (lf 891820490707484740) (lf 14966972619) (lf 14966972619)) (lf 210015244501054) (lf 136354475212896)) (node (node (lf 16040452267) (lf 8560226075896518934540) (lf 16040452267) (lf 16040452267)) (lf 190221686226970) (lf 3359035) (lf 1130531059885998102))))))
set_option maxRecDepth 524288 in
private def p25727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x339e292851d0632310468584b90926339a66dc5250a3a136c3d48c410972336a2d6c5690ace06c465b84db0f52324c65e85ac9a3715a40fe81ab196e07146894d1990da31044354d178656340c198801900a5344e0c3818d0f31207e0c3881e9a2304a40704d0b8f5231043d345a5912631f42b485670b4a04a4140807d03fa212c06d8011065e34422d2cc7d1a161fac2d281131041342e0408d0a8b4b31f44498d0f03ca01c42e185a50bba344c4104d1580560122689c5690ace09e414181390866109c20c885c9a23136c42c4d0f86da0dc4686c8591882215a685c08d010e1e6c64887c09a13159c1e7843110b9341e1148c5b048917fe34185fe999702340438ccb19261e3a682c07b0501340e620832b0f960d144544d01845233fe305854499fb044c08c880299f7216424988a699f319c42dc4c078a2615b460386588b6b16d42bf4cf78066019a67ac6710bc933ce1c18ce499cf15a46734cf180e2014c677c5c30cde16da676c02900cd33ae2b4874101ce1c02674c0290056042a649c375192517361b68371114d16be03885af0b99171e2e3807099cf06743a04ce58ace10c2671c00f035d33860fe81ae99bf21f4620887a99b7159c66d872299bb1b8427e86e499b713f43934cd9988222aa66bc02d008d335604a8367042116b62d683670f55334e015804299a30dd403f4ccf87f221c263ec20118e631f2666c56f0ad2159c14e82788bdb159c3ac84fd0ea916b60f28ccb042301c42e582110b5a17b2665c095011a1eaa63ecc7d198b08040be4c7d840231f4449800f0026326c664807300f604b41978cc5001e326c0058ccb199a202c44083f910f9176632985d8999b064c26d80430f51332e402884707f2210a664c2011941331e26d87f8998b202464bc87107f221b263ec5691989224e2b8856918fa325c644820111260754662c14b035d330e1418132997f15a42b3828d04f1322664b8849191231ec4308189197d33060fe8280912715a42b38892997f32443d94893912609e265ec28304f132ee1008280997331ec0234c97991231f40e58885006631ec63a8c9710c132263e98c7d196e20d404281f7197221d465d8cbd025a0494461881d01fa32046448ca300e2079c0be8860997b31f465b81f70ad2159c65e4cbb98fa32dc0fb85690ace32ec65ec89304f932ee0078c9b103a004c65d4cb998fa32dc0fb85690ace06bc00780131936207465c827d197701ec096832f11860fe445c4cb998fa224c65bc5710ad2075c0ed81fd196532d60ed8cb3828a06ba658cc4106920d1445788a505da22fa657c37f086132b62ee813498e315bc2b4856718e132160388c850bb932ae2b480f299530a040fb829c994f01cc10b4ca580e2328e2e185a50bba106409a4ca18ad2327e2b38280993b025c0214c9b824a318a64bc18d192d326605680da992f010c3d945cf8bbe19c42e74c7d992e15a42b3828118fa08040fb8861110a061c0b48848992f04b409481251186200440e83f9117231041e788ae91270a344494c958ad2322a649c3450655324601480428c971a1433b864a991f07dc04c821a991b15a46434c8b83fa06aa0b4c169001605c2644c10f0ad20444089881d1002321e05a80f6990b19bc2e14c838062019a640c36f06d631fe4578c41117131f663d8c7d040207dc4308885031a31bc3d94c7d98f615a42b3827918de1ecc449828d110a06340c9886118e62122637cc6f008531ee2b4856718f301cc63bc075050131d61008c73828605f2638c075013a0a7413e4c6f8ae2149428b802d005e121a636c5670e4d31ae15182e698d30034009816698cf00bc02246818afa16d634085b50ce719cc2b64c65813a086a631c56901ed09ee1c1843084f309ec03c827898c301ec13e4c5b98b617fa62fc14d029e14c22d9c5b30cd9317629b85748c1719942f8c6770be116c633385b10c160a1a2fdc6830bf5316e34185ee986708ac2f9c56d186617ca32ec65d0a25188e334862298b3159c29c85908c5b1a0c3164c578ad2094412982230351315633485f298a7016c0844c5183fa069a627c4f305920d5231bc43b0743199c3348636872f0e5c03b83a0989b165c2af4c4b84be08ca624c3d70759311e004801105a5051e0a3814504a931161288255028a310e0fe81a898830df4155832e987f30fc4c482f712fd15962ce8564987f30dc4c682fb12f930f6065800f02d909562b48254987701cc03b84289873159c2cd8574986f0c3417a898285cb0b9461ac497094214c2619c6690cf105260a381490a6130c63d78c2f86fe0cba616c539084d30ae27b872098530e1c03f4c2781660e9a612c53b0ac5308e2998564984314cc29c8560983f0de41cf4c1d813a011a222c4450ae9306e1bc839f00e610b260cc7a907f21eba60bc5a10ae930461528c1088570ddc15182e4884f10ac03d8426982b0ddc1cf4c1386f210b2022c09f008930461a0832786ea0c9a607c37705c5303629385190ae9302e203831f09d230261fd856d0c5a301e3418672980b07fc0d5463f8cee18fa601c5270a32300627b857497ff101c18f83fe97fb100c1fe4bfb816602f40834bf98a8a15f45fbc66317eb1a0c3404bf3817a03c25f8c20302f92fbe1ee83d90ee12fb626383e70a912fae1d183a5002906160a581fb03092fa6201841907f5) (q (ReplayFast.packedGroup 6 0x43c04581390f8e04b40c684191101203601b80ca8f8f04b465f888f0f8e062441e47c7842e2034045810f00f635ac3e388650266328c0f385e300e2194c1b2836b06de16f468b88888fb7035c10b812f1ade022c03c889d100e214c6cb87c11b3603e407d87db0fae36646ca8853109607a40d8810f109a36744308d0f0421367603d807918d936666bd81c51b31366e6cb87c1042e201c045810f00f215a46c98241109606bc6bd81451b33347c4264d97842e201c6b7808b021e01e42b480fd0266364c2f182410ca6212c2de81ab036200640284d95821e01ec03c85671af633dc425883703d2090409f8d9301f61f6c3eb81b1033e14342f288610ce2343c6b84d938156363c0744d6f8ace15a414182791ade2276118889c9a7301e42b4813d028234e244ec0d7042e04bc2b3889c9b230d3c034489d80f6109c6c9889b088222741e683091b21364e03d82f9060a364644b8d5b1129363e2b385d50ce2177c6abcd57026935be14185690ace09e4429825904be1ac2686c01901fa0142460c8751ad6212245bc1e903be21da3f3c07b00f2159c1b4836d1156230c12dc4ab0a21085e12d8127042e21746c588470c3a21c403d8079032e05f4460801319020cbc46185b989b622d212dc217024a043c03c8569116e35bc42988211a1a34c43f3884b1a6606bc0d8800f028a03d441b80f904b619c42dc80510f8235ec0c9884c84b717142ef807104b604ca3f3c21700f601e42b387e710b2136c28688609a63006400d87c11a621f6a3f3c2170fce31041e78856998707c443a48b78fce01e466188b718e636364218c41079e210245bccc30fce01ec03c817d0306004c1978197116e12941e788a6998718743f380791986136c6c58839032e060c43984a5079e21aa6c5c07918e5330e3f3807902fa060c0a183cf115a22bc42484a5032e2312456c4ab190221040cb88ac8fcf085c64687eb0c3a1fb43fa87f909b6200464087ff0fce06643f747f580f6310419787f7054a0bcc3fa4c8180f601e42b3849f0a211f9e64682170fd618743f6807b00f2350c6aa81830fd2004c0cb832f0ffe1fe424f84db10011f561b98c808f7320bc620882c842f049c092807b00f2159c10b8231113e06340c48877107e35ac433850d1142136c44c8c41079e225a10bc125191a085c18ec18d1a7d085e6468cc30f72006409387fd1b1604943f981ed0fce022c087807900e2171433885a70b8619bc2ee85b700e615a40ba831d01ea03e40998051050606c410b431d991a1f9c03d8011014a02bc19780070faa1fe418e810100a5330e64681270ffa362c09287f303da1f9c045810f00e2170c33785dd1a6206243f48cc319ed362e1b5836f0ff231043fb4d8986d601c269fc87704621fba661c0f9191a043c3f487e7198634fa659c5670ad207dc69045e98c6617a241dc569107632cc4314d839b0620726b5c1451ad5361e03e839e9b0b04ac06e4d83848221d26c0c32f10f935fe0a281d69afb0a3410f4d7b8ad207040d54d7983f214326bbccef00e135d601981c51ae705140b34d718b8a01c26b7c08b104135b62b3856904f11f1e07c80fd19ee1f1a6b5c569037e06b26b4c23d0531359e12080e89acb09040cf4d63880610641fe460780f2181a6a4cd4900e1358663180af021935362b48009006e00cc6a64d5f83e606ba30ec5691ab1180633b86008c0f01cc10f45c18c3a181c2e04d5d86ee356e15182e28b7f17a431985be99ef02640e58cf68b5f16bc30e4d59829607ec0d74d578866109a6aac1f502f9354e2a28d518ada199433b86749a9f00240148d4d821a03d26a5cc85026d352632985c89a8f01cc6694d45815a037a2d9c5b30c4d350e0fa8c729a83061c41f4d3f80f201cc10b81cb021918be33b862e8ccf19a43334d3d8b9601c2310c6770c4134ee19788989a7306bc4334d37883a15fa69ac89906da2282699c569035a06ac007807918c532360918c8c9a6315a4057810301e9091613082449a5f159c1028d2d86f61432695c80909b62052638c07318e132e60168cb89a5330643ca4d278ad20a02666c567070e14320b8c17104123332692c37b00fd348e67e82809a1b0dbc1b58d0c9a4304941404d1f832620da68ec09719d905c60b882090b4a34742b382050ad2341268ec171041216941028c6d8ace14323ecc0af19351f5e0398c828d3b1a743eb87b701f61eea3ebc10101fa1f5a34ec7d9100603fc3de417182e231b41028cb90012326c0c3869c9973159c0218bf980ee143234ec5690d3a00b4674880501ce1a2a0b8c1710012326c0c68d130f2e00cc01b81090f1e1e44080868a82e332e464d8c6d09f6095c0c6818f1a261e540b887b08d53159c28441718a2e159c2b485270d561a745fc80e70d521a2c2ad810701a205c423e83be99fb01ec2864cb9801e3482636c5ad1a3e32e40878c8d112605cc64a85250a3a347426d8c6d09fa33f462084b90e4533f641781130ff132e60878cb90012036c67e4d1f8b5a043c68f8cfd18c6003c0048d2182ce344a67eccfd0fca04443f34d1f8b5a043c2b38569191a0a0403e8d1f023a044421888329a3f06343ca4d1d821e208c0888113101232343f645ad841216b463d804a9a3700b40244ce7988222c466dc09f009516b644985a5031a31f468d879d0b5a336c67384db0f51) (ReplayFast.packedGroup 6 0x4bc09681770c3a14442048cc31b511026097812d0a2203e420485b889a71fd441a440988120a7c2698c7f09ba135460345b982ee187408780710b8619bc2ee829f042201e4433886b1a32362c67b8839032e060c25288728a2303e414f821102ee01ec03c85670a22096c41680fd0f9633dc456412f853e085c0bb861d021e159c2b483630fce1f7409787f1112607ac03885c30cde17742dc8827197a20ca413c5b902ee187414f8363042e1f7409787f1112607ac3f3810f07f2209c6208ca5105d209e14f810f194a20b22dcc21702ee187414f83630fba04bc3f88893104e16e4455482781ce03e410b81770c3a084414f87e7021e0d8c3ee812f0fe2224c0f580710b8a19c42f283f9104e310441787f901f603f43f187cd19ee1f5c0d88846904f0fe4073807b0ace15bc2b4882d114e03f46818419083e0e2c227873c8fe308440bb8217025e32fc14f807b00f2096c44347e780f601e463687d511561f9c65147dd82ee187414f8363025236743ee88ab118616e662085b88fbb136412083f918fe1f1e2bc85670ad21ac226cc897113e310426c4363999e346214fcd831b1a223c3ee810f053e0d8c09687c71b261fca1b1c88f06c6367408787f11b4e01c23f8c827053f039414f812d0fe13636073888f0fba0d8c6ce81770c3a043c6c680711b4e04b46d4c86703d622826d3c1770c3a085c097889303d61fb46d2c3cf10e136363ee810f0ace170c33785dd104e355e6ab87c6904f170c33785dd111e084410b810f0ace15a40978cbf104e32f665e8132911f1f746ce81770c3a04a443388a1111e136c44c488f8fba01ec19782f3054a22523f8c29f0252084465f87f1079e223a14fc0f90fba0d8c6ce821102ee18740878867114220a40f580fd00e21f242e28cf70ce220fc2d3829e8fbb1f746c14847833e04fc424884709b636326c1cd9d042e01ec6cb8d7d9afa0cba3eec7dd1b0605dc30e8363021e367466180710b8a19c42f285d5042201cc03c824101d200140cf81b104351f763ee81771b4718746d0c2f910dd367e198832a9b0710243ee81770c3a367417c88bf09a621ba640c2a5065d1f760bb861d06c6043c6ce8cc300e2170c33785dd1902365c6cf886d1046362c3ee8809199d1f760bb861d01f203ec3ee80311b0621a617988689b3f36746408d9702ee18741b1810f198601c42e286710bca09046d0819f0362367a6d0c17700f204f40be4d9f8422366e0398079043536661e787f89b2f05dc30e82171b2334ac40e4d8380e63642404c21702ee1874404810f1b05362e0bb861d1046085c404810f0f8603f41fc88711b0704ac3f68d9304b204ca661c1e91985320603d832f002605dc441c07902f90d8e6ce82dd02ee187410b810f06e20dbc1b185cd103a21d444988c3117e324c450812b0fa6090441a880101fa364a415c7c7106508460bb807b00f20844415887718fa320412d888305fe21ea69dc4db1109096e2b3825a9057085c108880b02ee18744318241021e01ec03c8571104a20ac440812b0fde364c07c80fb01fa1f7c3e28d8b03aa1f5a415c3f910fa0cbc009817c842301ec03c85670a1a084441a81770422187441184db00f620bc620832f105a0a944154ca3988222d214fc1770c3a219c03d801d027e001c14f84db1a7508462b7817700f6159c03c850d18fa0a6c30e85690422083c3ac8733033a0984433421182ee187403d856700f2143463e88a50ade0a6c10b810f1946159c2b482110eb21ccc27f8d831141328e14281770326328a2e6c5cd115e0da445c4d95913e04ac3f94d818b8601c2687cc931131336614282410e0d328e6c5883e914b22dc0f1886682ef01ec03c85670a1a05da1b2c883093a21ea0bbc17702520d941fac3f503de07c442943f590c207b4450436586ca0fd44618217103a01ec1fc88b918820cbc45782a510770bcc45243f586ca0fd441d885c9113336445a483b907621c403d84db116a310419788ab054a0bcc451483b80f215a40d781450312211a1fac88907ea36046518d0f00f206340c4883a9b03085c6b743f59112085c1fa8d6f900e06344054889842e01ec44488071ade34ac620832f102635f6152881185e620426b7c2171a1b35ac0c48804911305dc03c856907ea222441181af001e037a444c3731112043c03883f51946170c33785b700f215a41fc886d035635ec0d88d0d0f99343e1fc8858994701ec03c856906320cbc00982a5035e21a41798d1890570bcc415489d85f2225a26cc3f911310fd61fa84d389b2134c603488980f2022c0468083011e20d441287bd106235ec64988230feb136c417417782ee0d943fe82170fca1fd43edc3f90ff10d960bb812b0fd605e409581770fd606343f78d9d042e1f9409687f303121fa46b587ed048215a43a085250a3a200425c84db18821fe20bbc365046205da3dcc36d06e21ee20bbc1770fb620a241ec0790a191f6e0bb836500e601e40c688271afa20923e3c12d1051196e33b865b0a251696171829f000d0d9641081779ade1f6c0bb8365197e21421b2c7db1ade05dc03d80790ace213428685a482ef04b40458217021e01ec3e3883d0bc2178c33086530b5217241b2818d02ee05d44058881015601c4003836b053e36021b2c08b021e01ec00c818d02ee220403883cf06ca0dac681887c907b))) (q (q (ReplayFast.packedGroup 6 0x33cc45385c50ce2169c2e1866f0b6e21043e5801d0421039603885c50ce2169c2e1866f0b6e1efc00e818910b21f0415080e48f7f171433885a70b8619bc2db88430f7e0a8400c80e581ca01423eac06f0ace1ee43e3c27b10d51ee6037856705f221bc3a2c3790861172e02b84d90b95181667985cc8b9721d430e88610c0a172a382c4410859181643a861d10c20624460451183c607b442644d98ace01bc10bc3870861015e02b8217188222ac17982f91146304445d421780ae085c0458832863707cc6bd42178f72015c46188b5042e227c18d806f0ace15a466042178f72015c46182170c3a0c6a10bc7b900ae230c10b831b89b621c210bc05710ba1ee4461836d023607c40388217031a2202133c4d7180d085e2e286710b4e170c33785b700ae15a40f98d7b035606bc3e881b1027a0064108cca500a20c6c072c0e5000d015e3dc806f0a22015c3fa821704ce022c041808f042208044048c7c84cf015c3dc85110fea085c1b181eb0faa047403885c30cde16dc1338c7d10ee136417c889b0c0a0842133c7b900ae14443fa821700de07d44504217823a090410b81f50e8a085c0fa8704842f099c041808f0f8e085a133c1e90336099c382c7c70faa07a403885c30cde16dc62088af110a0be410b88bf0c0b06d41ba8d9f1949099e3ea80710b92194c30287050af2099c1418571043e02646a181d904311fd63dc851100ae1fd441d807d065e0a94620885503ee21e242ac4d905e6225241dc07d065e0a9462082410ace15a4456883b115d20260bb88308feb20242888c4118fe1fd417c88691822215263fc8090a2201bc450c17710d2310403785670ad20be4443c89704fa0a34443486980de159c2b48281113520263dc851100ae159c2b48241115a2022423c2a501320d72404ccbd0e0b3104457806f05f222fc0bbc375014201fa02bc06f0ace15a402b81770c3a32ec433417780ae05dc38281fd03e6214c3e2c18d10ed1c160bb87b900ae0d8c288806f0ace15a4651870507ea07940f7827d109a0a3442847058ad206bc009832d06620cbc1ba81ab03621474620852509721f5408e80710b8619bc2db861b194a32841a480650e0a106c675839110b6124c4544363912622820bbc05710ce211c02b886703ee21ca02bc51118fe01f419782a500ae1874434836280af144463f807d065e004c0ee856902ee07cc0d680570e8b023404787c5192621fa02bc1b10f72144419782a506561f5408e85670ad232f42bc87050716324c3a280710b8619bc2db832b0662039c02b8d170f82124c40447058ace15c42b4835d00ca32c42b38704997b21842e5c18d110905de3dc836310ea0be42e5808302ed31fe2888ca318fe18741b18da3182221a2651c06f01020234041808f02ee01fc1ba887f1af61f3a63fc7b904ae0fd42888c410faa04742b3856900e2170c33785b718fe15e42e581ab035e004c197832d06ea328c658c0e70e89329600c805499470cc40d880710b8619bc2db856700ae3284032870499431f3c17c87ca8b9715e43dc87d5023a095c1fa80710b9618cc32a83631096124c2804c7f8ad221d40d581af0362004c0a2832d10920cc4658801d00aa1f4a404c0710b9618cc32a85008fbb01dc10f47d79172149428e85670ad21f72288c7b907f214443eb886d1012226410081f70fcd1f7625c8cfb0e851f5e30e81f30fcd14461fc87b900de159c2b4851110da1f5c3ee48ad8af21d12447c8b10ace15bc2b4844f105e10dc39e480987f21f5e45c82410f8d14462b485108f731f5c44787b90fae2024447c1f9040622040c6885c9013159c28687d7101222ea423c06f194120263eb838505f222aa3ebc8090fae080c0fc807d07f2211c620832b068221e642a87f48f8b023404187c490ab0bcc42a818d10f121ce431818d1095211e10181f90fcd20e617c889a90131f5c10181f907f21f9c6208809105b216c413c18d10fd202617c87f590ae1fc60c6887a8fcf21f43f1c18d10b11f7614088988faf159c69687d68fb706d466c47d78ace16e42b3850d07f222c41c282f9114d144630e81af028a14423dcc37b18d9179e0d981708b730e0428645a9840a14322d2c1ff035e004c1c0832e8a2321640c4884289ab07fc0d7440985f222c214fc8c3079e200210bc7d3192622fa108c89f11361f241fc8d0e82ef21c43e1886f07f2324c436406f80de022c04187bd011e20c4649882f02ee18744118d9d09b620d2037c177042e01ec03c829f00de204c620825b1b2d04be3ed87fc80df0a7c0bb810f00f601e4097812d025601bc2d2851109aa1024620825b1a6a09042d48d93042116a6400836d0ff11026095812d053e05dc30e810f105a363c20444d58c3a21ac12d84d48b4b16940f481eb112e096c45045a58c3a219c435825b19851446037812f025604b414f81770c3a043c03d807900e2171433885d50812310412d85110b4a03a40558cc710011696097806f0a22170c33785dd021e159c1208d568a23170c33785dd025a05dc30e88671012208a204c7f710d6225c0558d6680df10246ce806f04231ee441a406f82ee187414f84d500de039407380f9042201ec07d80fd0a220d9c1b68d030fc61f344538cf70fae210c0d8801d027e067c2f386610b521692288c32118fd137633085a889ab34641b688748813) (ReplayFast.packedGroup 6 0x74052806f0ad20c8c64680f700220cbc17c83750ff608c442d40a5814a084430e88410ad201bc07b8011001e05dc14f84d9114d0a7e05282110c3a21042b4806f01ee0044007801d063a05dc30e829f09b621ac26cc17d00fa0b8a14fc8af0332231413dc4a505cd08460bb801d00ae01bc2b38323191a084408f812104f61fda108c01d02ee08443f18cde842302941fa801d064608441908d33036201bc65580f91032323403885c30cde16dc14f818d1a6201443e081c51a3d0a7e3f782311099084640887fc82ef029400e81770c3a21046468819063a1fe4420806f05ba17342b3829f0fbe0be426c821108591f7e03785670862330c03885c30cde17740378cab01f20de46d084db106a1ee61428132853f2104646886906ca369426d829e86cb1fb4400431d90fa34ec4314177814a00741918c8d0ad201bc07b800f02ee1f7c00e8323191a0c720bbc56900fa1f82052c1770f7e00740bb80a50f7201bc2b480f700220d94426885705d612740cc885e86cb00740bb80a50f7201bc2b480f70022063400e887b06ca0baa3dcc057100e159c41340a582ee1efc0bb87b9105a007440c8c6d03fe02943f3482d80ae01bc2b3843102412066045808d1049029615083690a2201bc64680710b8a19c42d38873014a1f7e68487ea814b15a403780f7015e02940a08007003606343ef47b982ee1efc00e832380ae35ba0bbc01d00de15a403e838502ee03dc007832310f606340be8856864700742b4807d00de05dc07b800f06f60c8c0bf849f0f711f3e45b88a510c51ee617c88bd033221fa191c01d06f60be4416417780ae0dec1c2881705f2204a00ec05700de15a4191801d101e0d8c07b801102ee136c44c8c41065e225c1ba883882ef007440c81f310cd0076191806f0ae200743dc861d03ea21540bb884107160cac19788470fe11ee600e805700de15a43e787b918820cbc409801101ed1ee6191801d00de1ee442a81f3191a1ff443c8811991a136c40447fd991a023a3e7c01d00de159c218801d00ae01bc3e7832f00220a9463188108f9f0c8c00e806f05f21ff43e748699b3222d23e7c05700de205c3e788408ffb323442a81f310121ff404783cf198d21562b488689083015c6c8401d803a210403e83230c3a221c0bbc05700de205c40e81771a55210602b801d042201f4191806f0ad2210442a8c8d01ee003c0d7889b188205dc4544855902e0ddc409421180fa015c037856906f208441bf8817116203dc26d800f035e21ba420c01d00fa015c037884102ee205c42a88ba90830c8c03e806f0ad21ee464680f7001e1f860d7889a8f73015c40e88071a1a34aa00ec32300ae01bc2b482f90f720484420861d19861f8400e484180ae0be43dc812106460fd444e47b980fa01bc3dc8cf306fe210426d88a6913b01f40378569003a323407b800f035e226c620885704621fda44dc809011e136c43c408f900208c4430401d811e0d7c03e80570ad2204c40e8c411a5620546b5831b035620143dd81b100e2007419a8cef00a9221e2b4806f0fc11fe608f88010ff21fb626d87ec90f3225442c47fd90ba08c43fe4809909608c43f64323910a07e402b806f0ad20c8c407889b195603dc0578809070a2272434ccab01ee02bc404c88700fd0c8e2b381f9110a2024191850c9013022c04788308647015c1c288850646202402b806f0ad2204c3f0c0f7001e3552191c87903d2015c1c3812106be01c42e286710b4e0e141c0888510d2015c03785691026215c45380f702820c8c05280af000e006c3f0489584621fe243cc88510f1221e04c810c910b0dec204481980ae01bc2b4880f1032219a43cc40903f20e14420886980ae202617c88171012215664683cf0ff5210602b806f0ad2204c435881999c603da090c11f02421ff4646881890771294174482982360444414482786ca141a404c38706f622ea3fac06f0ace07dc69347cf81421f260f9807e8f8f026403f474190960c6c3e0427d8f920c6c43340e586f201fa02bc0570ace01bc21880e500ae0e0c1c3827d112e1d0443d8c7d0f7b063442b474180de159c03e856901ca015c1c1888704fb039402b838706f20be444d827d10fe31f40c6885a84fb01bc2b3807d0ad2039402b837905f2226c13e828d1115134e2b4874081cb03940458083011e1ef404688250f9e1f1c2698c9310611fc60fa807e8f8f015c1bf87c689a7102426947d59162136c45f47cf90460c6c3de47c781ca023c041808d00ae0de410888b110fe1f3c18d84db10dd039602b856700de32bc072425b8406096a204c5671af10396072805700de159c20487c709b61fc23e3c40900ae01bc2b387b908611efe2b385ca86cb06340c883648f730e0c1c388ae8813015c0378567081210c226cc2fd05f222cc22088b08813039426c84db00ae0de4204460580ee01f410d45cb8406143226cc05705f201bc2b3843104230de41c388be81cb015c072856700de32ba072c05700de1364302805700de159c072861d0f8e18743dc40e58b9607c408d80570faa039410887be8fe309ec45347bf80ae1efc037856704f6215a3dfc06f0ace09ec3f8421180de159c108884d0f7e1f2e03e84308f7f15a40d781451a3d0846037856705f210c41bc882681cb01c402b806f0ad207cc6b5831b035606bc0d8813d01ca)) (q (ReplayFast.packedGroup 6 0x1f4672414189b6219a09ec0951131039e04a83870ace20f4672409587f2227a047c5670ad21ccc130875880df01bc022856f05360254047885910fa20bc14280e7116a04ac44a408f812a01e4022806f0ad20504095808f035604bc0e283f7027a13441038860827b34fc42640958ade011414d806f0a22046c2b3809510b221f445c882f050a04f407388b5053e21f441780910ace1f34084812f01fa01f4379842d09fe10cc6a540e7803a1ea445c85670ad215e439a80e70de633a464e8108827b21f441782850ade0a6c2b4886d026f090439940958ade011414d806f0ace025409e8141026e099c41084310ad201f40d581c5103d099e2888567050a099c21888610a4a14741c184b90bd9099e142811b0ace099c14fc4310ad201f41bc81ab0362071466a81871089099e2b384310ad201f40d581c5040f061c424414180de135c14f413d803a1e7c1fc8881026e00a404b801d008e1e7a09bc5670f9604be2b88569196a06aa04ac56f008a0a6c03785250a3a081c18e812f0636025404b807f070612e409b82410ad2136c41a82850e6504de43a8823050a17b204ac04500de15bc14d831d0ae215a40eb8109026e04f409785670e8a0114037856f05360c7408481370282144408d82670ce2171404a87d484cf09042f284db033e06d43e941378ae2075c288887510461f0c14280fd026e1b9c20184eb04cd0c6e00e87b301b7136c3ce406f80de15a40ff81af028a011406d885910fa061c42140db808a01bc0ff856719fa15c40ff8569035606bc0a281db001e007406d838700fe025c10b879e81b7036c2db4217803a344c3cd406f8ace01bc0bbc07b107904f641087db0f8101be022806f10da090443e85670ade0a6c4178285042e15a42b38735083e22d2037c06f06f6159c218812e826f046c43187c3104603f40438285026e178c1908d4880e31724038412f8ade011414d84d90156035e2b8856903ae333c06b83f910661f6c3e840d787f22202037c06f0ace0fe410b885c815700a464e406f808a01bc288856701ae085c04b811b199e09040a081770b8a19c42ea85e5033e06c4676813d01f203a4055812e82ef025443f8831117602446c4409586c201c404a8093104904f604b8ced1932041a06bc56f008a0a6c2b3857106b2042410b80d704820fe409e40d78ade113c43187c3104621c44378335050a10dc3a3406f8ace085c26c40458ad201bc03c810f01ae203c40a880703da36746c8881d1ad60c6c0d581af06da20143dd81b100160084022861b010a200a022c01d0f2a0cd4022881681af01bc03c801d0ad2035c3d181770fca219a0bbc0d702ee1f1206bc32310b222540bb8323117200743d480d700de01e42b4812b116a15e41b282410fca21b21b2c8b5003a1ea4447838b19cd0c8e03780790ad20c8c1b281af0fc2174a1b2c32302ee023e40484db011d0a86039804684fb01cc02541779b3a01ba09ec5690fa220cc45d80fd066a1bc206bc06f021e01ec20485cd07ea04f444c885306c6225c69c82a101ae1fcc05584db10ce09f46b5883f0042001c2d386710b8a01c41e780851055035e06b83f91b2904f6037813d10b2225403d8409117233ec28e85250972159c09588b50af21f5c12080e710da1c0c18d8108827b01bc03d84090a3a149425c807300f215a4191808f06ca066c6b581ab035e06c409e817710ae1fac4108741106e0a8405580fd0042021400384dd00a105de00e82310f261fa40bb818b0ffd0d961b284db10950c8e037807b081201e42b4812b09b208443f28c9680df01bc00e87e70f2901be037801d0fce1e8a037c06f0ad20c8c0f981ab03620c6c6b5811b0fc61fb43f3801d0fbe1ea23f6c0a106ee01fa3f3c3230ad207cc3f2c7e1035d1f7e00e87b306da1f7a3f1c569064607cc0d78d6b063606ac0d8806f02361f842e6801d0f521f7c26c80e5814203923f0c09d0fc1137626e85ba8fc3002c02147df803a1e6c3d587990f1e07b401083350112186e6bb805486470c8c037861b0f8b22643dec4db06c5186e0708879064601bc070836509b621821b2c23106c9174e00e879b04621e4a191c0e10645135e1fb84d189ae1344603406f81c201bc407880704621f92037c0e100de0e1467981f909b2170e04e807e80df01bc2e18897113e0f3c3f945c380de04bc2db823110b116de1fc812f0462217226cc01d1a510c8e4048866853f0fe4461421187f2136c461417798de132a026c02f0099029632985d280df0e1c204401d803a02940378cc8814b0294037856902ee03dc008832f00fa0842052c01d00de159c2b48cbb014a007410881fd040a0c74449887309b61f8a108c56900de327c00e4177864602963fa801c80af07dc140401d80ae01bc2b480a5101e323407b8011003a2264620832f09b2225a00ec057014a203c2b4806f01ee003c00e88530c3a219c26d8bf106c504861c387be803b00743e280a5803a015c0378567014a05dc30e87cf0242310418c805700de15a41088cdf1026023407b8011065e0cb41af837506fe0cc403888a91112170c337861b08320e42108c06f0ad20a7c10880f700220cbc26cc37506fe0be43fd83cf1175084602b82111af90a7e0378c8d04220cbc00880dc8423015c1ba82f9102d0486657812082ef00740528c41063205dc3de8cde82ef) (ReplayFast.packedGroup 6 0xff243ac10101f6270240fc81f075921ce01a806a8d0313ac27e868090e313ac0ce86730bfe090a0a8c15102a614c2437c1df1a7921b60a1817e90d70dac307486983322c82433c03110cb02640e0806a868f0d1c2ba4863947a0c1451c4861870a0ba242fc377073511be22a846e8f4b00ec3d2485d866a0ccc4d4485b8b3a216611b856090af006419a80528b7f06d42df4855861e0c145384853806e03422dfc0510b7e067a426c4ab02fd1cce0138732909707f403f4849817603da423c03b08fa05b2422c03b0029210e24384f309ea01b2420c123016a0372320c37d0c8120fe092824b03fa09da41ec4e104ae066c1274839839e088604c806a8433088403a8218906f09842a3883597ee15fa419c065021920c614e87ad08a120be1ea83ae905b167c2ba40d5815e03ba067c0d50012033a415c3bf104f14ac240482583fa09fa320c2ab05d50b6e320864c85a30b4400682da9047026c0354821806a0d2415282d2903f189c33c443d8836100c21e481d85920f1240dc5a1089120661648486902f3154115481584ae0942409c635087520462308014901f14d4150480b81920f12404c46108be0052403c40507fd20166a88542900705140d448019aa2151a3ffc45509c51ff60fe824b1a411fee00481668ff304cc3d380508fef00d403447f586560cbc152835c8fe700dc0b647ef820201423f6c087066e008c30d47eb8fd62d941848b5a8fd70bcc17e8b5e8fd30dec28547e789ee0d6a3f2c1f704351f8e02887a702691f8604e804c8fbf086c3edc07d07351f5e22084288fab0abc15685308fa707dc14687c28fa30a9c16947cd86ee0baa341c1cf0d051f2e219839e84b7096c0dd47c5813a012a3e1c0a1043d1f0600780ca8f7f002402347bb83f2086a3d9c0a107351ec609682768f5f09ac03f47ad83ee04b407247a1825a1e823d5c03b05a51ea609a80530f4f33e42ef47a5854e0b5a3d1c38305d51e861028c288f3f0e0c174479d8ba216ea3cdc2a30f330e0c17147978672014a3cac47d0f270b543c8c01302d91e3e0e88574851f0a3c2ba474780260b523a0c60f19591cd6220839e8e670eac0624703828e059a379c12d08511a7634e8276814b029400346f1820e019a373c14902dd1aa62d585ee8d3b08142c7468386a201aa33fc62d07f519f604d834f00d519ee23e82a985460b5a153c2a9054e14c22c3c2050b0e09fa33bc597184119d62ad84cc8cdf12ec61f4669806e30f2330c5691889197601b81668caf0c3c61b4655803a3062329c6690cb918ae334862a8c8319a4320463b8cee19d230ac6770c29174633085d08c1f19bc6c045f98c1e17e231cc63b0c7118c631d86308c4f18ec31346198c761862327c6570c9d185e32b86168c27195c30946438cae190a2d5c6830b55192634186488c6718cc32a45e38ca6178a2b6c67f0ad919e633e856c8ceb19d42b6465f8cf615b232cc6790ad9144e32f85128b57196428940078b56001a14fc111053d19c61bb883a8bdb14cc62645658a6615922f5c4f3185517962998c248bab027c60a44838a6a120a2cac5670b2916462b3859084a315a4128458f8ace163a2c9c5670b251576299855c878314dc1e044818a6a1202244c5350911121629a8484890f14d424343c78a6e0f1a1e1c53707850efe29b83be878b14dc1e2455f8a66157a2b1c5330ac51586299856084a715a4129424f8ad2093a021c3190085174e00e8d0a8b9b027c66b45c9803a1eca2e2c01d0f5d16de00e87ac8b4f00743d54511803a1ea227fc01d0f4d137600e87a489af00743cf44d1803a1e72216c01d0f35102600e879887ef00743cb4365803a1e4a1b1c01d0f210d8600e878e864700743ca4321803a1e8a18ec01d0f610c6e2cc8574854313cc2ba429f815203ec0744267837a096e2fa813d8cae17aa090c4f703a9023e2d08c00808b13dc1aa4043805232cc0148c7b03ee159c2b48281008604f4005812d008e1362021c029197e07dc2b38569050201ec43284db0a1a3222014c029008a010c09b40458ade011414d82368087096c0908043193a01cc047425b815e351c63140e783b2026410f4045805201146aa800f18c6039c00582a081cf011430e801d0f521e7407384db0f65039e0738885012a0502108c00f01ed04f62b48d5e826f00743d040458052011400e81370f4501160148045026f3074090c02b0ad2353a047c10d1955011664685d28053011430e80291b22023c101801d0f2a32e44058203100a1aa40ca849f1035036e0a18bf0812b07d42b3849f0a1100a6022861d0052226443387bd0f7e0e1c04a40298ade023c14d80450c3a15a4014887d105e21b4142813681af050c0b64029808a036c30e80d7027a090401481210086159c103c07300ee10c209ec4d710e904861088cce805315c42b4802b005233a4017869d06b60c7c37840d7808a023c2b7829b01b618743df8077070e324406b40db8c3a1364090831a811f036c00e87a9011e011206dc13d008a023c00e87b3003a187406d413d827a01140fa8ccc828300743d587a705ee1ec209ec045011e1362073c38504b5023e037809d03ea18742b8821b19220762037c02d183901160378045101e202c2b7829b10060a14047880e80df01bc022889901ce04f443b885306c615a40a08207035e05146a0420780f2)))) (q (q (ReplayFast.packedGroup 6 0x1dec20f864a9b8b03040834dc382b608a26e0c52b0a5e0ac4330832d09e6121a6dfc53d19a936f62b48015044633526ddc2a5065936762cb8d9c9b670efc1e9880085670b241e284f30a5a11841598c43065e02bc03d83751b6603c225bc3c5077e03041e984b709ca200225bc4870902055c25d84b69b730b2427988190902055c25d8d00896f12dc2a44765880e100c3b24db78206094a6dac41b1b4936ce4058015054a0d7408183c49887095462182508ecf100c20387669b630e3421d4daf963606344ae4dad80720b5238ec15b0e39191e323846e9b5700ec01b83c4902b15fc07188149a5b34b40d445b18b6215126d4c4e90c95328633c863117d1192e650864b1b4934b62308d2c9b4f1a246d2c4fd0af521e60068046876b21e41da4da3830e267a408c48909060b344084da18a5a1982417c879105d367e0b0887f90fe151a6cec5390b1d36660b0822891830ac44604ca188ae13f426f46479942191a6cbc157045136561a08375077e0e8c1974d938a7612e26c8c55507e1363e5f583bf07820a946c6c0c70029362e20f85b49b130cbc1ba835c9b0701ec13f480b8596202a6c0c0af019535f62cb8d1e939327242444d5180f201ec6a848138c5e204a6bdc011001a03426bcc257046535be299859d0ae91ffe27387fe9ad7097c2be4d6785660cba6b2c59b0b1d1916313864487ff19cc31683fe9aaf14f425c415382a605142414d51835e004c1974d4f82ae0ad42434d4b90fe15226a4c4c908ba34fa652c4c9194935062ad890c9a7f14ec2574d3b90c6238269cc4fd0ef534d627e87748cdf030c34d44b7896e199232bc66f0cad1a36061868c9a6300340b645158a2a15d262dc21503b520b6299882c848f091c62d82289a5b05142434d2b857e3122694c03b06b9349e1668165090d1a4e06186929a4318a41174d1f8a72164a68cc0af01a5345e1ee86d099d30f74400400183c600023f1c0850fc51ea604287a89963139c6744c29871630a2655c0a9196132260108caa984b0bfc6124bd999122f623cbc0890f2d1fbe00f87ee9a1f07a46b24d0d829a0602685c12701e132ce00f8cb288df139c237484d84062132618c25f0afd20be205882e8d07026c341401d803a30c2684c56901ea0044079807b065e04940144cb5824e32d2626c5971899340e0938bf298b3165c62c4cfd854a0f1267dc38703fe01fa0dec161037933de1f4856099e707d40c14cef801e00240b64ced82860602675c5990b2533a6160846e99cf13a4273876899cb1b74671c6c505821b3a614c2f9197119be614866e99bf027410f4c7f84aa06fc33046579852263432b8990985331fc6144cd981120d9c30d4cd58a620a9c667c4650029333624e85be838f11f401d816b099e071c2aa8574996b02f407b4ac5958a063465a46ed893e060a284c15b02be1bb2094c12904fd141e283807d0a11332601a8066998f012c0248077001a0b8a235c4ed08d5330e20283ac8f53007c3d44cc1993e0e7a65ec167090d1fe6080860d810a1fe2145c28b087e18e43064cbb86820e6a65cccb9060a0c2c5eb4cb9977a0c445e14cb583122b62659c101010a014a658c01f01fe03123d4c1010f511e7600f80850f3932be29583c4995b0d441cd4c2585ee3092655c1b900a9329622e848099470a4c2ba45af8b5e0e422d9c5b30a9132862fc822e993f111c2ba4c9d91c228ec17c8a3c993332644ac830916fd326617e82ef12ad0bee17d830712e1325e17c8b9c99230c3c5c74bd997b22efc1898bc297b30c241858bd899130bcc17f82fd179d31fe17e82f905fe2f8a637c64308e120d641a854498db260c177897a989b14e42ae4c4599fe08aa61fc023036a186a2f3c5e709a130f60218510986f10141d74c2b83122b92614cc29061e0c445ec4c2997a60c4c5eb4c2585e225d2236c45509ce11b2610c45d0905254e4a989409393133c266845d090d12de2f8822e896712dc28f84b2937f0bcc5c1479d82021e7246cc8d914fe03fc4e448d9820203ec4df48d78492089a465c4f700ca0d72464c8c911b2231c07e88d69193232446580ff11f9232608080fb11911e76029879d018930665fb89588bdb14e42f6489789de225a5fbc2f9060a2dfa5c5c4f50ae9295e1e68a56958b2b140c98b0c94e3061c0c48950946b190c1144953830e254a510c26d0535281e51a88df032228a2500c18d03122b5a4efc45d096927060c68b4e918b002c0be48c38a5614bc0aa486d877e03422edc02f00910f0e006801317d60f0a2dfc38505d50016252886c8007317c0be4001848206d400180e9000200142df40038bb617642f485bd1aca000c02845bf83be16fa460c2b30a6122fe058800b019522f61678037090d22ee084810d015e03da45cc69501861b2a45bca21144a0f3450048b58ad215d2278c4f1067522ce22a846a916315cc14d48af818e0432456c40308360fea455c4f700ca075a454c03500d9229e5c5896505e62e5a452c935162a228e1798b16914314ec44fc59f0abd227622b8c069137095c2c848718816098443848998372277a44bc15d08e1225618f8be8911f284450380fd1349190e32185f4911331541144887941e03f44ce48818be608a243fc6650be208a243ec45508d921ee206865890f308ac314c5f90c51125624a85308c07193c30148778836) (q (ReplayFast.packedGroup 6 0x3a45fe82b10eda1d3468b40e9880a03a20acc77f17d20f62052c2b107c61c345fd86790c321dcc38c8761071a0c7c278833d057a0adc2b685f9186608a40ac83ff0152029465547738e1a2fec67443e38e1a2fec3ad8ca10ee503a61f180e909ca151c33285f10c42196c1148cc308a6353a074c3e31001001e07485d9000d0f661ec8d2d880a200231bc6370a8d1c3627484eb0e19328618f88010cf2354c30c83071941345e15c881e997b002c00982d297f7100c203875a97d313a4275870e97cf118422f8dc68ecf160c279848109060b140a38dc684cf099c11446d189e6003403082cd1b1116166b981670446093a2c1c52d08c2310a2c0c2510446371a250c0d1020d054e15984f3056214d42b486d1058a0b342508581184e1d946e38583001e054c6df84cc8b071d946e3824f0b0a1d9a2c0c4a10da20b1416682b305621d946e387670a7a160c2c2858105ce0fc412780eb034a043402d8821069e0e2403f44a185621b4425082cd17ce2fa462180ed01a12fa611280d097cf0b3455fc00f01a1128636884a1084e0ac41f5874d021a0d3c36c8abf098e1b8a55fcbe3157e10dc5f344a189421b423b3c00f074e0f4229fc765049d1286158847d08e6109c16682c5020e2fa408680eb01da016c410834f0a7e1d9c291849b0942128c1c48dc702aa069403f47678a6a36f229fc53f0ecd1d363a683d707be1dca403c2e309651b4627982b10da22fec15984f31b12201c03085230b0a34b4127480789e6362465e80610ecf0f446e346d18da213cc5fd46d18db20ac4368874d87c2345a368c4f31b1201846e38461090212ec696876504aa038c15886d90e9a0d541c588070da210143b348078a8619943178d628e9b0c643a686e30a86199431788069a5b34b40d28dc6997b14ac29783a7090e03b43304bfb8026003422f8cbc97d32fec1d348138a7209b46a58c59070e36ca3b3cd630832204a2c4c37f070236721f8c76504a10ac61f882cf058e0ac429a85690b12165c29c857508f231346e583bd07a21d9a2c4c3f1059216241f882c90c561dfc1ef8be89b8f1d9400a8da981da310a5f4cda910011d9e08380ed00291d96111822500291a26230815487e30fc434485898c561d9c0608dd687e30fc415882b30b2e16246e38be887e31a243b283c501820fc43158dd78456374e2fc84030ad935a61368298905709b46b443f18eca0efc15882b30b2e0fc23b2c2b10d1214846a5882b0eca374c1dc8767820e038c31584030ce618b46b147659056375c3b2862b0cb2315411580c10ecd375e415868907ba18ac20188008b6316c40c3823290570ac41d1852f0a5613cc15988190b2e19844158d899b120d6a6eac09b073d37460f981a89b6710a438ec12711591a263448dd1078a03043158db28d13374429586890c561dfc6d4871c9ba7165c42c471d8ada22742fc822902ae1214264871c9ba30ac434482b30b2e1dfa6e7c1ff0b21371e2978521049e0944093842900fa0e1c69685730b21363603e84288d131a243158d8d078e03046d9c22b0bf236a42b64d8d8a820fc22e7c0c50b9e04d26a5c59b04da164a344c5410d122fa61f883be8d1313cc2a0852b0a5e2064330868906b620ae081876787e20f1a344c52f09e614ac40c8661090212ec0ab83a3065e0dd41ae8103078e0f4c6a5465f863e192a1e8c5350ad2088c230853085630f4415884b789d61c9a158c3d10db212dc15887670b6b19cc3168be9063e1b1a158c2b1080619e431c84190b6912de16487670cbe185c16482b50ede0c7c1c6833a87a312dc16483d10c5713a4275871087a312dc36c868908061964339864b0c562fd418f83db08363694164876d0ed615ec1e884fb05ba3522344c6d9080633a225bc6d9096e20ac6d984e50a6a15a42ba8dc7019215ac20d8d8d090e059c1118147028a038c12783fd04ae18c43448d369b6713ac3924bfd89d213ac389482b896e1b64158841b080615b433986790bf22fd431c85b50c96369418f876d0ed611742648d970909158e26485628b6b13cc627835b071610ec1e983bf078e14ac29781030cc2206225bc6d90b6a15ac27284b68b6b1b6420d84030ce616d43168257080636cc2978dcd17f912de20d882b0cca198c3178bf50afe095c5fe80e304a214bc29684b69b9b038c1284dcb8a420edc2ae4d8d8a56118422f8d8d078936862408da1091137260d28bea9b8f0f1c1e28555104d3706275871e9b53101c3b1482b8a8e15141e984bb1055363e25a84b119fb0e141714ca1861a0cea456c079025a315a3a6c2b10e2e0ac44568770856714d427988b485630c6462082b119420acc67e832b07023524393841b0e2236a439142b399420ac418c874d0e520acc1968013001a363c1e98dc10a8d0ace18c84f305920acc24084bb0a8a3706332862f17d11d3665082b10e4a0c64325874d09d21c4267ec5350ad213cc16482b30aea12042aa8d95077e0f1c1ae81031b81328615888ad89d60c642018ca08c97100c339862d11590ac638f84eb0c9615b42fc82b109e60b241598d97090d192e67e864a9b7305240b34cfd8ad2101c3b184f3105a1dfc3a6cdb9056714ac159464b8e3e192c3a642b184560cb406082b119f91d36275867317ea1e043a6841f1861192e27583190a6a1e04203876309e60b2445a85a3194a) (ReplayFast.packedGroup 6 0x8bc29783c1077e030415a86471866101c2e0422f800e11641a586350c2e193411c857d04762b9c33080eb045e10c403e838706fe200c328422f88962e8c11783c7021a026c439422f95ce0304064822f02de17e4009856d065a0fcc5cd4239800e16043298331086608e4133871d0862037403e807706be0e4c1c3827f043a2de45a98a6915562e745d281f1023e02442d74267800e160411c865308960e4c13388410ce60b8c00683a3058621b41e0467394d22e8c1e78b9084cf0954084819b04cd16062978581077d193631a80070b3a193400384590b3a15a46b7863509f214dc1a58673089a03ac3b34267809e099c392467980ea01cc13f457d8b8205842be87288ce7001c2b483e3115a1db231ac00708b20fa43a6434b869615a400384590a6e16642ba84f90c6a06942978631877e0d3422841a5800e16643b0824f0c6206940ff85910a420efc40582c31b8d18d62b4800708b214dc2cc857509f20d2c31a465184762d245d284db1735193629188588c6b09d413980070c63166430c84508b830574389434b88b2001c2b485370b3215d427284f90696148c2c580c1077a17042c98591088213ec31884df0b6a0c640cd8db706ad137e22a84de8c63205c32645c18b3214dc2b4827304ea0924629810900fe108c2e0458b8a5e18d2200c38100fd0d2e3b08569000e116429b85990aea13e4200858b049e0434030835306960f146e486788b17116400384010ad214dc2cc857509f209cc3b0810d0e32016c3394401800e11641de85690a6e16642ba84f90b16094412780e30206066c38c841708820d5c18c87ff0ca218c420047198ec216643a487188b17001c22c83bd07721d842b485370b3215d427c82730c321e042c5844e8f03001c3b086190b3215a42988679089e0dfc6b3477f800e1dd62d0882a88b3185c22c8d2d1b3e1c5a3b9c4070ebd1db62e0810888b311643a645c18aea0d4422744598b82001c2b48d6f09ca101422c45c18c921c5a1c8c5c1072115f6203857c8ecf10c41c984508ec309d407582508e9b1924392474984e6093c0ff85948e331864227470d84e6373c12746798b3218641ab805b089e19ce211807e8c330e541c9807e8afb107c33c40078c3219cc00386170af918d62c083c48c33115430c86348e07118c66746798cf2362c31882571b9a0ff233fc41f0cfd1a0616183c488b7139c22d467f8cca198c3178bf5102a0ff2237ca3508dd186620184e70c31096e0cd824b0536082412d82288ce7001c3bc462981c637121d9c629076519163228cb08c6b18d438f465f86f210a231ec67f0c79194e0078da88c9710143b8464988aa18d60b086a90451188e2cb8d1f094210a230cc455180d185e27584e70e41099e0b082668b6b1154270458782be21f22c2c15f09e1160e27587208b03202c16187648afb001c35386dd02c2374c11444f1946a21f225bc1ff18b112862cb8c59070e347a238c37f0851116e0b0888088b30afc40f440b8faa0baa1ffc64508e10fee083810907b300c4068439d8406000a159c4fb082e3672158c0b901bd056603d839c814b0dfc195402580162afa003c02505620294003859f0566054c0ac84e90ce618b444a402585620294003859f0566054c1ec81591026167c159862b0ce62fd4012859f056618ac339862d08ba14ec35e83fb01c60ffa1fdc8770d8d0f66052800702b20ac42cf82b302a61324409862b0c761a1401283fb07c20f621fdc65f0eed0f661c6863b0c6a10ec68b841b0eed00963b78db50ed5001e05280070b2e0acc0ac82b1004a03a611b85ec804b054c264862b0ada17e4012831f07b203a43ba43d9863e19cc32486790c62115c26f82bd89f6367420b83fa804b370c3884007800e056405282b1057a00940a9845d0a760f6431585b487b318ac33c863110ee192c071831f07fe1d7a15ec15905620af40a983d90c5622743c543d98c560ac40a9863b0d0a192c20d831f1b4a30c43a442bd800e056415883d901c60af420582b5080619e431884590eee0f8440f4459880621da205c6d109e62f9c24043ff8cb2188c2b685f907fe15cc2ae83d31b8a0eba1ffcd9709050096052853b08ba13cc15986d107b2120c24080eb058a371c2c281430b0e12c2003c025056203e411f81530c5615b42fc8c331b86001c38843e384aa20941284025814a0acc2ab855509e613240ac82b10da20f8c07180250a5a088c0b38487058a1d921f1c6d109e60ac42c18703090e0b143b283e31885009601282bd8ad612dc275887708361c8c3188da6804b009420586790c620af4393840b10ed0af610c83ff057a1d621ffc40b0cf218c443b402588061c5c3bb86730c9200943ba43e3801e128219ec00f00260e9a15ec20f07c22d4a0acc159014a165c1598be905620af42b685f91b861c7a15ec2b3057905663c081590ec6107c60541598f020cf41ec86d1014a0cf40ac84f31b8218ec342858309921c0c69c8487058a160412b857c87b313cc6d082cd0ecd0cf60ac8dc10cf218c40718781083e0ff20acc40502b10cee03b842e857b1dc42088762856f117424240258d0213f422b883c800f196462a8229004a19e43188c0708b6302c3298bff023a1164054800682b30ac43b84153880a2fea052c153014903a61f082b9071a0eb419d86170c4902960528159080a))) (q (q (ReplayFast.packedGroup 6 0x213619c8333135912ae1c2884d0956004c1754d398062034a696c03901a50a2e207828a9a4f349c5748b210312258a693cd270322062c4914d279586065c49a458b84aa0494127426984d2162a507ccdb123924c60c581911261281e5038a930322241a503c19703162422499ca07126623ac0c68a3092a702ec0774933941e063c46e491d92a624cc46c891d12a624cc46c89209a3f027c669493392a606540cb818b126524760c7891c99730be4176897a82df0b5c009816e9583002c00982d68ebb104c20a875c94ef0c441858a42941f06440cc8a28940b31cc0e949c58a4614b425749c389760bfc65c4887910e28124a2c9c314ee03fc50748d9832206640cb8ac091a723644e248d191a2251446681b311a525160da81b71241247e1de82d691a3234448f81b91289204627988109a2f19043e683589a17004c0088226995f13cc2404c95859232bc40c463b89d2105431d458589ce1612261c4c319290c6e2b3831a99d3076404c8068999f11840b188188ff714d427a88b505920194465887d1b2a111c6c48d910ff51e4601d879105ad1c6e0af815b0e3532c6415829a995733e46594ca7869e1fda44dc41f08321b6a27dc4fb1135328649482fd15e91d1e0058746993708040014c9582be3402644c4f509052d7e1828b5e96230b241df49539596254c4974acb959606340c48adc95972b2c0c98b1098df15c40ea85e6811b02340ef807098b7050c3f947ad9b3a1eb462c457b883615ea2e7c0a70226173a5abc033104518f632882a5005111ae2028455058211ac18f863c94fb00e41df49bb84c2090a3d3c3870b511d5e3ab87a71375122627984888eaf04044dd47318eae09843984a798a0e142c1c38592942b0ddc1744a1394262ba45ab81871641284e509819503162c2a509cad7031e2b0a505c59b04e2164a4e3c59d07d215724dec9bd01fe03ec4e349bd937a040453e49c5938a26aa504ca0901fa284a4e2ca1501fa282a4ddc9c501f626ea3d3c0ff14f11e162628784827702140808cb30f4e04ea62bc459019531560a487f2834f05440d34c53824a092c079460b8a86182c6e14c33949e0be45254c078296127c0bf4bfd8b420a6a529c11514a52fee16a801101952fe668483228f6711341bc87b297d301cc03d839a973700245cd4be7825603825d2c03b002a0b1c0b74b9b80220b522a3c0130022151a5a4c0fd0042014a5a3c02d02da059c5a2c4f509012d0604f839f01560e5c1ba835a967b16742284ad3829607ec0be4acf805603423dfc0e101be01cc3df4abf832e237221dc37306ce10ea555c203030505be01d816e946b15cc6524a0197d60efa1f8c3f1016a00524f5c493091e2e524f1c2510a3622d427b8c56928f13dc10c48b398be0602458c0b51a1518463108610915b030c115489d85e62f3244cc9350926256244ac4f5195e121a444c59b1ad121f603287e689bf139c26f45b589ce16d243bc5a1089d21b627b8d2690b7139c459481989e6206241ec08719111fbe04287ee904b165c41247af89ea1eba329c5690ca520ae10a821300fd19662038658819b00e462380cc88c7118c17148258a72163c1028d1e903f14f42828590902f00e4169470d884a113a0ffc59103fe1c3412980bb01e109c6138826f00fd20562cc826f0b2207e4458481380b2316a405c07517f118d65ec89770c6a2642401c6410f9a0d523ffc5210a4602fa3fdc45f058e1202000c08700011fd6244848308be0b4a3ecc3a501ed0cb619680288f5f11840b184828f2f043408480af10a50e2621383888f1b2c4c0c489548f0301ec19580288eff005407683f0837706740dd417189ae05c41b0476d858e0e8c1e24767967a226456742118422069a3a6c749168227ac0db8ada8e931d240d981b913c51d264e981b515a5179e26b80290bce1022394c1f303551c962ba8d6102111c760ce824282b301cc0ac471980761202389c079194d05c664a8171036a1342358c0230f2d1aa609280f68d0f003c3fd467d8212043432980af0fb200e40148673854a0052330c32d08be0a9424345e79916179a329c013001e03dc64d807b0ca30cbc014464d968a251c1798b468c93257c5a9818d1639191e100817e8c6b0bc44bf456d8ada248c5008ac28b8300d433e456d8b8215b2318c20302fd10fe206838d087d17060c981871269162e4b18b57031a2c822c3cbeb002a031c1e0458180ca0d622bec2590d6115b65858a011291151e11382a6898300e40684459816202cc298444b846e157a134c269161606444a443f3815e04221bfc07f00b222ea134c18f033224d212dc2690f5d06960d2825b000e0f4c2d0844d0e3a11441c98431000e1684228839504da0a6c3bf87bb18b10c961ac87f5064a30ba12dc1a507be096c3a6434b868615d212dc1a507a6001c2b48d6f0b3a096c1a585210c610d2e00383d310b5096e32481a507ae1c5a11cc0eb086108be6378228834b099c2b4800708b214dc11785a10aea185c27c81a50b16030422a86a90455069600381a507d21dd41f4872507d216840b0878d11121a1c0b0841f0afe095c128825b049d06962b480070a6e16842ba8451089a0d3438e83bf0a5e08e413681a484cf151c331823b88aa16aa117c22f0c2e151c332863f0982161a11cc5730ece1132117c459069618d430b864d0472) (ReplayFast.packedGroup 6 0x53c4638175135e04fc17c89aa827f04fc0fd89a1040626dc0f084a50c821ffa0f0c10f029e07844634175821e053c463817503c306644da417582ea19c44d5417582ea078460889ac83c304fc0fd89a104060aaa0bac14f0dda231a09fc10f029e18ca087c9a3091626d409f810f133e1294679410f934607840ba810f04aa01fa0f0c1e11342268c09f837d070a0aac4d641e1829e231c0c4842e827f122c3db87b5027e07a40f389b70bd20e6c0f081f313421d4c1a187fe811f0e6c047839e8bd307a409f89ab029e231c2f489ad19761bb617989a88bd3122c0f481e7136e087c0f986ec8557136c4db41e983d226ba12ac1f7134e08c43a141e99356053c3e9413f80fa086c1af807d029e231c0ba810f03621f2c10f81c3039a26844ce813f0312267c4d2828d133604344d3808b022a07a469e8d550bd2095468782aa8f9701f410f87538f6e1ed465189a48ddb136c4d0448b829e231c0c881970916267a2bccc5f02fd053e0a78cdb135d10be4d1899d03e615e213ec1e50b8d053e0a78d631355053e13e89b5029e01dc1bb89af009a0c0c4d4414f84fa26d40ba814f1346063c0ca899f133a00b40a1801505460abc5a3414f84fa26d4087809d0fe2053c4cf427d84fa26dc21789ab199a0034024427d84fa26ac217ccdb1ac626ba1c0ca99133d09f613e8cdb135e300c1b381ed132e1f144d18c071336044c21b85af0ea6336c4d785db10b909f613e89b2855703bc4cc41e78556027c46381e7134626d46cf80750dd90aae0f389a306f6043c155899f031a359c46342ab840601fa11fc2a31999079e1bd87b70f6a02840fc839b03c3269405087c3194613dc10d419f814234920bac011055626ac0ba835f0f9505d666f89b3055626ac0f68997021e0f344d88175180635cc4d7807d0fad05d60f689971b22079c4cf842f134e05d40fb8d4e82eb079c4cf89a5085e269c1c0899903c2043c6b88cf502ea2a644d1828d107e09dc4d0823f033e06c410c442f83da265c6ca81e783ce31fc0fa89a3110607b44cb8201134e047c2174d73821e0204601807f06f226ba66fc1ed132e0aac1e789aa8f970da419789ac87030e044cf8d4f19be0e044cf81ed132e07dc3e54cdf8702267c66f8d4f9532268a66fc1ed132e0e044cf89a50462269c15589ab051a337c46387c31ae50e061c08c7f801e0602628c3790fad0e061c089b5093e26dc008800f02fa2b4c03e89a1065e1ffe26d89ac870307b415580e309760e0410181e687031ffc4e284af0a5602fa05ec0bb017a0e02155c1ed132e365c4cf89a50462269c6a788c718a20044004810f0f6e1ed41558da113460a3413f82770a7a1d940c88189136a267424b8531017a31fa6d0cd4f031a231a155c1f70555365e6a788c718a2003c2528d55136a06644d14d4f802200246a74c5180220b9a256c07d02fd0e0625484ad0a6107b608780e083c30774007817d03c1079e007817c83c307740088009021e267c0f681e103ce269c4d189a10702170c4638c510eca092c63f8189133931464cf81e11346043c0ee838103da269c03f81e71342003c628821504ed0e064cf81ef136e0e044d683871366079c4d081ed134e077400781af04960fe44cc4d918226266a13dc7b70f6a0c144d482a705f20c444d5827b136934960fc8d249acf061c2e6899c84fb1e6413e89b5001a30744d18d671a36267213ec799054626a413e8303135d09f63cc809f10f1053e0c5818f133a01bc4d1410f829e043c4d7827d135601ec1828d909807024c4cd427d821e26bc13e87d385f2231a3e5c231134d183e03d807300f2086c3e1839f011e2fa2087c10f029f09f4463410f829e267c08789a7134a1f4c155c18d1345043e60189b5029e267c087807b00e601e40f68d97132e04ac4d9899b011636844d18da3055617743e542ab821e21ac30789ad06e60dbc4db89ab055633326d1c2830f8536860a78d9f831a267a3e5c7cb0271365e0a78d958462267a6c8cd5b1351362e0a881ae9807053c0c8899e910702444cd486f894a05fa0a7c07902fa002c0398047029d15de0be899e85270ab41e2414f8aee26d4463807300f21edc3da8c7302fa060c4d2899d0016004c0a7814d094a128c0c985311356268c17989a905fa0be44d889af076e1f0c16982931806086a2bbc577118d18ce4638c73032626722bcc1bf043515de441819702862672280c143133a265c10083cf136604b428082f9135e02840c989a28a03265c1e789b3001601fc1bc89af05f2011c463448b9a862672217c48b03f626840fa89a3040626dc0ee886f0c1e18cc2ee850100fa01e42bb8579136610bc219899b050a04e26b9c2f9135d1c161bd858d0e0935a63ea8c0e908b0a9c4224d678f3e12946d14c0783ba077c0f081e51342267c60389b69ac70bb42ed89a884ab052c0a68255001e358608680f09a9f0b8c03b80469533061c4ce818d1a36231a447c2ab181d1d4e62089ac8e8703744cb449b8396170224ac49b09291cfe02c810c887310e44bb82f9179110e617682f3131110d621c843515311cc63ab888e8e5f1cc412c87428e5b1d4c12c873e8e17097c130872e8e13097c39847078e121c1c130870a8e13097c12c87088afb15f435d46d384c21cb2337c66f0da5293635080c30d15290e42e8a42909b21345268337135d)) (q (ReplayFast.packedGroup 6 0x239a36bc69702621b5a37ac2c9104e2c42208c4110de932e6009800d02d50cee039833a82e330f40b84cb794fa0052258c2a319f9118e25984b10706118a3bcc1d50ef2075a53eca7d078118de201841b0c6d32d605780f4994f0e1c65845058a0a140c03f4c8780ca0422418c831135131fe0eb81490ef106b60a881ac98fb2e6c5a345b5833a16d253cca790b2131be29e87030a611f6e03a87da989300d441c49f1944227c408480eb105527c60e78a208fcb1f9414c4271814609c24f7cc4913e20cd419989ee93e32e0419c89f0989327cc5cc8337170530a63548592983f1aa407b842519d530661e083c707460b5401a810c980f1aa465a8592980708f414e437f88461094137837e97bb08ac060883281cf039c0ea4ac99a161eda316c52b0a5e2b22312cd451082041a30fc12508d6113c1a8810881cb26a430f842501c9187e2cc8450834b250c0d244df90ee067c551446b97d2113a203c4f718710b6e27b882c8583165c299856718010af627b806503b10ace18f840705820acc25d8c4d07a6330c312861f0c9e18b415e84de85670b0418f846b05660b6a5e8c4cb0bd92f1e04d839a951f2f445e383f9151d22f616788bd078901b603688a900620f12112c22501952efe279835c977b34e400a8beb166b0b0c1df47f181421fc2551c5a10539263e580898f03122cd2514c53509ea305a46fca2911be062450d4a5b8312296a54dc9c707d214841e04a07940e2a6c48d818915452d0627a8c5c94df2d045374bbb80ca15fa5d9c3bd098129b629d8560938b06344c749af832624f244ecb4114d914b64d7898d113a2f5a1cec52d0a4614a429784b5073a27124d7cc29135e260a5d3c38d0e6d285e56b855b15b525165f38d111af9216e230814309050b6e42d82db09bd221e4a288869397272c07f80fd142d272e08780fb139526e60228d1c928b251408080fb1371000607e8000912322443c2c4c70f092e2e63e802896cf0d9c1b9836d17b9273e0d989ce8eb309dc6b282808e4f1c9c1078758969303f43064b4797d60f125a1c3cd07962d9a5a0cb41079e0f2c5d84b4197660f345dd4a7b885210c42cc859094ab13a437b4a53805a05b2528c7c300fa2b2a217c42f00511e1e2cc844c8ef300cc0b6411f8ef210743c3411994a20464089811f14f52946528811102362952528ca5314a126de4db86f7081e1d8a59dc1250492254a583c07300f60e7a4f5cba713d62c8256ac0c30d312b3610c8b5081af00ec06b4acb81420e7a510c59b144129ae1e483cb14d51846291852d09610c561eb8c490c220c52564c7b709712a76588852b10312a666338b40952b13a43af4a9395ce2d4c0c38b1c93db13a439b40d38022003406949e582be08ba33dc03b0cf526de20684150df926d604280548c37021c30d49b38156176c4d8ccdb06b91cb636c86b902621a62385c70b0e591c160968704935f0bdc65c41bb89d606ea46cc8d9159526b62b48c6e8cfb02145a444678ad219f20d2c4670349000608d800090d3063443449ab8142247a4d4c5a1089910be2b3842e82e332dc0b847d78b321f5a4d3c123190d16a62b3851d0a4a141c25a8385188216a401447c798c602bc68480110ca204340fb87c689e3026c65341c7828a071a0ffc27303fd139e27384f0837b13bc0de45e78ad2179a149c2a3052526966208d5d06b1140601a82a506920b52108c24b00e601d43548211015e1cfa148c2910ae910e6280843905fa0bd417789748a0314044d28309060225f24d2cbbd061e25c2280c501177d268e60c8b8e934303240638702933f08040c1428b82620a2a4cec943000d036e29d8d4913be036c610499b87d20f0205cc0ad01720f02418c5a1106215da4ccc4f718b9265e6208044932b117440c494389ee22d2498c535171514062808bd2923f0dec1cf490b88ca06ba484c3db07ae1b22483c3bd0fa5231e01c891e9127342c3ea488380720ef462380d090bb2c241208b12908b11e4265483f87d2159213ec3d504f91e9e2068db08b1b16343d347ff822604d224fc49f15551f5e29e84230a06163a3e9c0391af60b5a3e5c04f036a1d9a3dbc7d505c51ec610087b08f6b003c0098cbd10220b5a3a9c69701861b323a1c5a111691a7634e85928ddb042401881068c07138430182428d5b02bc0784671806201a2319c6330ce2242c0c48a9c8ce3064c0c389088c672a54483818d152517ce007800902d517a62f48b3b160e06244ca45e99262250c0cb8acc8b032b240c8892c8aff13dc0ed457d8022003406541e183c227b44eb81b313c911c609384708aef168414c450188720c144bf448b89ee0e6a217c7a711250e0627a8486868717cc6e142ab846a0f2c2bf427d858210441d6427b802a2fac34042558136019a0fdc4f70b0107b61a48dba83d3024413e41e78afa097c13086ac83c307845a181b715b907860dc81b515a9053e0928104821f07840f3899f03da043c03a814f118e05f40c18c75133a065c4da84a50a0226aa0f3c10f029e231c0c689a3014226bc0878077029e231c18289a905f2356c4d541e183da265c4d38d9503c2268c0a788c71a8626740878cf3014226bc0cb8d55136a0534251827a83c3053c4638193031a07844ce8143133d07860878075029e231c0c6857682eb050c422413f8882307a087c10f0702) (ReplayFast.packedGroup 6 0x66e26385490cca15ac30084f50a82272416788f903360b1c18b876f13761cdc3b2867e862f13d429a8c388083131c2a083e709ea272415a826703620a0c274843f081a152433686390cd6184c332861507420e343d38317067e045c02084150c1910fe0fe84c70a92199431d86fc882b151433686390cca17c41158101087d0f9e0fe84c70c5622f460e83e70dd61c3c20a8d52917b26dc40241fd84ce16845ee84f51262149c2928661117a0e0401488f9046a31ec56981fd0fee30f40974bdd898e33fc5ee4ce999e6133411e8d2699b32b9c4af819316a532463988698991b0b7c28d4c6f83de336260ec15b1a01284e1f28cc28f1b1e3456f493f9a4e307450945818b02065c0c5893e961f0644587496f80b204220aac53102aa2faa47dc8fb12dd31b65628939030e2532621c56718dd162e621858b17e530ce679829a844300cc11041538c56054c6c6481f8b3609bc40f42718b3609c414d4a09904a142a4dec2b90d81043e4de8a09021d30160bf86471af12f8e6028c8b0b21165635480f7024e16525eccd1117ce164a3afc0f3024a049c2c946d399861d7a325c4030c95096612c825f0da52ee661988ea976f310c356858b80f206a42c5427f849e162c13f4baf92de2ebc1828bb8976b2ed45db896705fe2ea25dbc30b05e225a25d5c67306b11cae130825f0e552d7e185831117551d3e03e8d828e7b34d43bb42598e7a09643a7477d88321df247ccce903a91b5e47c896c8d6f1b5c35b477d883e1df23adc2bb057e1d6a31ec571005218f46db4b298c0a2b2a140c0730501253e6de8b2892972d7c4a58309061e2d724a5c94f0602252a5afcb5f12a129ce1fb8a430ace15a45fe84d7138616b2521c11102260c8c64683648f671ecc2284a4186f20e6a066c3bd0199261e0fa800292ef098434d48f9976e0c145d6463587f2261a186c8f912ee0c4c183830d12e90bee31a8bd905f631b24c4c1790d2d21364268a431481237646d818711b923e64bb88f906120c044c648f992f60c3c5e642d780220b5a30fc12d0c3d2156539885511f125de4bb898906060c144c8498993120c2c5f14941870a359247dc8fb046225025f0c42714da226c5f04bcf99222f3a536ca6d0db12f265e48934972f00ec16a4a6d871a1b1249bc59f14d9124649c82ef126d1236246848f09222e5a246cb17091a2c8a6decdbd12760c245934dbd861e0c0449b4c97801a0b9a5e7cb91192e257a5e4cb1705f22c6a4bbcbcf17920c444bb4a719aaa331414d49af935e29c4495818d15b526be58789af158d2dae4958afb05f22bda5afcb5f16d52ca6594893c9b772b8c17c8ae496532ca41828b3082df11f40b74db5958627640db8b0896572cac49d82f512712cae17e830f165531de6da893c965b24f459682f916610a5663b82949b6f0d7419547eb8fd606346dacb2905e62cb263bcccf160e31dc1cf4d2385c610e24e1c2051a4504e604581388a5b270c2964c6d97b231b25fbc3d306120bf43f5819315d52e261bc844c8fbf02843ef49bf8b4e137417684fe922f245c4df83110606255a4dfc963060a2e224d1c9a317ee26fc4ae4c91992225746d9c2f512b1324617e8c909b630b241cb4da989e631726a0c397087134ae3cf88611b39313e6278b849a0b13244504bf797ee0bb44ab4ccf80fa3412627c95f05e62e421ffc2bf07fe34aa603cae512ba062458d4917974225741858b828ee7246c6a08916880b10143b94b47968e32525f6c3a5180d2d1e16484f30eda36240198b47199e019c03b809b065e313a1d0c3e7087e0e845f64da78f5e058c0d184a302a935e610185909acf32541648ccf02ca2d1a32cc0ab126909762a084cc846b02ac3f081da81b3097406c823484cf0f7c13345b189d219620b9cbeb0a5e36540d181731af2093a133c5b104ce131c2a186650be21a6431d86c51ace22b43674d6790fe08ac0ab80c1192916c613384c70a8619942f885b117bb370c35345b18d7214d42a186630bf619942f884f517ba0c6c372825f0b6208a25eec6d917ba1b142748d6684cf099c36e446d82be11b2261c4c30db9357e0ec8d5f03b536960558d1502191a3634686b29b4706046d0c00b0091367e06480c71011365e0c68b4a83f7232c33981fa95ab2b543674d9597d6068c4614d5785ce0ab41df48119a72204266fc5a108a10eee1dd8cde9a73117c69c468187461a021c4cd570711112e2ce844a83ff01e40ff40db8992036a3e5c2090f951ed600587b48c5b14843164063801a018c01c8d88976b2ed44b782f3175d0b6601c82d89b23018401e4d8d898e354a3aec26d14f10fce1f9810c8eb308f4418440f8daa103c34a474b8d96104c34a472f8ae6075202bc12d00ad08860e58220817302e406f46f99a220a6237ac4f30de9104637c875d08211c261bc837b0eb11bee202875f082a1bea308c52f0a46000c308451b8e121cba1cec51b07391be63ae86f88e731d2c12c873881db03b40834d738826030c1da4d67881a2002612c09b03ad270e4e18c2512e20c0c4be45478a8e0b4a6b1c34f08ce305a6a7c4510b82043269ec0791b191e8e2df87a30b1d34e61628cae874f1a1c6348167074e0522692c033006e0432687c45d13be0a8c6c74cfd859232ba67ac4eb0d4d337e05984c0999b13a43b74cbb8432028a413c2ff05ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1f02200cb2b16590e1e0cf8387089d0c8e6928166831f35ec08640439b360a6a000c00d0ea204dc00687510ace15a400880130f9e010c28385a9138613540bb880b093a0c8401484d118c61004339832303f226fc26b8c9306c200041fb40438f9e00343a885250a3a0044009818f187a010c62086730ba612e426e82f10ce9063e00687510f9e17242b4801309ae063c014851119c2136c268418f885a149428e800d0022004c18c8c410ce6174c25c84dd031e19d6177831d0cea16da3e7c00d0ea20044009861d1aaa33140be84d109ae1f3c190802900f201f41018ccb063231043398c63065617242e989bf09ba0c8c19883711926046c61f83608ea3159c2b480ab008e01dc04f8c790c790a8629a85670b360a822b1c53b0ac51c3e0d18006834306840d186d10c3207ea301c53b0e1d036e06d84f518d21174264853b1b1e31cc03e820305c6352206dc53b0992117465280db05461d446c7426184c2180a3a8cc7300fa356a386c70d0ea1296e5b58ca1061e0bd44934a5982be1b72490c92115b20bf456d416582ca058c00a4a5792aa2c4c0c88b7c929b253452b8983031e24e252bc199031a2cba4a6cb69129a064458645c786d2171a52ac47519dd29060868109015e2b3a508c59f053528362b982190c0e1f240ec4a09899232223d8c49f0f6127b60ad87148357001c0d549cb93420f1247fc95b12c20fe447f49bb861a1f3417d48bd917a0bc4185891080c301840b649b78312061c4ac87e1169d26ae2d0880e92a32b24171484796ae074422246f18e8e211a022c357008a1bc2430c49d10c1243e0678a1091e3092442448ef867a0522476c8ed16dd1a7e35c88f10d3d23b65a18a610792297a409c813121e23b40c38c6d079a23ba476c927079a23b2487cac50326063452b48f1841e1a9a35cc20f0d71204e40983cd14b2296c47848f994d629ba469cbaf16be25ac18189668dd71edc6b486ea918b012c024807511891ec662c87b11b3922f655782ff121d21ee10c87c3014221ea3eec07d0fb922b62b4856704f200a418c8321191a174a2c0c581160a264c0c48b38912f336c59e4895831e254243dc07d09150b5e00482d68f0712fc262878290f307dc12748758096027c228483583ee3162409cc6d15b120064cf8aab18b11ff6464864705f2234a3f4c2e905ce01dc43c47a7947623841798a388eff356c5c8477593561eb23b7c79f10c2163a1eec3dd15c11d861bd8d9c8c3f032430f475b91362e7a3acc2c909111cde58b836f163d1c7e51e8a3905da28ea387c4c90abd1c3610787208dd70e0c22746d38f8622aa344c1a30d111aae27b80650e4919fe5048d9c821f043c46982ed0c8f272c54089cb10ea2832318c6470c623162335c7af002a0594408446189ea11840b18486878715f41e14173859205ca320c641142a31ac1aa4667836e2cfa330c47304890fee32983fa8cb713cc392457982fe0cf42bc46438b3a33da31fc57d052518ee2b9829c84ab00cc12a4629988226941ad4435886a2bf230fc2cb1b2117562ea83568c2b2a5c57d8aef160210dc3ad406180c234a2309cca9053118361a68d628c170b8c607838310ed145608387d9078909b62cd826d0ec2352c6538590898335ec2608d8886ff147428a40e586fe084c0724601802634c21bfc9a917fa28841bf45fb8f1e1e5a235c12708d516c635683c483370f7c2a486650be2066a155cbf50bf60aaa2ccc3c114fa2fec1df45878b321c322b5c2c91401038e2b380e28a870e8c59a453f80622ef2274c5a11a9d12562b9861e84230844629446d8212043405786a8887f374429f4415898e1514332863f008211b436e44058ffa0422140c07505020a6a1f3c643112d0f7649182f315c50ece102829a8743342c46043898b32163c3f4844e867f2e24228431f80fa318212dcac518da249a122c52b1b3e0f12119c029051a04da0a9c661005103b62908bec81c7166c62e40c78b0e00541de80ec8083091402084c70a8a199c1ee83a080830914020826702a6131c29a85410a86198c2fd831f09ea204c61c8661046605cc06384c70a86198c5fa86670742038c3b7833f0e6d05ce1c08d9f1129031e27a88130a6a0b1c16783970eca05cc0638473099a14c461a84951b4e128c1c4825b0efd031e6448809018e03b21d0c5b10ec5038e2a186650c021034071431f8a86199c305862b0e3e21ec38842458082099c0a984c70a82168411e8299154620c412b87c503ee0f4c09b860b16821f7c10d8ce9089e026420b83f3021220d41d986aa82a709141e9815309ea0104133881317de26a45208cde848b0104133815309ea14d43308813098e150c33185fb0466305c61c84c70a86199412282b50702114c32d4245898e150c33286210da6131c2a186650c4209146618771071a18da119c52500520e0412b804d046604dc6898cbf09ad0916661877681c7311440080c1020e038c4f682451999054e0a9804104ce131c2a0831f0c160f4c3ac431f898e0e841e989a9082e18ac3888405063e30221d0c5430cca1884317871107421c5a1d9c7750a7a307a1d0cbff0c5230da19fc2611a6d010602086fb098e0cfc54a8d52867f131c19f85450cca17c44568a54867f010437d8d8c83fb030c1d988ac83371c5c45686ee80830f7c02083e704ce07f40cd89b71001) (q (ReplayFast.packedGroup 6 0x15419c8023109e2144641867109ee00fc64f8b1a807f01540118671190600c41c5803f077a265a01fc023019d00c602a8cd3179200c458a8023077a00e419c8441163e033468c8341010100c602a8cd3114624d2011c02313b200c401f8b15011a2c6c18281d91269023601f8b150046276419c8055109e214468f89350612229458e837707360d4464f403f8046276454f8103150a044401880f9067200fc6ae808d18ce24d2046cb170866213c428808b026a178c0468ac303260bf45858b1d0d06327a046c5c1069e213c428849b038a211c5858b090e6e023201fc03f1a2a2f2201fc05506ce00fc151802313b22a7c0818a8502220ce421980f91636024c09a85e30062027c188830f16422c741de8443102e19ec0ef8c87085a0052011c339009e008c58a8d15126a02b458d809f17920c3c2b982a3163a0ef44d28816815b345449a8023162a0ce44278851015a2c741de8c9f069a0b4423c847f1a4d02b66ae82fd162d027e227879b1791014e6338b148047008c0428a9e80470ce402a809f14ba334c01182b501f210cc02a8935060a2c6c54f87ff0bbe33e402988a50662217a04fc373163a01540568d85163e334c04f893486e701541848372899b01541cd4339899a0ce44848b1c899b0ce41f641df816602c4151884f10a2077a216c5bd01160cc402a8ac30f6a19f40c9823f13b22c2c591834f1042086c5b381dd00e10ce619c8b1b085a2c7402a8301061e2c5449a8039008d13064dc8356885b0ce458d83bd162a0fd602a830506e7334c49a436194da2c6a19cc39706720d8458b8d5d109e21441df85210a5e35a21b0c3390a862c741b9836116290e4663382fd12690dce19c8b1d00aa0bf41b3c04d12690ce61de8d1f00aa0ce21b0cc0f05de2c5a19ccc1511490cce6ae8b168643033c06580b3077d0c4e02a804c83bf30d417341d980aa011a0e3c0ab13b1068602a804a813f02b45d9803f114a3104420808196320fe4542405580aa2c6c03b81a101022c84181809e8103068443081a100ee2c8c040809f9ab62c52040c1c7163e015458d836701020c1449a809d012e2c2c4ec8a9f0672027c21b8390838f015458d83670342020403b80730f36310458a8b1905c60c141998011126a027404b80dd153e2c2c4ec8a5d013e07940898d768343015458d8bc9162e0bb42ed8b14813f20f468d8ac280ab020442788510142026c04f8b0b13b22a7c49a81a11646064c56181d9049621a43248313162e229402a81c719f22c2460881df16320da46b8431383422c8c0508b0b013e24d4430886884970c2418982fd162a2c8411f8b1683b3045c0ec8b1f163a0c2417e8241962a07ee3cd8b1683b3045c08a8b1f0e0a2c4a0d0c1d9163a068458f807318a1068654f81170136276404f837301422c2c0f281a1162a22942b68c0f18822c643f681b118d107660d08b15013e0c2449a41d784962c220d0c09f126a357458b81a105fa2c720d0cd5d162e0dc40508b0b03ca027c49a809b13b22a7c04081d71ae233e42b6805580760064434847d034232e40d880550fde0cc451583bd0f81075e54f8111022606fe542884114b9068616a88c7066232cc515417390b62fc2098c6c902621a420b8c5330b2e26720b1c55b16c904be2ad8909135d048629d83ee823b14ec2ae4095944e23ac0c48a308043212c67d8a7a803b1494436808f1a1213d400e8c89090200840f6834f0156169c18e82f709fe1e6c26c40218042011c3f08075025e075a010c31d00420c641a085d300bb0bdc2d34021805231d40b8401d8ad2023c19884f5036201746ac801d02c606fc23e81c519c213543f3835d07ea0c642e685d309ba2fe426b83610b920dc401188290c3500762b4805d1ab2023c29485250a3a149c19884f5036217ec162823517f21024216809503b60d8461e80210682169400e85a70b92047463740958ad2356421681c1030e135a02ec52510da023c27a805d03b2210c09081ed0fc200a461e84d10a22095c04a87bc80bb149428e808f09ea11f40b9805d03ae1f9c1ae888518820dd405085cd0b9213fc03f87f117f213440fb842d09720c84249824109a5017627a852510da01740d081fa849b290c1fb41fb88fa0d546208047137d068664985cd034200a20b9c4f508fa01ec0b980110ca20cbc1aa85cd034334bc268851109b617220b9c00102c9023e29a8065011e20cc64380af02e6250c600865b0d52194c03c807b0c7a06bc36941739066321c057808f02e60af4455860701ee1fec429417382e615bc4198c87015e14d40d08165058a21f4460824d1aa221220d0c833190e02bc0478bbb0da220241c082c5002a068c0fd417382e6321c41980af0a3e21b40d08381058a00540d18bbb011e07ee30380f6834305cc4198c87015e0594162887d0342354407b41a19066321c05781651a72152c0b9851f10da148c290808f0a6a03ac0d085a3188613320b9c51f10da148c4198c87015e023c15e88ab02c6181c0fd87c310f203da047c1730cd611f4465887d06ea14d44198c87015e059442987fb01ee01cc000808e82e705cc4198c87015e019427a84c08cd734e43358833015e321a3e7c08b0e8117ee29a84870ae214c21fdccef1a4a17ec1fd816c8bf717ec0b447c188fa0b423a8c813135d19d647c889c899f133c44846738016) (ReplayFast.packedGroup 6 0x6f60398cb08377132415b419d80020cb209ec99f0061046e6dd8922810f14ec2648d0f0909009e0b0845509d60674114824708de17d42f78027027a193c2ff81bd037613842718243010e03fc19b81f106da046c67841e98b6a13ec38e41e5949e0c1452341df857613b426289e483bb1c0425e86fe83b334841d841d795762ac4179891a838f206402041c5870625020e0c6d50d82103444041bf9352337c212882311750476264811c8343207c1f48787167a109430c413f88ba308409f83a682cb0b7c3a9413f8e32120a09cc18b119d04d64eb89dd03122352096c12d18d21f32097c01d126104b63e6842b055e121a095c45f090d048e135829a822f365c4aa4111891a27aa081c543196d03f62d58469075903ee18188e2819b042437680a9813602a2063c12d086102d60558a40815b05e4018409f92ca06345ac409391322592046c4c50b09014e22b84fd00a5022648e812f0ad902060c1853d000501562df8d0b0815014e275819d04c1013e2b987e50c7500fe49e8895132100c654f8019813e00c401f8b1b086e024c04489d900a62c5402a808d06621fdc07c803500d6013c58c801914560a8c04082d50752041c0568a5d0b9e006c32c40ad934e02d43b280c702ca1a22046c031007e2c6c21b8093009e2c641b581170b5e014c58a809f09622c8c0f2808d1615027e01f809e811b077401f808913b2014c58a803500aa213c42881f103d62c4c584886503820d4c148821c80a700fc04489d916360c1432c403f807e2c540188117009e2c6400c8a2b00a6276420c808c80a700fc02980ab1149014e0298055109e2144607800d06ee3304054c3510916208a046c3370f51014e58e803f162a013c58c803107f22a1418489351082023201fc031007e29741e78332807f00fc0278b1900620dac08b8c67126a014c5428123134e02a420c87ce815301540ee807f06f62c8c0f881eb03ae2c4a029c04f16320fe4018403f803228ac07c810109e22762018cb1f007e013c58c803106d22c5c1b680531645023600c8a2b163a0eac0278b1914ba029c0664053963a1e6c58a8307015100c601f8b1f0062023458d403180622c8c01f8b1d049624d40298031164600fc58e82ef060e2c5c054c861164100c60568b15007e2c7458f8031126a0bf40fd403181f627640448019145602140188b1303e204546b88cf90b9a02a43f740fb815a2c5401f8b1f00aa213c428808d16360de42e0834f091611141cc40cd838e0cdc3ce40ad809e2c6401f8b1d00622c4c08a81f1061224d400c8a2b015627640428337195635c2018cb1f00aa00c43d08b2280632c7c096805500620de4425804f1632136c5844031807e2c7458d80310112071a046cb1d06020bd4120403f963e00fc046809f8112071c5e4408d963e015409f4089803228ac0808088807f015400c808d0f360e0c17182ad013e0f1401f409f813e01540468360813f0e0c1718055003202343408134811b0e0c39a404f988202344ec8a9f003228ac0808089009e336c452408d820602341a28b1b009e0bb458a408d809e2c5407d8b1b06560df41768b16809f0064515804f13b203f40448101153d013e01a8055069221cc152804f10a20b4c2808b41011a2c6c1ba844707310236046893518820be458b408d806a0762027c04f1636044458e404f809e324c4ec404f963a0064515804f003e2a7c0428101011a022458f809f150a304458a83ab015a29742e7843308e102b608688b0813f2a7c0468b1f003228ac0808089163a027c09580cd0ba202b2066c5e10199023600c8a2b163a040404483c9011902a60d88ac303722c2c0278db503e6015410d4089803228ac054808882230bd408140898112044458d8b1d061e0c4c49a408982222c6c04480191456007c09c893503422c6442b85bb17920c442e882a30f362c840628b1f047e0ea401f867b05ce0fac5618d9d0992057c08f41a1827231045e441398bb6044658d80191456007c0278b150d6216ec2e882ed162e044462080c506ae0ea401f8a6c826b00fc1f64111803228ac054c0a7015206fa07ec34101f70dd426640ad803228ac07d80a9163a1ccc05640cd80aa33441ba80191456175c14f80cd16161f240fb885c819b044402a8cd1019a2c8c07e810398822c5a07ec11106e207a2066c1f9040a2c2c0418b12815b304458a409f94ba0f34046c88f162d020e04887b8807f015401f804d163624d404183111641020e01f82a305c60e0c03e80550cf615b443b821e81030cc419a82d3006a276201fcb15163606841828934803300fc58a801906e62c7201fc081163600fc58b801907222c72040c03f162e006417a8b1c807f00e402a803f008e24d201fc03f1aba2c6a01fc019061e2c72018c30f1269008e1bb82e4803300c401f8019162a00e41de82a30552205c27986288033020402a833919a624d401f89d9006210cc1fa8b1b08820ddc54f8b1f022e023458c83f9150a006409c828300461ab40928b13050a1c4c58540198106006419b811700aa213c42885df0bba33e443589b503ba082c03f860f1615023662080308103020458d80550046334c49a8031060a0c4458a8b21077a077c69640818362015419c802319a624d401f89d9003200c4219884f0882111c1bb8a9f163e122c08b87e3116a03f465a8a84807f))) (q (q (ReplayFast.packedGroup 6 0x1ecc1cd807501fe026c0de8a290b1a1664290855d099607ec5698a0481ff167c0348451067e008c1cd807501720d2407283070f6603fc08e81830ea21a1c4068a9b06c20f1a07fc59f00d2114419f8023073614cc14b80b90692039418380270f6616640b485210ea21574103849f18b213e414740e58046167c66f833f01ca2f1c08440e580d203fc06480230b3e1ecc09a80e5144206fa09ac9a9024e1d1466f40ff80d2008c2cf83c7133613a42938931183101a6011859f00d2337c19f80ff178e043207fc0690b3e0cfc07f8da519be26a401185331af6182c0138c170f66033414d80af0b1a031c510859480d3008c2cf80690a7604742ae84bb02330b440678ce7023204d41eb8a4519c626f209ac6bd03be1b2a08cc6fb1172057c1ff81df0d7901a6034879f142a206a034c02300d210443a986c30d9a0ae41eb83b480d3033c0118119071601a437d813505be12fc15a8cbd062a06040bc8691145a276c0808aa0826b336c011817906421f6c0c1406999b6008c04d84f100d2002c0c0817906410466011859f0232176c65e8181061a0b7c3e087b304b504662cf88750871040e09a8103119a06444e64103832e04e207ec18b157d023627989b28047167c01180ff011a0b6c0b78cdb004e02cc0008798811b023401180fd0232040c03b83930096061e52c8a5a8207008c2cf844d00460464081808d01fa167c07f8187019e296456a88b6830f061c0118cdb0232040c04680fd0b3e03fc0fe83c7077e19cc290855d0996068421880791b3605f43a841fd8b3e0a5c01180ff004e023407e8533056a0d34651875103fa068440041fd8c2e10c403c81830a76157425d8a59045e1b720c3c02302df167c22841198046167c2288103011a008c2cf8393142a0c1c29d855d0976296411485f70c4e139c45c86cb0e960caa081c0230a66337c081860b0a8600046bd8c1706a20432081c59f004603fc04689a919be3694299860d020614ec19f8027182e03340938619102a10c2081c4cb0f3e0bea046c59f0046023407fcbe70899023601184f30b3e26cc08e8641011903f62cf81690d0e047427980df0c82346c046c9ab004f16dc1b283cd09fd008e07e8027004602342cf890901fe040c08c816f144a1d4c16f817915ee0c4c563416f82b629345198193030e23a46d18a2e8233047452c8ad51449040e04680fd0c96040c08c84c90c2e29644404119804603f40468909004e03fc3e28cf30c0a2ca41748a5b0802056c0c48a4d11d1040e2cf855d0a761f14594830c81ff0a5c484853302d2346c27985b7194631a42cf8169023a0b9c6768d1b020605bc07f4103929a059449940ff92121fac474816512fd03f627b802700460234299840705b6109c00e80fd01fe0d8c204815f117103fe27b80ab046a26c207ec60119de037c05980ab0bb63622059c5c50b6e0f2c1b24027804620cc04680ff0a66167c4ce80230c9602cc52c86af045217bc2fb8627004e040c35186a507aa03f4273410384861b72013c6cb004e1a82059c1690166242451240b382b6057c38d882f0e29008e04680cf01fe14cc2cf80f51af624243e98d1514b224ac577802305e60f6408c8af6804702c405985b70a6624ac577830b05e60c145818af700462bea07fc909066d03d6429868719de0074600408d845a023433980f50ad600dc54e40f5845a02343348a590692102416d86731a8a0d242a1828301ea32d407f83a507762fac29f836b002e040c08ccc41181e0d5a081ca5b16521d444908bf715a6331454b8a8313a61d2408c8b4881ff0a5c1a484091a8a167c29983bf020602c407f8a5b069a328c3a8817d027701d46c340ff8a6631ac29d8c350ab903d63398bb703fa29f4112408d8692150c198859f05060f041e385271b960b2416d8169011a087452c84cb06a60cb452d82e30f320aec252860511360b944d78633086a04ec4ea408d845a0f041d280f5078e0b2429382db0b3e372c25d82b5105a185c1a98169011a29641178a251506274c07f8694845b167c11683c1078e04341a98c0c811b0f6c04686d4845b03042cf837314b208b42f7823b0db90e660ad815f0e410e460558d470fb204221becc8b0e52284219bc59f066e203a1b9c80f0a4e2c421b8c3e71b310db656a88da86d724ac49282ef0602249c607892886d3057c3604367830a34344cf824e86c311f426543498bb634541e3434588fe05a2186c65718d60c321a0c99f18650ce620281d2866f36942db4335866a0c24180898a866b2f2c1878978866733bc429432d869a0e5a195c3d7075d0c8663b849106120bf4592431385ce0ba400984ac852f0a5c49b86e0852f167c49b81790062267c6798296860f18fc17142e591be23740c9818d14310aee24e87991b390ade0c98ae2855f07e441a42a998562572098c1310d650a9669c8600810f1174264881f01b6121404387b502f90a4619083c684c3036c11f424b803a36a2123cce31171032e01c857d019636b42398458848713bc44041d7917a075a0fdc51903f5020e08a808282e7127c0b942418176235a0f5c07b03d506f62d081bc847f1174504421d8ad220b2105c12511e104be28b8d090ae215bc329832303961c940928d4d02da04bc3c0420597d60f020fec52f0b1507ee293862c83e7104c0fe41eb80fa1c220b7c03b02dd) (ReplayFast.packedGroup 6 0x99c00e8dc3033501c61ef84c3098e09ac02085450cda18e43318bf50cca18bc2f882670eee370c1158717003a01c43b8426383de36ac3734071883620dc201841b1a6e15ec31b843d04ca098c21d838f00e2176414f83fc82db07bc07f8c1680c707bc2d084f7051220cc6008065190e018c329816d1abd0aae5ca819112b10a264a181ef83de14d429984ce850f180417141ef8a6608f206cc25f045617bc2fb85f10556189c30483af0512104c12f85fd0c121a1462580d9050e30c46b581ef012210843a042fb8ad235ba110c237107d054e00e85a112622ff41108152845f2ee4413822e85cb2b743e2892e848f033c570824714390a861f68022852f1cc44f7868e85230a44135c26b04cd0a4629c86e2837f06fc296428f9b5e2d420acc76702b2273c4f3428582d2247213ec5670a8d007e00f81130ff109ae13583df09860104136c15710fd09ae15084c283f307e41d94253905608542128a0a8487159c1d0832e847704dc65f819c845f29244728311149504a609483f083c7192c22d4139899214ec225403f827200fa041c11503c63214041422d8ace36e200ec01d1451089668d85db090d081e60b81070ca60c8a0fecba70e7507ee1658bea83bf0c7c01441d180ee31c431e4021884600820a9c4f5003a054a0e4c80f0995070609281271af906fe2ad89a2835f362c19e81ae837b067c3d6416382c62da20dbc97f0ab6260a0d0c3e9004506364cc8396831719dc0118236830f191413e416f836a06e456841598ece1f2c0db8ad6827304e40c68199166d04e65878b70826b01a452940198b3e227c450851f00320a7409a806f19121e0a09ac5ed114200642cf829d0dc233cc018848f0322141c4b240199142167c14e8cf3155a00640bc88a10dc1048e497811d95fe0be457c40eb80f209ac0758123020e04244f1886704a504662d0810908d622ea07fc353021204340578bb281cb033c29b8c56819713d465240b998fe0752044c1790ef501a66bf81da80ab20ac31d402b9b5605b2013cb4f16ea0a14553402380aa2314015859f0a76157402a84a5004601a41cb811d004e0b4421c40558056008c034859f004e242408e853b0a66022468d81690b6e01540e882211aea23bc3bc40558b3e00ac29d855d0976008c013811d02320154086408980aa0224086859f005614ec2ae84bb004e047401181188113167c015802300d20e5c08e802705a20a5c48480ab01120a3406580df0171032e0138069005602ac011859f072e047416889090a76157400880cb084e263c08f815f0c29015614b80270b3e00ac08e83331a2a35140118069072e0b44484805501120a3405cc6d710aa08c44a74055804e167c015811d00d23454011839705a20152059c3430d4900ae2cf802300d2009c484839714da1b840bc82df166203fc5e940278b3e009c1df85210aba0e8c034802300560e5c1a480cb084e2f8444d833480ab03fc21c402b80aa00ac01383bf078e0324500859f0682230c034870f00aa00ac01383bf078e0324500859f0682230c2938c5d07461484312839106fa070c0e4875105361e8c19c40278056009c011859f023a02e42ed84bb0c4a01a40728c5d01c6109c05940e5856a139452c80e4804f02e42ed802b0c4a167c6358027108a3172072c22f038102e62ed802300d2167c2ae853b072e0c3202ac59f00aa02e41df847f08fa0dfc2ae40b980aa167c29085270aba11ec62e40558b3e14cc67781690c0201541df83c70a4e316c62e878f039a346c011859f077e14842ae852f00d2132c1cb80b90196109c19a894b138a253a065c2bb087102e6015859f082e02e41368c29021102e6034889a80ab18040118b96805700ac68d802b0046015401d8795005601542cf855d1b9614741e0866908fe20b202ac3c3005601a4011859f01ca19a41e3402b819601a4011859f00aa02e444d83c70afa00ac09c813501cb04740724135913604d209ccb0115e20c24496413598160da2072c2e71a8102e62cf8023017203942ed8055019601a41cb889b14da2bf44c58189166503966798d55023a1d1a05cc5db00aa0a5c06580690046167c05c80e501fe04d42a88139023a0e5c0c341398b3e02cc07f8069004614cc4598183133e0d9c1dd807500f219d407987f711361abc47689771192064c44341358b3e15746e5853b030219cc1e040ff862614ec252855c81cb02e42ed8055019601a44d780e50ea2357444d892d061e2bf2072c5db135e01a42cf83db02be02e43a88c6b023a1b5202ac0cb052e167c2998c4d0a7235f46ce8d4b17b20a3424f80550ea2176c14b80cb1afa0a342cf853917b231346ce849f0a66352c02a8751078e00ae015829080ab159c0e2849d00a9032e14b80690046167c29980e50196149c1d1842718761e6407f828d1946188c2508c5902b21eec0e78931039a0d2469183bb14b61ff41b481df0d2903fe03480cb1a7a109c1d180ff18e605f409a8673078d03fe03480cb084e167c290855d18760e8c1d28527004604e440680ff078e24c437841398f322f9c09a875119a60f1a09acbe70046167c2ed87990ea2200408e881f0e8e05f207fc169101a11f41e340cb87820efc03480230b3e14cc61684270aba159c06540e59a0629f46c083c080d3167c22680e500d20d2405c80230b3e114419f8307004e)) (q (ReplayFast.packedGroup 6 0xb4c3d5802f01460864046c5390ace021c1c581e5047e17b202dc04d008a062c0e083e905a21e6c066831b08f204fa022c1c108460334010805b00ea0abc04680450f36332402681d306b213cc1388237045d074e02285670b3a0992022c08d00b6062c1f480cd0382108c2ce80750a7207fc3af804518820cbc0068047037d011606784c1008a003417181be811b016c03a818b07d2033404681d309e602d412141d3811a062c066835506ba310405581be811b062c07f831a80b7062c1f480cd0382108c212807f011a016c0e980ff0649074e02d8357021a35ec617408d83821094211807f011a08440c5855b0382108c066802102d2074c117879f1ab631041ab8099076108be0b4811b94b2046a108c08d03160fa406781c108460334010816903a607bc3cd822f11722964091c4c5024507be0b480cf01f622e452c84c515fe24bc1828af283a7176c02484c1001a0cba09fc0cf03dd023627981d3042217b4166818b07d2008429c85670b3a023409f838b047e0e840b3423f923a29e414682188423062c0e0879b07d2033c06685390ace132423e8473044a0e2c0f241d389e6062c0e080cd00422efc6528d1d0f3e06fa0e0c0cd0b3a113a0a7c385072103360e0814f03160fa46bd8c27019e11046ce837b104a14e467580210ace09d417d80cd0c32082c0cd867f08ba13e20e0c14f03160fa42208d9d0a72033c1bd84410ace070405780cd063d07060678ceb07b211b20a7c1d3031614e422081c119d620942b3814f06a20c7a0a7c14f0c31074e0c581c104e604320e0c18b07d22b54115818b07d20f4c2fb8627186e1b3a0d7c9e50e41032e57581b913e9030e0e08d6080b324041fc89728043062c0108d1b0042159c29c83e90742167402c844119d609743cb80c309ea28a4136875f07d2033c6628139046e00c4398898881870fa401080590ace167412e8797019e110429c80cb074208440e9855b035e0eec15980c30f4d06be02c84411b3a00841f485670b3a097429c83a104220dec0d742118ace0b4416b838f0512089a0e9c3890a7201642208ceb0b3a00841f48d9d06f6159c12e81d3035f0a240d741d398ea033c5f481bd1265032e6ce8d2b1aba303c43084a7168a180202cc0591a561f5c6ad80cb0042016469587d7050d01662b380210b3a097429c83e9074224c40df82d100760b5c27b8baa8043008427b831a8043074c1f4802100b20264050809d00ee01cc1088d5b18820b8c0088d7b0e7e0fa4078823f0ab60a5a11fcad501f508460e9802100b20fa4050809d0ace16740df893105a107be56a822e83cb06fc2ad8c9d023600c40b289b683a7008402c80a11679016601081d3084601620e9c2af0a7201fc1298606835f14e40f787e680b320942b3859d038e016403f848b0b0d01666ce859d00f60e1a010c5390b3a01640e981af004236740f2837b089d079602c853903a606bc0108d9d19d60794505858704ea122c2d2839b06b601341d94021884a00820d7c18b00b215fc0d783e900ee01640e9853901461104675821112de08fc2ad83c6847f033c398867f047e0aca1e3c1d315a624720d7c3e900ea01640e985390ace16741e3826d035d0f1e02480590786331c68a85db19b601cc39f800901e2043c1f484f505650f0e27b89b287770fa436743b596c20bdc5ad42b38d2a1a44159868e83cb01fc42584b681f7079453b80fb11cd07960f288ea87130fa456a4059831602ac29c859d00b20a241b4844b0ab60e221d9c539046e112c1c4c7b10ad901660c5805901560fa42ce8273089e108c1c4803505a232f427a823f0fea18c42ad856c871314e42b381bf071207fc1c84389837e34ac2b3853906c20e241b583b18ab60ebe252856c8713142c24e84ab123909ce220809b0ec20e6a02cc0ab07d214e42b3859d1262016416082d1048611041cd88250fae0e22121c5390ace16742c382430fae141403f8c59103e09cc11b83911345090e265876f0a5907be0f78242840f07bc103422d83de08b213ec1ef04f906be0f781ae81eb07bc07a40b983de02e21d6c1ef112502060f78080827f07bc09f43ab83de0fea1d3c1ef0dd50d2e0f7834a874307bc477439383de1aaa1c8c1ef12a10e3e0f787a4871707bc2bc415583de05521bec1ef18690dce0f7898686d707bc30841ad83de06b20d2c1ef03490da60f7840686cb07bc4ce436183de1eda1a3c1ef0e8502f60f780bc82eb07bc0ba431b83de0c6a1a0c1ef18a9069e0f781a6867307bc64d433783de300219ac1ef11650cce0f787d0866307bc392432b83de1162190c1ef08150c7e0f78c9e862b07bc66a42a783de328a14fc1ef182d09b60f788b484d707bc62f400383de000a0a8c1ef02a1099e0f787d484cb07bc1a3425d83de1e3a0f6c1ef054d05260f78148838f07bc2ba419b83de14c2038c2370bc9015e0af89ec803b0f7c00e40418c520ddc6ea401d84da130c020801d00ae071c330875880af130c020801d011e131c02b864b17de33d4402405783de099c135804109e6131c3a18c170a4e147429285290bf60ad4233860d00e207b443b8029085e1e6c4e180570e7a2e2c25c407187ca16cc509401d8986010400e899504ba1d6200ec4c3008201c41f2854109e6272415a84c70a921994310801d0c960eb200ec041098e0f942a486650be2) (ReplayFast.packedGroup 6 0x14408685a1051a156c2a98a73053e00cc48e899f0672080408d852b074e34fa019c169006613cc035416d8182041c09380510b420a6c302821b0f8e0a7c0b68430823b0474172416d852220520b5c831004608f20b3c29d038e02640e7804e82c7264c31a8904827f04fc55a8abd05fe245209fc13f05f20bdc48d413f92220c4455d41358342032a095cb9f07f22a2a02ec05d09fd014e35786970d16014c34d40bf8a76277c6a4845d073a05cc2b885731b96066a057c4bb003a04ac29d89c71b6204ac05f84bb003a14ec6ae80af00fa0dec69f84b30a4a000a057c0af026a007409f87031342021c1a7810c827f04ac05f84bb003a14ec63384af096a080c09f817c82c3234417f80cc827f004c135814b02860cbc44289ac817f0074095853b097614ac6e585971aba12bc25a837b0b9502be09580af06f212ec00e853b138e2c1c21440af9aba319c05780bf1822136205fc12b026a007429d84bb017e0b541ce81ec817f04fc057812b02c202fc0114161897604ac00e853b138e1cb205fc3bd076e0d3409581350976007429d88a105b60a9c1ce8263062a02fc0b080e0815f04ac09a84bb003a14ec68480ae827f04ac09a84bb003a14ec63383f7027e02be05780231142167c1db839d062a2e6c677834d04da0a9c079816180f2054e0018a0e827f319c608813f02a60bfc55983f914fd054e47e83f9122502be6ae84bb0256007429d89c7065a2c1c09a8d0901e2003c057820518ce1cb462e8559154e0bfc486413f92320bfc55c4135897604ac00e853b138e0b2c1cb412b826a12ec11e812a826b36c43c2401d803a36c43c1401d897600740d08220803b12fc00e412f85f22e82095c83f019504861f781210abd02062b38080812f025c0e8411f804205c2021c1250085046e294836a819b033408d89e1036627a208dc16f0ccd0466553855b156d04560b485db0235043e0b4809514b2041646d8191143103ee2b3826b1809034e0a4802a81a3058411485f50bde193c2ff81e8819b2b444e881b515b1007600e87888197007437140c38b3629e2048c4f3058a04aa041c091010502d6055806f02690296391820f0ea9028e4e5819a811b1cac39c402f804615c40d0816d0aee2a8c24a80b5005e07dc30c408580761e4a031c0850ae2018c0ed80ab010a15c403181d50c3a085c26b4063810a023402880650156018c2e28567113502362b885691abe194c0844085810a01bc2b78569053602ac2364085826e021404680291882028c6498501137d028e051857100d21fcc08640a3839604bc084408d810a01441468c75049a135c2d6858d0b8a159c2d484bb0b0a047a042c157011e15a402883970b4e07f40ce85670ade095c1468d07049a135c2d681f90b1a16e432a405180a228a427a808f068e04640558153026e0a345394063814a08ca028c0631b4a01440468085039e08ec41640858b4202340d083ab1b4a014404280230ab6028c26b831d032a1022051cbfd011a008c6d281a10b420eac02880850aa6156c48e8a71067a0ce2046cda500a208f4042caa3026e073c14f405180a2130c0d086e280a3168408683f301a2002c53880631b4a04346bd808d0046182c2d0810908d60b44017832708820eac198805115460f7426f88a70062070c0c4864d09b6256a028c0631b4a04346bd808d0046182c2d0810908d60fcc168802f01a2005c1d581b101f2156c0eb8a0f020620ac0cf828d010a0d7c2f48bb500a207c408a8d76811b018c2d083ab082a1b8a043c00f18f9016e24c84a3033500d65c38b8107f22a1a017c59d089e0fa4010859d006a245c29685530f3e1e641c18d7b0026003407d8045072200bc33780c711a6097c346829b00b629c4415817708c501162d3831d0606137201ac55b07d200d40df879f0f3213240698d3b0c0222e40af8ae112460c1457240358a9e156c1f480210b3a06fc3cc8383026e0e9c685802f9af608e40834021831603340178035037e011401a81c100421e64009800d055a021c29c856702ce2474255833918b1021e0c581c10f320034009879f008a00d4010855b099212940b5856c808b0abc0e08425084601fc04c8035005e062c06683e9004206fc3cf8799002600440068d7b01860414022805b83de059c0dd404583160fa40e0802f006a03340df879f008a00842ad84c902d2021a01ac1c10846109401a82af0b8500d60c580ab004200d42ad8d1b198e016c025804902b201d400581a8810f2964123405b831600d42ad818b015600bc06683e90042012468a871f0012016c5264035831602ac01780450382108c06683e907a600842f68d1b198e00d40248d15001200340618329020a043c526884d0dd100d601a808706060bb44fe8af90372058a043c3b501960bdc4fc81b915e500d601a808705e22d7457681b913ed021e5b68aff037227fa01ac9fb16c606e457a402f805e02ac0108045005e21cc03a8034805f00bc022818b11060fa4623805b8186041201ac18b008a0fa4168802f0382220c2118425019a008429c85670b3a01fc02d8219014600d419981390a7229e4105810680b7062c02283e905a200bc44185390b3a0434043875d006a09f2017c18b03820fa4022888305a21e6c06680210b3a016c03a802f027e176c634808c827f22a42ed8cba805f01d445482d11106)))) (q (q (ReplayFast.packedGroup 6 0x32c6d280bd00ba06842cf80f701da000418e84dd181e0bc427f40f786ca0e5a076c0cb0b3e31740d0839706a2042445780f681c7032c01180c90aa602f402e81a10b3e159c07680e3037a0e5c5088a210726145413781690772054a071c0cb01c6159c01180c91b4a154c05e805d034214b40e2839113e2001a076c0cb01c6008c0648553017a01740d0859f09ea091424280071a4a08b41dc80ed020d0166092816d00b206b41858167120506b65e283f915190166188830300b105b60b68311060625e20b6c98b06162f2a092c163151e0c140b640ff866a2472064c0cb017a06842cf85ed01920d9430980cb00ba02f46d280ff114201ec085c2e913450326065805d017a167c2af8521078a03241bf810b05320a7409288390211042e06580bd0b3e17b40d086130032001a07fc0cb017a167c2f681a1072e2c1c1b28612817b032c01181a10b3e156c01580bb017a07241cb40bd8196008c6d2859f0ab602ec015805d13460ba414e86051682132a02fc05f12f2262c176898080bf017c18282f91781017e5e582f317a90176065802300be20b402e855b0177369409b405d8196017c071882d043a369418e80af00ba31046ad8ccf0051017e0658023077a0edc0d08571037206ec2a980ff00be13d422e8d0f017e041c003819b04d602f4113405f819603fc0e18023037636942a981b90ae213941de83b7056a06842cf80d300be0d9419b83530c3e06b408581c10176066c48e84a9035e058426285ea835f07840d741c18d0209ec381826b1b1d017e065802317360edc2b881bb0aa6034c0e18da5037213e402f807d0006247202fc0cb00460edc2b881bb0aa603fc0dc83bd1ab60e7418a805f021903fe06581a1065a032c01181bb0aa60edc2b881b9066a070c07f81c1039611fc46c41cb819603fc0e080230376154c1db857103720cd40e180d311b1070e0658023077a067207fc0cb004606ec2a983b70ae206e419a8da5051a03fc48e847f0109070606580230376154c1db8571037231ac6d28625066a070447d82f7127625ac11888f6838323d449c823112d106fe04b89588377032c0dc88a118d606846d281bb065a025e0978097172906ee4b18959015e04ba0dcc0cb005621120cec10d01fe31220c4c80f072e1db423c82e7134505ee396890e82ef032c29d84c90c06343c51a417598d628545b9830516ed05ae0b5817512d20c245d8417585de0bcc4b6416b975a259c17e8ba882ab25545bc82fd06122dd46358b72822b1e3407784a503ea35543e18ac1134503be4aa8adf03262d2a060c12f1729025e1888b8e810f00c4155826914a204ba02ac375065d013e2138b9e807b0b7c5ed402b834200ac04b8023072e0b6c594859f0ab60a72015c023007a0edc015809702ea156c0d0859f0a760a6414e882d0672013c0e68031133229b4154403d8056025c0ba80230ab6167c29d89a318820a7414c81f7007a0ee40b5837d00aa15f459d8799006901560848249024a01fc0e28cce807b167c011855b0a76025c0ba802b1346129424b8055053a0f14416816b0a5e07340e1803d02a901560278c5c8057132404b81750046156c2cf807300ee00ac1de89a31882317402a816b06ae13e2015c0230ab6167c14c8077012e05d4011855b034214ec0438889067600ac4d18c4106c2088c12080348057167c04380230ab61be40d0853b11120cec03b84c9012e05d41db8d5b067203040bb824903361194015856d042a0452060cb8f173e0f3c53340878992025c0ba80230ab614ec06083b7010e257419c80311b5e06245a88ae5042a05a2043c077012e0684011855b099205d40608d5b01de002404382db022903be03b80c11ab601cc0bb80ef0e7e04520bbc0771ab601cc2148c8102ed030603b89a305260b8a01ac0c1006a0c1447f41758046052e2ad859f0f8a0a7204bc14b0046156c04b414b8296025e09b8cdb012e012a0a5c5670ad2149c2ad83bf078234540a58c4103be356a0a5c55b0b6e13fc17a85a7182235b401441458ee6245417a891081630b0c16582db09ee132429d81c71ade155c2aa81450782052c00a80b119de0d241be805b0ada29445e7414b801e05440a48315057a22fa0a2c4f7038e15542ab859705b635bc165853b0a5e0e940fd814b028a08d46ca827903ce1e320a2c4f703f6132405a814500ea01f46ad819c828b051421383a50a5e037c13f827903ce298c5bc83cb16f5052e0ba814b02f6039a0dac77902861cba0d9cc4100820d520d4ca5915c906761cf8bce82ef23fc17c8b9315120fe45c6404180820e5a097c12f05fe0bdc4ae412f825e258a0b9c17112ae0be45bf417185da0c144ac416f96e60bcc5ba416d95222f941fc8bde82cf26141fc898a826b0c3c4ac40cd8e9a234417e80cc82572e0c4ae82f3171d031e226833f086102466348090818304ac5cc406b91e629a417e8a64808723841798a3a806700cc09a8ad4806703042d0810d00a2041c019844f0136010c06385711a66324c6318029001201ac30c81f70156081c4d640c7818200cc02885a1021a113c04d89a9053e059c1a880ab00d62d5c00580cb0ab61f7c538891c8067030408685a1006601dc04c829b02da0084063416d8b42030408680330132300a019c0c102da032c08685a11b4a00cc0b5c13702cd00ce0b58da50f42) (q (ReplayFast.packedGroup 6 0x2ec0178d6e8053032c2cf8063066d007e47082f91475006607e81048003159c2b48019063a007c0318001028213fc17884dd0b82119a00fc003019e2b541b140198196167c3e282810095000606585250ae2147444f801909020b7400080631b4a05a402285d306ee0c643288cbf0bcd006616e85db0f36174c2e2831907f213640148bf90ca632fc03183230bcd000e06580230342017401a80190ab6176c01e80030ace2fe40a0842718821952001c0cb000600ac0298261098a1b72001c0cb00460064015805304c200d42cf89991736037c2a983b701a620b42ad803d0362176c1de81a10506017c001891d039e29b45038103012a007c53a405f8196008c00c802b00a6098401a8553076e034c2ed855b0426046c48e403d819600d401180190bb6156c0d0803c80a7032c0d0805f0276032c00c8023006a156c015805f1aba02fc0b485db015e0c742a983b7000612cc029819f1239017e065805f005600d401180190ab6154c02e81a100b3176c1db806d1ab61e6c03e889b0b8a0164001858080db032c2ed80bf02d22964091840f0b0602ca02fc0cb005600d401180190ab6154c1db81a10b3e207c040808500be12cc281806d051a366c214859280db176c48e405f8196008c00c8553006a07146ad402b819600d401183b70032154c015805f010a167c07d85db0ab601b448e4085807608b2036c0cb004600642a9802b051a0abc061405f8196008c01a83b70032154c2cf802b01f6176c2ad8369062e021448e828d042629e2015c0cb006a008c00c85db0ab60684015803d815e0c74196882c8057032c01180190056167c2ad80350bb631ac0a089310a0e1e0c01e402b8056366c0658023006a0edc00c85530056156c2ed8c6b00f2060c029814100bd014e06581a1160d00ae0658035034200ac10e832d0196008c01a8019043a0d14635855b0aa60edc0298209051a01b452c8783023901b616382cf07a210fa029c0cb006a08741a283670196006401180350bb6156c48e402b81960064011803518d6176c2ad8553076e00ac06a8141066a014c02fc91d00b31a1c0a48ba480a7032c00c80230aa600d41db855b0bb631ac01580d50282017403683bd03420824153805908ee066c0298a6d12a6191a02cc0cb006a008c00c85db0ab631ac09f855302820edc19a805d00da0ef40b48a59021e0164081402b8196006401180350bb6156c2a983b7059205a401580af069a0c7415380fe8057032c011805d006a0edc1de80190aa6156c63582c902d200ac2ed8141066a04fc52c891d021e040c10480598202077408e402b8bb613c46648141013203fa00cc03500be017400c88a9059213c405580590056132a00cc0190195017e065805f003300d4051882d0056211400c40a3806a176c09b405f80be00ae065802b1141017e065803500be06840578db1099605a452c8ae880bf032c01180350bb60164015854f026e0ef41db805d108a0cd4265821d08e611f40cd856d1b36254c6484059819600d44508055825e31ac0df403d99ba00f437040358196008c02a814b0196015401580230ab601740d08059084e017c4d18c4105d20b9c03d801101e200d202fc0cb004601542ad8137005606842cf84cb1b520e5a02cc0cb0046016402a802b0ab601740d08d2b0996268c5a3839680b3032c02a802b0046156c02e81a10afa19cc17380590c62132c4d1831700be19742b6405f8eea032a02cc0cb00460154015805d0afa0b9c2ad81a10b3e268c265839709e6092c10e8b290529015602e8055015634540248cdb0096331c68d800900e603c41e2852b090a29644438059098a1bfa02ccaf315fe0bb457c40558196008c02e80550a4214ec2a98019078a19cc32e81811a4d015602e80550a5a3104183838300f6017c2d8805880ab032c02e81a100aa20b405180c9060e167c06a84f305120e7c565816900ea288428680bd1239035606581a1072d032606581a100ba015403e837706f602f41cb80cb0b3e13cc14486050509028e06581a100ba01542cf80a3019207ac14d818d1651032602e80a300f6017c1e280d50a5a31041c1805880bf032c0d0805d00f60e8c5f9805f0f3214b202fc0cb00b231042c4889b00bd028e05180e2817b032c0c180030a5634fa051c0cb00ba068402a882d0b3e028c583839709e60da41a58be302d2296432f80cb03420e5c1b48acb00ba2c1c1838a0b013603cc05e8163151e0bcc57c40bd82c21a9a051c0cb0342167c1cf8acb050101562b38d0900020114213805509b1017606580230342167c02e80bd0192154c6d280a300f603ac58380e3808a0e4429640a38196008c0648da50aa602f402e81a107a6167c07680f70212028c07182ed060a06da071cbd705e62632051c0cb01ee03b407180bd0342028c213889b17c9028e06581a10b3e008c02e80bd0192154c6d280ed014504264bd8bcd05f2028c5e140f7819603b401180c91b4a154c05e805d0342167c07b810906220bdc4b880a381460d94536411b8196167c1358a70821325d40c8819703322c9c5768d4316b903de065802300ba02f40648da501da011407185530c4a06842cf830b05e20c0c47b897d188203dc009826714e224ec2138059048208c44b540f78f32226c4c540a3988201140a783ad07221e64173807d00b2046c3ec80a281db) (ReplayFast.packedGroup 6 0x54e0008726829f000434f411f823e032a0a5c00114190506000870c827f000443d413b80021f72099c2c1019504c60008606825b158c065412b912e032a092c8010195048e00088ac823b0004528411b8c06032a089c0010e9d043e00082588217000413f410980021a32082c9450195040e50b80ca8203000434e40ff80021c2a07ec0010a3503ee00081e681ef000438340f38cee032a076c001128d03ae000867881d300041f140e38316032a06ecd930195036e6b780ca81ab17b406540d1989a032a064c565019503162f280ca8187308c06540bf8aae032a05ec597019502d62ce80ca8167153c06540af8a9a032a053c54b0195028e29d80ca8133000413c40958002087a045c00104ed021600086b48103000435d407f8992032a038c001043101b62af80ca80c7158406540578aaa032a029c3e90195014659e80ca809f00043964035800203a4065402988fa1e4200dc0b502d100160028b9d0036013c5c7401b803600a43f4895c8053006c0028b9d061231ac5c1401b8196006c0028b9d111617942b180351b4a257418482fd17062e3c15184a500620aa43c8803b01620b5200dc0cb00020014554801b0a7615842ce872c803700045548005173a006c0288b8f0052033c0988a3d07c21a4a028c005173a013e17e82ef12ba176c5c1401b81962cf4002c04f00360012027c3ed0037014451e805700a62e3c00d89a3015627cc0368aa88037032c000805700a62e3c1f48aa9003603e416f86b68037014402b8053171e018c08380cb07d2015c0298b8f1552018c02883a90bb62574038808b147a006c02785551116210453381c70312029c089819d0a0203145a88b990ba2171c2f0820d026501c65548a3d13e601b6080810d00c70b7c34b404f81960fa4027405781960fa402b804f8bda013a02bc0cb0002015c1db853b07d201441e9888b0992176c01a80d312ba2b94154819302be00c45a886b50daa181c3ee81f5051601fc39f869480af032c1f4804f0b2e17b430180571346346c0d440578196165c29d88610576163c2c882e10de5013e44d804e80a3032c02880570bda2e8403183e9077a014c6208b830a760c2c2af895d0ae602ac669835513de0cec36386bf083a2e7a031c0cb00ae35ec031853b0abe16741f6406385ce014202bc0cb000201444458555002e2e0c68a8057004a018c174807d00ee21bc10f828e80c7032c2648035066e339202bc0cb00a234542a7888b0772014c26484a50682301a029c0cb07d21e7c695875a80a3222c5c78051002e34544d140179766005c48340519a2a04ba00bc0cb0a9e11cc1954005806a005c0028a3c806b000434f8acc802f032c6bd859d111624c419b82d90069001606580010b3a222c0028b5104321f1419b8050800b0004219888b0d721a7c00b895d1b5e015c0cc819300fa2e8457280530009005e0558049009627cc5548009002e01cc08087e301ba044c5334057911625746d7819903262e8457280530f8220ec4d140538196167419b4051819616742d3893105a200d2002c0050f8204aa022c00100e2032a021c0130eca068c127403381960f4c0eb84bb0ab604643b982f3154900be00082368057032c0008858805331ac6ab402387b61b6a00cc6430195000e0008ad502f5000602280cb0006008c015855b0002167c49880cb0032008c1e980291ae60ae415f87688053032c01580030046156c00082da803300a434c4003819600a401183d300062b5400c8045005e1bbc0ad81d8805f032c01183d31ae5006600186cf01960ad400180290056006456a80cf0046156c15c802f060a0bcc18586c51496293c2798ca5025900be0658023000600a4015801915aa00cc067855b005e01444758c6901b60bc417388e48067032c15a8019004600ac2ad800302ae056c244871705721c4200cc399003205a40018029019e00cc56a83030616236c66d8a228067032c0158169000600a406780230ab6289c01988b903c6293200cc0cb005605a40018029019e008c2ad804300a6176c5608019144e22e41b88a4c803301440018029019e2b5400c81991aaa286a029c0030052033c56a8a1e80a3000c01480cf06d9010e065802900460f4c0218d730a1100a606580290066011402880230056156c1e986a70456056c2fc81d90a260ad415c82bf08a61b1465786dc8053032c011802b0ab60004001859f0c96014c40780290c2e015c021888080af032c0298029004600ac2ad80010b3e0d9440785530db21b7435786a701a221c437240538d8a000c36786d900a61b740af818680a7000c32580530d4e18ac1a14053819600ac011855b0002167c49840438006015a015c02b00062b54022802b0006033c029805d11c2017c51d804305be07cc34b405f98d62854431405d8bb6336c0258049147228f403b800d05da0bac51d40538196341436e80cb008a000c0158ad5019e34140af82bf143a1e4451c404580061b3a01ecbd1019500ae0658003004600ac02883ec8057032c2cf8299053a07dc63280cb000600ac01e82d10b3e0a743ef86050532323c4d1818f05c500f6065859f05320a740158c8f004600f4441810c807b032c68280cb0b3e0a74302802b0fbe042a01acce5170500ae065800300560a82017c0cb0ab6331c66d802f14960c0c524402f85e20bb4527402b8196))) (q (q (ReplayFast.packedGroup 6 0x14c0008ad4802b005401080170fd20ba4089817512a9005e00380530002005c3a9801502ca2dd40bc813c802f001c0298001019e017400380530002033c00a8a370042044c1748a3b002e280a00ac00700a600040678021002a0174470805f0042001c0298001002a033c501805d1476005e00f800508820f3c51f40158cde097c08440019b4a001c02980b50002056c00a80170242006c1b3813f04d1005e0ad800700a602d41e9802908f20b4414481a501da050452c8102802b005c00289a3002a008405a844f020e0e0c0938430802f00040ad800701f2014c0108441027e007400b8027022600ac075848b004a1974662856c80570084089815b021a026c656402782de255200ecc0f06ee00346bd80a90219005e12b8007004200cc00b801d169e2e4c01380830842020200ec2f3169a2e1c1b78082802f23cc4b083cf12b100060108001002e03ec0108099026e001c4aa8b7305e60c2c5ba8b7d181e02cc1d64017800e110401080991aba03ec5318b7b079e2dd2000c0210132001c0298005002e006c014801d027203ec000401d80420264635801d12b205844aa401d8042026417c80fb16e9006e0038053016a048402a4017800a001c02980b502e6005c090879f089d005e003800502e604dc05a80b3075a1e642274015800e04dc02980b51af600540b982e705c6028c09084a500fa01dc04a8497019615b200ac00700a6009405a8883120e005c01c80f50236060449f4007802a001c01d4015803a01c2003c007008a285400e8071002a04ac5f3806b017e0f34003801d00e2011450a814f169d005600e8071008a005400d82df0149006e04f8b52802b001c0228a151726107c00d4007803a001c051806300e2029a003c01d000e01c401d4007800a0074046802b19ae31a4343802d000e0052015c01d00e200ac5a98a93014a0c4c050402b800a0bd4180804116fe1e7c0154041800a176c04640238082055a00ec045003a008c01d80b50192018c265851f09ea0892011c02300de1f8403180c30a3e0e04265401d808a007409b80b50126032400e40458146018c05a80ad027604740118005018e022c6ad8044804704ec066401b80462234034801b016a032403180a3012601c2011c069004602d4031851d008e001409f80da808f02c4034830105ea023404e87e1008e325c5bf402381e6008a058c0f30146018c05a802280d301a4056c0a300c6029e05a803a813f0bd417782fd000a2d34633894880d303cc3c58069019200ea034c0ad00d201f40c08013013e0bac16f8b4e813f01a4100807d0302004c3288ced030a03cc0a9872f012724c42654069830602b2020c031013e024c24989c0807700ec2ed803b003601041cb800505ea0c040558b7f188227bc1ed8762808300ec055801b01e6176c053804105ea01a460d8004814f31042ea406985de0f245c340418076176c00d8b7f0602336c002403b8076007600e808d0009007600d8a15072e242464c82c9003a132c5ca82fd12c500ee09b801b01e6028c09680c500c615cc0538005160e01046098c99007601a2053c0c5025a04dc045804500760eba034c06912b20adc5a7406985fa0f244b0403b8c0200ec16a80b102d1006e05380a3025a018c2b980d10036001454c804100d2313a058c0b10f2101a632480d719b1006e05180630ae60314096801b00d219242528b9080372d4c055801b15ce076c0af814081a3029c05180630276047400280c7019b027403780ab0295031e034877f011502fe3248ced19b1029e07980a7084e2e8a053c0f30efa028418980ac81430b7c5c8408d811601a463581351721022e0458301061e255a045cb85060a257a026cb7f009a2562034c2f505f2257a021c04302b203dc5a5404382b203dc56f819516f900fe1c6808c805702d4224401982c60252003cda1000d002e37e838d0ded001e01f8019099600fc0158077002600641758073001e002c40480430872001c0348487022a0e5c01080c680d3010c01f847b005609b4003c4610016003c40480730ae602d40538487028e0f440038bf2808701d400c8043007e11f40b34051809e039a021c0770026006417580a1087200fc015800b108a01c4021826d017a03aa022c30f1b6500fe02287af00e200640688073007e0c341cb80b5018d00fe01f802f018500fe00780450dea20440a180b5121200fa022c019002626ec068802b0e8e0c3402280a101360d34034801300161d940398075001e03a408581ab01e101161ca80508057038c03980750116006401780fb02a9006600c80a30ae600aa00cc07700260b8c022807f014601dc03980bf158200bc0718019179e10c444d80a1013601a40a78b54817f10e4050809b00d210e404d80a1017e011403f807501c603ac0b5811901fe03dc0ae80cd02d2096c4d782fd05de2492066cad318e6033208cc52f001e002c381807510160374569810a817f038c05f40e78976051418782f9023102fe02280a300ee01d400980eb0ca209ac0a88149005602fc07380710ad9059e0c1802f0ad9045627984ca81970cac429400180020452043c001010d02c605880ca8233046406540e78002039a0a2c1450195008601080ca82c70abc06540a580020292046c001011905860008c8c82530004094415b85f6032a0abc0010d6d04e606580010271) (ReplayFast.packedGroup 5 0x40078079025201ec32880730562366c03381a70be6010a006c00101be0044004800f01c201e40038105002604a40578d1100f6194405b800b02fe143c190800c8027000406f80b70022003c070807b00f234440828841001601b4051817f0a1e0bac128800d822203f452b400b8f7e0002002c12f000a05c404b804c80072b2c612839e8003000400a8003000e000400583ed002e004c1e184f700ca02ec62e800d0c52015c043400d80160004001800707da005c00984f715a6003415e814300c1004e038801c801b2b4c00380010006002c1f68017023a22ac00e400b801600040098397000a00340188125133e33cc676836701de00fc08740138032002c0018001000e004c1b2836700ae349c0438269054a04ec1754013800600040058137000e026400d818519e6060c6768181115601d403e80ef00260e7c17580fd01ee268c25f815906a6030402b81c6803704dc003801b066e019404784f700ae349c04386011a2d006e018809900e2045c0bc80fc8033000c000800b01aa00f40928133022a01c4048856d08fa006440189a28033047c05e8291160e197c080400d801a05e43b5400d871a0222005cd1501560434001c0010016006400380030002048c00d807500ee060c174801f077a00344d1811d0ada09a401b84750166039200fc0030032006c03a8183006201dc1748073000200544c48087099632541648d67103a1e9c4d1825517e61d5a00dc0190002000c00d8125030a267c6798ced030203bc0a6824f01f5006e00d80150d020b9c0438b470995006e003857d077a007c17389a3006604741cf837b0045006600180010146006c0bb800b0042001c09b81770146005400c816901a613dc29583b70366037448f89a28033001c2b68d27012a01c400c805703ee0a2407d878c8043001c005813700ee003400a868105c6021c01283b701a615b408e8020804b01dc00380150d020b8c0278032801b002c003857d077a19a417189a3023a15b2005c0ab1a2a012c2ed804919b601cc03b8009001a0014078873100160cbc1ab401b918a006a00fc0070ce60ef40be807500fa0c1c1cf89a28037000c0008015002e007c00d402180a2001200fc4bb0b0a1b7200dc0030002005400b8ad3014601b42b9801b023a06d400ec16914b2053c56b401b814601b42b980030002005400b8137003606cc4d1401b814601b42b98003006a2b4c0008007076e01641b980b8802f117403f8cfc802b0e5c53680048007000c000c007086602d401080530002033c00a811b0242005c00d8a1d02be021436580d90dbd006e68d860100521e9c4708a39181e0c140024017800e)) (q (ReplayFast.packedGroup 2 0x5fa002c00101c2037c6888003000e0004158807b016e004432880b30336002c0988a550ad9000e00080df0022038403d8079020a003428688070002037c0088009001e038403c8007020a004c09480b71a2201ec32882b1015e066c006890b0c4a117400a80b50ae601cc00584a90006001200ac0110012) (ReplayFast.packedGroup 0 0x1780010562344407080df00f201ec0078011016e1944001800500b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25727 : (runProg 6 (evenMask 217) (s25727,get4 s25727 0) p25727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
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
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z4810 u12 12) u56 56) u76 76) u91 91) u120 120)
  have u36 := (R (R (R (R (R Z4846 u12 12) u56 56) u76 76) u100 100) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z4880 u12 12) u56 56) u76 76) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z4898 u12 12) u56 56) u76 76) u117 117) u120 120)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s25727 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6232,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1172 71),Z7039,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R u45 (R Z2321 u41 41) 45) u61 61),Z3591⟩,⟨⟨Z334,Z6524,Z334,Z334⟩,⟨(R Z1605 u91 91),(R Z7302 u80 80),(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2607,Z3880⟩,⟨⟨Z663,Z6771,Z663,Z663⟩,⟨(R u36 Z1829 36),Z7561,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2850 u56 56),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6866,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2019 71),(R Z7742 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3242,(R (R Z5851 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6300 u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7088,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u43 Z2418 43),Z3708⟩,⟨⟨(R u71 Z370 71),Z6600,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1672 1),(R Z7416 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2647,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),Z6795,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z7595 u28 28),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u121 Z2956 121),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z1051,Z6889,Z1051,Z1051⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7761 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u126 Z3306 126),(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z6376,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,⟨Z1461,Z7146,Z1461,Z1461⟩,Z2485,Z3778⟩,⟨⟨Z440,Z6704,Z440,Z440⟩,⟨Z1729,Z7490,Z1729,Z1729⟩,(R u36 Z2680 36),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z6816,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z7639,Z1951,Z1951⟩,Z3071,(R (R Z5578 u56 56) u120 120)⟩,⟨⟨Z1105,Z6927,Z1105,Z1105⟩,⟨(R Z2185 u110 110),Z7800,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3380,Z6052⟩⟩,⟨⟨⟨Z291,Z6448,Z291,Z291⟩,⟨(R u27 Z1566 27),Z7245,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2542 121),Z3854⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R Z6738 u28 28),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1803,(R Z7523 u28 28),Z1803,Z1803⟩,(R (R u53 Z2741 53) u61 61),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u26 Z882 26),(R Z6845 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1981 7),Z7710,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3120,Z5715⟩,⟨⟨(R u7 Z1135 7),Z6975,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2253 36),Z7843,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3471,Z6144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z7060,Z1182,Z1182⟩,(R u62 (R u45 Z2358 45) 62),Z3615⟩,⟨⟨(R u7 Z338 7),(R Z6548 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7355 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2612,Z3885⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z6780 u80 80),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u36 Z1833 36),(R Z7568 u28 28),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2873 u117 117) u120 120),Z5234⟩,⟨⟨(R u20 Z973 20),Z6874,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2024,(R Z7746 u28 28),Z2024,Z2024⟩,Z3247,(R (R Z5866 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6316 u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z7096,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R (R Z2449 u107 107) u109 109),Z3715⟩,⟨⟨(R u1 Z392 1),Z6636,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1695 65),(R (R Z7448 u28 28) u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2655,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),Z6801,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1920 u69 69) u117 117),Z7608,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u121 Z2960 121),Z5312⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6893,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2136,Z7769,Z2136,Z2136⟩,Z3321,Z6008⟩⟩,⟨⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),Z6400,(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100)⟩,⟨Z1485,Z7153,Z1485,Z1485⟩,(R Z2501 u110 110),Z3801⟩,⟨⟨Z484,Z6715,Z484,Z484⟩,⟨Z1755,Z7498,Z1755,Z1755⟩,Z2694,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z6829 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,(R Z7648 u28 28),Z1957,Z1957⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5603⟩,⟨⟨Z1112,(R Z6939 u80 80),Z1112,Z1112⟩,⟨(R u43 Z2194 43),Z7808,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3386,Z6068⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6464,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1581,(R Z7253 u28 28),Z1581,Z1581⟩,Z2563,Z3861⟩,⟨⟨(R Z620 u5 5),Z6744,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z7529 u28 28),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,(R u62 (R u53 Z2780 53) 62),Z4926⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6849,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z7716,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5740 u56 56) u120 120)⟩,⟨⟨(R u7 Z1143 7),Z6985,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2280,Z3524,Z6180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6264,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1206 u56 56),(R (R Z7072 u28 28) u80 80),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u62 Z2365 62),Z3653⟩,⟨⟨(R u7 Z342 7),(R Z6562 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1641,Z7390,Z1641,Z1641⟩,Z2623,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z6786 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1837 36),Z7586,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R Z2877 u117 117),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),Z6879,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2054 u56 56),(R Z7750 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3259,Z5960⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6332 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1358 27),Z7105,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R (R Z2453 u107 107) u109 109),Z3739⟩,⟨⟨(R u65 Z421 65),Z6656,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1703 65),(R Z7466 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2661,(R (R Z4825 u12 12) u76 76)⟩,⟨⟨Z774,Z6805,Z774,Z774⟩,⟨Z1924,Z7623,Z1924,Z1924⟩,(R u121 Z2964 121),Z5516⟩,⟨⟨Z1076,Z6897,Z1076,Z1076⟩,⟨(R (R Z2160 u41 41) u58 58),Z7778,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,Z3333,Z6024⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6412 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1496 u94 94),(R Z7173 u80 80),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R Z2506 u80 80) u110 110),Z3808⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6719,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1759 u100 100),Z7505,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u53 Z2722 53),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z6835,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1966,(R Z7692 u28 28),Z1966,Z1966⟩,Z3106,(R (R Z5640 u56 56) u120 120)⟩,⟨⟨Z1121,Z6952,Z1121,Z1121⟩,⟨(R (R u43 (R Z2210 u41 41) 43) u59 59),Z7815,(R (R u43 (R Z2210 u41 41) 43) u59 59),(R (R u43 (R Z2210 u41 41) 43) u59 59)⟩,Z3415,Z6092⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6484,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1589,Z7268,Z1589,Z1589⟩,(R Z2586 u58 58),Z3868⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z6753,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u36 Z1821 36),Z7543,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u62 Z2792 62),Z4968⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6856,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z7728,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3197 126),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R u7 Z1149 7),(R Z6995 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3564,(R Z6196 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6284,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7082,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u45 (R u43 Z2402 43) 45),Z3677⟩,⟨⟨(R u71 Z363 71),Z6580,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z7408 u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,Z2643,(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z6790 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,(R Z7591 u28 28),Z1871,Z1871⟩,(R u121 Z2952 121),Z5275⟩,⟨⟨(R u20 Z989 20),Z6885,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2078 u100 100),(R Z7754 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 Z3293 126),Z5976⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6356,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z7129 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2472,Z3762⟩,⟨⟨(R u65 Z428 65),Z6672,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u36 Z1723 36),(R Z7471 u80 80),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2665,(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z783 u12 12),Z6811,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1937,Z7630,Z1937,Z1937⟩,(R u121 Z3045 121),Z5541⟩,⟨⟨Z1088,Z6918,Z1088,Z1088⟩,⟨Z2166,Z7789,Z2166,Z2166⟩,Z3373,Z6036⟩⟩,⟨⟨⟨Z287,Z6428,Z287,Z287⟩,⟨(R u27 Z1554 27),Z7204,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 (R u53 Z2524 53) 57),Z3833⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R Z6733 u80 80),(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,⟨Z1763,Z7515,Z1763,Z1763⟩,(R u53 Z2732 53),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u26 Z869 26),(R Z6841 u28 28),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1974 u110 110),(R Z7696 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3116,(R (R Z5651 u56 56) u120 120)⟩,⟨⟨(R Z1127 u94 94),(R Z6961 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u43 Z2245 43),Z7828,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3446,(R Z6112 u80 80)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6504,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1601 u91 91),(R (R Z7297 u28 28) u80 80),(R Z1601 u91 91),(R Z1601 u91 91)⟩,Z2598,Z3876⟩,⟨⟨Z652,Z6760,Z652,Z652⟩,⟨(R u36 Z1825 36),Z7550,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2821 u117 117) u120 120),Z5016⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z6860,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u71 Z2012 71),(R Z7737 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3231,(R (R Z5840 u56 56) u120 120)⟩,⟨⟨(R u71 Z1165 71),Z7014,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u45 Z2310 45),Z3570,Z6212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6236 u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1174 71),(R Z7043 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 (R u45 Z2351 45) 62),Z3594⟩,⟨⟨(R u7 Z335 7),Z6528,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1606,Z7316,Z1606,Z1606⟩,Z2608,Z3881⟩,⟨⟨Z683,Z6774,Z683,Z683⟩,⟨(R u36 Z1830 36),Z7562,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2868,Z5050⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6867,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2021 71),(R Z7743 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3243,(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6304 u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1279 121),Z7090,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2435,Z3710⟩,⟨⟨(R Z386 u80 80),Z6620,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u65 Z1689 65),(R Z7421 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2648,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z6796 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z7596 u28 28),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R u121 Z2957 121),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨Z1054,Z6890,Z1054,Z1054⟩,⟨(R u121 Z2117 121),(R Z7763 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3315 u120 120),Z5996⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6380,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z7147,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,Z2486,Z3780⟩,⟨⟨(R u26 Z459 26),Z6708,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1743,(R Z7491 u28 28),Z1743,Z1743⟩,(R u20 Z2681 20),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z6817,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1953,Z7641,Z1953,Z1953⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),Z5580⟩,⟨⟨Z1106,(R Z6932 u80 80),Z1106,Z1106⟩,⟨Z2186,Z7801,Z2186,Z2186⟩,Z3382,Z6056⟩⟩,⟨⟨⟨Z292,Z6452,Z292,Z292⟩,⟨(R u27 Z1571 27),(R Z7248 u28 28),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2547 121),Z3858⟩,⟨⟨Z599,Z6740,Z599,Z599⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z7524 u28 28),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,(R (R u53 Z2744 53) u61 61),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z897,(R Z6846 u28 28),Z897,Z897⟩,⟨(R u7 Z1984 7),Z7713,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3121,(R (R Z5735 u56 56) u120 120)⟩,⟨⟨(R u7 Z1137 7),Z6978,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,Z7844,Z2254,Z2254⟩,Z3472,Z6148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6252,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1183 20),Z7061,(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u62 Z2360 62),Z3616⟩,⟨⟨(R u7 Z339 7),(R Z6552 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7357 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2613,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6782 u80 80),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u36 Z1834 36),(R Z7578 u28 28),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2874 u117 117) u120 120),Z5246⟩,⟨⟨(R u20 Z974 20),Z6875,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2030,(R Z7747 u28 28),Z2030,Z2030⟩,Z3256,(R (R Z5867 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6320 u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z7097 u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R (R Z2450 u107 107) u109 109),Z3719⟩,⟨⟨(R u1 Z398 1),Z6644,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1698 65),(R (R Z7449 u28 28) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2658,(R (R Z4783 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),Z6802,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z7613,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u121 Z2961 121),Z5510⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z6894,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2151,Z7771,Z2151,Z2151⟩,Z3323,Z6012⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),Z6404,(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100)⟩,⟨Z1487,Z7156,Z1487,Z1487⟩,(R (R Z2502 u80 80) u110 110),Z3803⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z6716 u80 80),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1756,Z7499,Z1756,Z1756⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z6831,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1960,(R Z7688 u28 28),Z1960,Z1960⟩,Z3102,Z5607⟩,⟨⟨Z1114,(R Z6941 u80 80),Z1114,Z1114⟩,⟨(R u43 Z2196 43),Z7809,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3388,Z6076⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6468,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1582,Z7258,Z1582,Z1582⟩,(R Z2581 u58 58),Z3862⟩,⟨⟨Z628,Z6746,Z628,Z628⟩,⟨(R (R Z1817 u67 67) u107 107),Z7539,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u62 (R u53 Z2781 53) 62),Z4930⟩,⟨⟨(R Z913 u84 84),Z6851,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),Z7723,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3191 62),(R (R Z5744 u56 56) u120 120)⟩,⟨⟨(R u7 Z1145 7),Z6988,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2289 u100 100) u107 107),Z3531,Z6184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6268,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1210,(R Z7074 u80 80),Z1210,Z1210⟩,(R u62 Z2367 62),Z3656⟩,⟨⟨(R u7 Z343 7),(R Z6568 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1650,(R Z7398 u80 80),Z1650,Z1650⟩,Z2632,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z6787 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1838 36),(R Z7588 u28 28),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R (R (R u57 (R (R Z2948 u25 25) u41 41) 57) u58 58) u59 59) u61 61),Z5266⟩,⟨⟨(R u20 Z982 20),Z6881,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2058,(R Z7751 u28 28),Z2058,Z2058⟩,Z3260,Z5964⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6340 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z7124,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,Z2454,Z3756⟩,⟨⟨(R u65 Z422 65),Z6660,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1704 65),(R Z7468 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2662,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),Z6807,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1925,Z7624,Z1925,Z1925⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨Z1077,Z6898,Z1077,Z1077⟩,⟨(R (R Z2161 u41 41) u58 58),Z7779,(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,Z3337,Z6028⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6416,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1497 u94 94),Z7179,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2507,Z3823⟩,⟨⟨(R Z491 u90 90),Z6720,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1760 u100 100),Z7508,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u53 Z2723 53),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z6837,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1969,(R Z7693 u28 28),Z1969,Z1969⟩,Z3107,Z5642⟩,⟨⟨(R Z1123 u94 94),Z6955,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2242,Z7823,Z2242,Z2242⟩,Z3417,Z6100⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6488,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1594,Z7283,Z1594,Z1594⟩,Z2589,Z3873⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z6754 u28 28),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u36 Z1822 36),Z7544,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u126 Z2815 126),Z4990⟩,⟨⟨Z917,Z6857,Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z7733 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3201 126),Z5772⟩,⟨⟨(R u71 Z1158 71),(R Z6996 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u45 Z2297 45),Z3566,Z6200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6288,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7084,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u45 Z2404 45),Z3689⟩,⟨⟨(R u71 Z364 71),Z6584,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z7409 u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,Z2644,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z6791 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u45 Z1876 45),(R Z7592 u28 28),(R u45 Z1876 45),(R u45 Z1876 45)⟩,(R u121 Z2953 121),Z5292⟩,⟨⟨Z1023,(R Z6886 u80 80),Z1023,Z1023⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7755 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u126 Z3294 126),Z5980⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6360,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z7130 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,(R Z2475 u64 64),Z3763⟩,⟨⟨(R u65 Z430 65),Z6680,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u36 Z1724 36),(R Z7472 u80 80),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2666,(R (R Z4837 u12 12) u76 76)⟩,⟨⟨(R Z784 u12 12),Z6813,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1945,Z7632,Z1945,Z1945⟩,(R u121 Z3046 121),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R Z1098 u30 30),(R Z6922 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2171,Z7791,Z2171,Z2171⟩,Z3375,Z6040⟩⟩,⟨⟨⟨Z288,Z6432,Z288,Z288⟩,⟨(R u27 Z1558 27),Z7216,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 (R u53 Z2525 53) 57),Z3835⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z6734,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R Z1764 u100 100),Z7518,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u53 Z2735 53),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z6842 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1975 u110 110),Z7705,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3117,Z5710⟩,⟨⟨(R Z1128 u94 94),Z6964,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u43 (R u36 Z2247 36) 43),Z7832,(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,Z3447,Z6120⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6508,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1602 u91 91),(R Z7298 u80 80),(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2599,Z3877⟩,⟨⟨Z653,Z6762,Z653,Z653⟩,⟨(R u36 Z1826 36),Z7557,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2825,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z956,Z6861,Z956,Z956⟩,⟨(R u71 Z2013 71),(R Z7738 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z5844 u56 56) u120 120)⟩,⟨⟨(R u71 Z1167 71),Z7017,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R u45 (R Z2316 u41 41) 45) u61 61),Z3572,Z6216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6240,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1175 71),Z7054,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 (R u45 Z2354 45) 62),Z3610⟩,⟨⟨(R u7 Z336 7),Z6532,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1614,(R Z7322 u28 28),Z1614,Z1614⟩,Z2610,Z3882⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z6777,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u36 Z1831 36),Z7564,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2869,(R (R Z5055 u56 56) u120 120)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6869,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u71 Z2022 71),(R Z7744 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3244,(R (R Z5860 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6308 u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1280 121),Z7091,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2437,Z3712⟩,⟨⟨Z387,Z6628,Z387,Z387⟩,⟨(R u65 Z1692 65),(R (R Z7445 u28 28) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2649,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),Z6798,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1898,Z7605,Z1898,Z1898⟩,(R u121 Z2958 121),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨Z1060,(R Z6891 u28 28),Z1060,Z1060⟩,⟨(R u121 Z2119 121),(R Z7765 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318,Z6000⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z6384,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z7148,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,Z2488,Z3782⟩,⟨⟨(R Z462 u12 12),Z6712,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1744,Z7494,Z1744,Z1744⟩,(R u36 (R u20 Z2682 20) 36),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z843 65),Z6818,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z7644 u28 28),Z1954,Z1954⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z5585 u56 56) u120 120)⟩,⟨⟨Z1108,(R (R Z6936 u28 28) u80 80),Z1108,Z1108⟩,⟨(R Z2187 u110 110),Z7803,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3384,Z6060⟩⟩,⟨⟨⟨Z293,(R Z6456 u28 28),Z293,Z293⟩,⟨(R u27 Z1572 27),(R Z7250 u28 28),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2548 121),Z3859⟩,⟨⟨(R u45 Z606 45),Z6741,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7526 u28 28),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2772,(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z909,(R Z6847 u28 28),Z909,Z909⟩,⟨(R u7 Z1986 7),Z7714,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3123,Z5736⟩,⟨⟨(R u7 Z1139 7),Z6980,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2256 36),Z7846,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3519,Z6172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6256 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1187 20),Z7063,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u62 Z2362 62),Z3618⟩,⟨⟨(R u7 Z340 7),(R Z6556 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1637,Z7372,Z1637,Z1637⟩,Z2619,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z6783 u28 28) u80 80),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u36 Z1835 36),Z7581,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R (R Z2875 u117 117) u120 120),Z5258⟩,⟨⟨(R u20 Z976 20),Z6876,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u36 Z2041 36),(R Z7748 u28 28),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3257,(R (R Z5872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6324 u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z7100,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R Z2451 u109 109),Z3733⟩,⟨⟨(R u65 Z415 65),Z6648,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1700 65),(R (R Z7451 u28 28) u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2659,(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),Z6803,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z7614,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u121 Z2962 121),Z5514⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6895,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z2157 u41 41) u58 58),Z7772,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,Z3326,Z6016⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z6408,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1490,Z7158,Z1490,Z1490⟩,(R (R Z2503 u80 80) u110 110),Z3805⟩,⟨⟨(R Z488 u76 76),Z6717,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1757,Z7500,Z1757,Z1757⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z6832,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1962,(R Z7689 u28 28),Z1962,Z1962⟩,Z3103,(R (R Z5635 u56 56) u120 120)⟩,⟨⟨Z1115,Z6946,Z1115,Z1115⟩,⟨(R u43 Z2198 43),Z7810,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3390,Z6080⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6472,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1583,Z7261,Z1583,Z1583⟩,(R Z2582 u58 58),Z3863⟩,⟨⟨Z631,Z6750,Z631,Z631⟩,⟨(R u36 Z1819 36),Z7541,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u62 Z2789 62),Z4931⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6852,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z7725,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5750 u56 56) u120 120)⟩,⟨⟨(R u7 Z1146 7),Z6990,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3550,Z6188⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6272,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1222,(R Z7075 u80 80),Z1222,Z1222⟩,(R u62 Z2368 62),Z3672⟩,⟨⟨(R u7 Z344 7),Z6572,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z7400 u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,Z2640,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z6788 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1839 36),(R Z7589 u28 28),(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R u121 Z2949 121),Z5271⟩,⟨⟨(R u20 Z983 20),Z6883,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2071,(R Z7752 u28 28),Z2071,Z2071⟩,Z3261,Z5968⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6348 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z7126,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,Z2459,Z3759⟩,⟨⟨(R u65 Z424 65),Z6664,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,(R Z7469 u80 80),Z1712,Z1712⟩,Z2663,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R Z6808 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1928,Z7627,Z1928,Z1928⟩,(R u126 (R u121 Z2996 121) 126),Z5520⟩,⟨⟨Z1079,Z6899,Z1079,Z1079⟩,⟨(R Z2162 u58 58),Z7780,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3341,Z6030⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6420,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1498 u94 94),(R Z7193 u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u57 (R u53 Z2512 53) 57),Z3824⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6729,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1761 u100 100),Z7510,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u53 Z2729 53),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨Z859,(R Z6839 u28 28),Z859,Z859⟩,⟨(R Z1971 u110 110),(R Z7694 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3114,(R (R Z5644 u56 56) u120 120)⟩,⟨⟨(R Z1124 u94 94),Z6956,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u43 Z2243 43),Z7824,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3443,Z6104⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6492,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1595,Z7285,Z1595,Z1595⟩,Z2590,Z3874⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6757,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u36 Z1823 36),Z7547,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u126 Z2816 126),Z5007⟩,⟨⟨(R u27 (R u20 Z919 20) 27),Z6858,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u71 Z2007 71),(R Z7734 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R u71 Z1161 71),Z7009,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u45 Z2299 45),Z3568,Z6204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6292,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1232 u120 120),(R Z7085 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u43 Z2407 43),Z3696⟩,⟨⟨(R u71 Z366 71),Z6588,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z7412 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2645,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),Z6793,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u53 Z1877 53),(R Z7593 u28 28),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u121 Z2954 121),Z5293⟩,⟨⟨(R u53 Z1032 53),Z6887,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2080 u120 120),(R Z7759 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3302 126),Z5984⟩⟩,⟨⟨⟨Z87,(R Z6364 u28 28),Z87,Z87⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z7132 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R Z2477 u64 64),Z3775⟩,⟨⟨(R u65 Z431 65),Z6684,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u36 Z1725 36),(R Z7481 u80 80),(R u36 Z1725 36),(R u36 Z1725 36)⟩,(R u36 Z2669 36),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨Z811,Z6814,Z811,Z811⟩,⟨Z1948,(R Z7633 u28 28),Z1948,Z1948⟩,(R u121 Z3055 121),Z5571⟩,⟨⟨(R Z1101 u30 30),Z6924,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2177,Z7798,Z2177,Z2177⟩,Z3376,(R Z6044 u80 80)⟩⟩,⟨⟨⟨Z289,Z6440,Z289,Z289⟩,⟨(R u27 Z1559 27),(R Z7217 u28 28),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2535 121),Z3837⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6735,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1765,Z7520,Z1765,Z1765⟩,(R u53 Z2738 53),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u20 Z877 20),(R Z6843 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1976 u110 110),Z7707,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3118,Z5712⟩,⟨⟨Z1129,Z6969,Z1129,Z1129⟩,⟨(R u43 Z2248 43),Z7834,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3469,Z6124⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6512,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1603,(R Z7299 u80 80),Z1603,Z1603⟩,Z2602,Z3878⟩,⟨⟨Z654,(R Z6764 u80 80),Z654,Z654⟩,⟨(R u36 Z1827 36),Z7558,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u53 Z2836 53),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z6864,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2016 71),(R Z7739 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),Z5846⟩,⟨⟨(R u71 Z1169 71),Z7020,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R u45 (R Z2318 u41 41) 45) u61 61),Z3574,Z6224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6244,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1177,(R Z7058 u28 28),Z1177,Z1177⟩,(R u62 (R u45 Z2356 45) 62),Z3613⟩,⟨⟨(R u7 Z337 7),(R Z6544 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7354 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2611,Z3883⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z6779 u80 80),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u36 Z1832 36),Z7566,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R Z2872 u117 117) u120 120),Z5222⟩,⟨⟨(R u20 Z971 20),Z6872,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2023 71),(R Z7745 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3246,(R (R Z5861 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6312 u28 28) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z7093,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R (R Z2448 u107 107) u109 109),Z3713⟩,⟨⟨(R u1 Z389 1),Z6632,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1694 65),(R (R Z7446 u28 28) u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2651,(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u71 Z746 71),Z6799,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1919 u69 69) u109 109),Z7607,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u121 Z2959 121),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨(R Z1070 u69 69),Z6892,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z7768 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3319,Z6004⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z6392,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z7150,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,Z2497,Z3783⟩,⟨⟨Z473,Z6713,Z473,Z473⟩,⟨Z1746,Z7497,Z1746,Z1746⟩,(R u36 (R u20 Z2686 20) 36),(R (R Z4858 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z6819 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1956,(R Z7645 u28 28),Z1956,Z1956⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5601⟩,⟨⟨Z1109,(R Z6938 u80 80),Z1109,Z1109⟩,⟨(R Z2188 u110 110),Z7806,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3385,(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6460,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1577,(R Z7252 u28 28),Z1577,Z1577⟩,Z2560,Z3860⟩,⟨⟨(R u45 Z609 45),Z6743,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z7527 u28 28),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R u62 (R u53 Z2777 53) 62),Z4924⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6848,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z7715,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z3151 121) 126),Z5737⟩,⟨⟨(R u7 Z1141 7),(R Z6982 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2259 36),Z7849,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3521,(R Z6176 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6260,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1193 20),(R Z7068 u80 80),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u62 Z2364 62),Z3620⟩,⟨⟨(R u7 Z341 7),(R Z6560 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1639,Z7375,Z1639,Z1639⟩,Z2620,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z705,(R Z6785 u80 80),Z705,Z705⟩,⟨(R u36 Z1836 36),Z7584,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R Z2876 u120 120),Z5261⟩,⟨⟨(R u20 Z977 20),Z6878,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u36 Z2048 36),(R Z7749 u28 28),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3258,Z5956⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6328 u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7103,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R Z2452 u107 107),Z3735⟩,⟨⟨(R u65 Z418 65),Z6652,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1701 65),(R Z7461 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2660,(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z754 u80 80),Z6804,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z7616,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u121 Z2963 121),Z5515⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6896,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R Z2159 u41 41) u58 58),Z7774,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,Z3328,Z6020⟩⟩,⟨⟨⟨Z247,(R Z6410 u28 28),Z247,Z247⟩,⟨(R Z1495 u94 94),Z7165,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R Z2504 u80 80) u110 110),Z3806⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6718,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1758,(R Z7502 u28 28),Z1758,Z1758⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z853 65),Z6834,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1963,(R Z7690 u28 28),Z1963,Z1963⟩,Z3105,Z5637⟩,⟨⟨Z1118,(R Z6949 u28 28),Z1118,Z1118⟩,⟨(R u43 Z2207 43),Z7813,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3413,Z6084⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6476,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1588,Z7262,Z1588,Z1588⟩,(R Z2585 u58 58),Z3866⟩,⟨⟨(R Z646 u69 69),Z6751,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u36 Z1820 36),Z7542,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u62 Z2790 62),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R Z915 u90 90),Z6854,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),Z7727,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3195 126),(R (R Z5751 u56 56) u120 120)⟩,⟨⟨(R u7 Z1148 7),(R Z6993 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3563,Z6192⟩⟩⟩,⟨⟨⟨⟨Z35,Z6276,Z35,Z35⟩,⟨(R Z1229 u84 84),(R Z7077 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2401,Z3675⟩,⟨⟨(R u71 Z361 71),Z6576,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1654 u94 94),(R Z7407 u80 80),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2642,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z6789 u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1844 36),(R Z7590 u28 28),(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R u121 Z2950 121),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),Z6884,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7753 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R u126 Z3291 126),(R Z5972 u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z7128 u28 28),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,Z2463,Z3760⟩,⟨⟨(R u65 Z427 65),Z6668,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u36 Z1713 36),(R Z7470 u80 80),(R u36 Z1713 36),(R u36 Z1713 36)⟩,Z2664,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z782,Z6810,Z782,Z782⟩,⟨Z1931,Z7628,Z1931,Z1931⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5539 u56 56) u120 120)⟩,⟨⟨Z1082,Z6900,Z1082,Z1082⟩,⟨Z2164,Z7787,Z2164,Z2164⟩,Z3372,Z6032⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6424,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1553,Z7202,Z1553,Z1553⟩,(R u57 (R u53 Z2518 53) 57),Z3830⟩,⟨⟨Z493,Z6732,Z493,Z493⟩,⟨(R Z1762 u100 100),(R Z7512 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u53 Z2731 53),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z864,(R Z6840 u28 28),Z864,Z864⟩,⟨(R Z1972 u110 110),(R Z7695 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3115,Z5646⟩,⟨⟨(R Z1126 u94 94),Z6957,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u43 (R u36 Z2244 36) 43),Z7825,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,Z3445,Z6108⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6500,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1600 u91 91),(R Z7293 u80 80),(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2592,Z3875⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z6759,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u36 Z1824 36),Z7548,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u126 Z2818 126),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u27 (R u20 Z922 20) 27),Z6859,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u71 Z2010 71),(R Z7736 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3211,(R (R Z5787 u56 56) u120 120)⟩,⟨⟨(R u71 Z1163 71),Z7011,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u45 Z2304 45),Z3569,Z6208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6296 u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7087,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u45 (R u43 Z2413 43) 45),Z3707⟩,⟨⟨(R u71 Z367 71),Z6592,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1659,(R (R Z7413 u28 28) u80 80),Z1659,Z1659⟩,Z2646,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z6794,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z7594 u28 28),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u121 Z2955 121),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R Z1044 u5 5),Z6888,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7760 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u126 Z3303 126),Z5988⟩⟩,⟨⟨⟨Z141,Z6368,Z141,Z141⟩,⟨Z1447,(R Z7134 u28 28),Z1447,Z1447⟩,(R Z2480 u64 64),Z3776⟩,⟨⟨Z436,Z6688,Z436,Z436⟩,⟨(R u36 Z1726 36),(R Z7484 u80 80),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u36 (R u20 Z2676 20) 36),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z6815,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1950,Z7636,Z1950,Z1950⟩,(R (R Z3069 u91 91) u107 107),Z5576⟩,⟨⟨Z1103,Z6925,Z1103,Z1103⟩,⟨(R Z2183 u110 110),Z7799,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3378,Z6048⟩⟩,⟨⟨⟨Z290,Z6444,Z290,Z290⟩,⟨(R u27 Z1560 27),Z7241,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2541 121),Z3841⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z6737,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u43 (R u36 Z1773 36) 43),(R Z7522 u28 28),(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z4893 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z6844 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1977,Z7708,Z1977,Z1977⟩,Z3119,(R (R Z5714 u56 56) u120 120)⟩,⟨⟨(R u7 Z1132 7),(R Z6972 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 (R u36 Z2250 36) 43),Z7835,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,Z3470,Z6128⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6516,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1604 u91 91),(R Z7300 u80 80),(R Z1604 u91 91),(R Z1604 u91 91)⟩,Z2605,Z3879⟩,⟨⟨Z657,(R Z6769 u28 28),Z657,Z657⟩,⟨(R u36 Z1828 36),Z7559,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u53 Z2839 53),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6865,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2018 71),(R Z7741 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z5850 u56 56) u120 120)⟩,⟨⟨(R u71 Z1171 71),Z7029,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R u45 (R Z2320 u41 41) 45) u61 61),Z3589,Z6228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25727 ok25727)
