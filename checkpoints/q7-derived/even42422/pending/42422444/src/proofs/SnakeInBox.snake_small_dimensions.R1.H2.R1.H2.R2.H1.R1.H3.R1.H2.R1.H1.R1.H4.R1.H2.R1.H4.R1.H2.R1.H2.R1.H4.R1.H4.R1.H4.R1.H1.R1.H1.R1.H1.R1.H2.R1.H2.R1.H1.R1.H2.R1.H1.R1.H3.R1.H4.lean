import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s32988 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 105562445267008) (lf 8781505956480817807402) (lf 286725)) (node (lf 8707709974640019669132) (lf 109955995090984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108007568218308758) (lf 8265123239698251857992) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3383707) (lf 909828288926007304) (lf 3383707) (lf 3383707))) (node (node (lf 95118293049477) (lf 11543150636) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651826838) (lf 900814490588217388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564942040) (lf 1130494775062216712) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 7969849200743446724620) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 136353133035596) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 116555346772020) (lf 1728707) (lf 1728707)) (node (lf 61030076604459) (lf 1130496975964553252) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 828747003898052630) (lf 3187075) (lf 3187075))) (node (node (lf 11611185285) (lf 1116978477548388380) (lf 11611185285) (lf 11611185285)) (node (lf 59928551710733) (lf 954873077803057210) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147495) (lf 828743704423596040) (lf 8121147495) (lf 8121147495)) (node (lf 94567328481320) (lf 6272640672762163413028) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1597579) (lf 1008922874092453972) (lf 8781623053369664536624) (lf 1597579)) (node (lf 4362477613) (lf 1035937872303685672) (lf 4362477613) (lf 4362477613)) (node (lf 136903762026697) (lf 981896877409255500) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293463) (lf 5534689831825006821388) (lf 3293463) (lf 3293463))) (node (node (lf 927837190414745734) (lf 13690830900) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12684992669) (lf 1008900881645305900) (lf 12684992669) (lf 12684992669)) (node (lf 1859749) (lf 1130496974353940492) (lf 1859749) (lf 1859749)) (node (lf 3342673) (lf 8559982885914686996500) (lf 3342673) (lf 3342673))) (node (node (lf 6936696433977169445004) (lf 15033417824) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1679493) (lf 954863182198292534) (lf 1679493) (lf 1679493)) (node (lf 8523735147) (lf 138001058709546) (lf 8523735147) (lf 8523735147)) (node (lf 10470088732) (lf 1044936278686892054) (lf 10470088732) (lf 10470088732))) (node (node (lf 22542605918217) (lf 8265060165114212745244) (lf 22542605918217) (lf 22542605918217)) (node (lf 630857) (lf 1035944469373550650) (lf 630857) (lf 630857)) (node (lf 141303956300009) (lf 8559964864919107715080) (lf 141303956300009) (lf 141303956300009)) (node (lf 94567328546860) (lf 7969786163542802956324) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 11074117765) (lf 126453166358630) (lf 8191327250706466537534) (lf 11074117765)) (node (lf 12282388627) (lf 1035951066443415592) (lf 12282388627) (lf 12282388627)) (node (lf 9224362949183415074970) (lf 9150593983432754987092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457321) (lf 6125012663782550487052) (lf 3457321) (lf 3457321))) (node (node (lf 14161207443) (lf 12214845494) (lf 14161207443) (lf 14161207443)) (node (lf 35738356162593) (lf 1116992771199516724) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 1130500273559961622) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 85770363011100) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 900819988146356278) (lf 7047028807) (lf 7047028807)) (node (lf 7315726385) (lf 138002266783818) (lf 7315726385) (lf 7315726385)) (node (lf 14228185172) (lf 6272631660065350516762) (lf 14228185172) (lf 14228185172))) (node (node (lf 1342130966965346338) (lf 1008892085552283676) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 48933972369429) (lf 7822320312737077985344) (lf 48933972369429) (lf 48933972369429)) (node (lf 958573) (lf 8781370829800298774536) (lf 958573) (lf 958573)) (node (lf 9329000500) (lf 7010555472807673069606) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 900799099506311300) (lf 10469851164) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107957911) (lf 819749697295401004) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321435) (lf 123153758896224) (lf 15101321435) (lf 15101321435)) (node (lf 3408183) (lf 7969732107153134878732) (lf 3408183) (lf 3408183))) (node (node (lf 152835740327954) (lf 126456722931776) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115288670369) (lf 105560230330420) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274537) (lf 1130507970409906202) (lf 7047274537) (lf 7047274537)) (node (lf 3285391) (lf 7010555462912068419604) (lf 3285391) (lf 3285391))) (node (node (lf 3422855203) (lf 7084369465202851627036) (lf 3422855203) (lf 3422855203)) (node (lf 1663051) (lf 8486511180285328752694) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 5460866824533992112136) (lf 2056439) (lf 2056439)) (node (lf 85771235524636) (lf 6494001599448057430048) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 97318390292645) (lf 94566456066088) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577716441) (lf 9150566950839874437184) (lf 16577716441) (lf 16577716441)) (node (lf 14093884496544902398014) (lf 7969741112153366380552) (lf 14093884496544902398014) (lf 14093884496544902398014)) (node (lf 100064618856502) (lf 7453376409769309945894) (lf 100064618856502) (lf 100064618856502))))) (node (node (node (node (lf 1161964990027153412) (lf 105562445430848) (lf 909828291610361904) (lf 1161964990027153412)) (node (lf 12819243183) (lf 123151745237032) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 1008916276150272072) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 1071957875511640072) (lf 3260681) (lf 3260681))) (node (node (lf 7527046280383705464964) (lf 112161729380396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136352328261814) (lf 8043699245025388494892) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564909216) (lf 1130507969201946632) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260743) (lf 828744804740546580) (lf 3260743) (lf 3260743))) (node (node (lf 1279038238836817932) (lf 126458065109076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 1117012562409111604) (lf 15235342531) (lf 15235342531)) (node (lf 1941613) (lf 1130534359360454692) (lf 1941613) (lf 1941613)) (node (lf 3416479) (lf 8191048005539336503318) (lf 3416479) (lf 3416479))) (node (node (lf 1324087979945549858) (lf 7822284264148849655836) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 13758980237) (lf 109958276907066) (lf 13758980237) (lf 13758980237)) (node (lf 7986798647) (lf 8191020976244990836744) (lf 7986798647) (lf 7986798647)) (node (lf 9328607272) (lf 7305658340891777351716) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 7158066364012550996100) (lf 1117009265149542484) (lf 1044939579503476798) (lf 7158066364012550996100)) (node (lf 106114751766673) (lf 1008918473160097832) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 1008918475173527628) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 6124985642184786214924) (lf 3440925) (lf 3440925))) (node (node (lf 10805715081) (lf 15435874356) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956087) (lf 1116987273641803820) (lf 69823350956087) (lf 69823350956087)) (node (lf 129757943185572) (lf 1130485979774369812) (lf 129757943185572) (lf 129757943185572)) (node (lf 3490133) (lf 6272613642368306118676) (lf 3490133) (lf 3490133))) (node (node (lf 8117414155484147122316) (lf 16643981418) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 179225227747394) (lf 100062672142390) (lf 179225227747394) (lf 179225227747394)) (node (lf 16040902830) (lf 1130534359763107882) (lf 16040902830) (lf 16040902830)) (node (lf 11543863340) (lf 7969885235038023893014) (lf 11543863340) (lf 11543863340))) (node (node (lf 57727112241161) (lf 918820094346887196) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 1008926169741606970) (lf 1728595) (lf 1728595)) (node (lf 136904835801273) (lf 7305604282303086018568) (lf 136904835801273) (lf 136904835801273)) (node (lf 1116987274648551468) (lf 891813892295540772) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1351813) (lf 10469310492) (lf 8191327255104513048646) (lf 1351813)) (node (lf 1387172460461703188) (lf 136347495776296) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832853197) (lf 116556689129556) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 7305604284502109274124) (lf 3244331) (lf 3244331))) (node (node (lf 1220629) (lf 14227767354) (lf 1220629) (lf 1220629)) (node (lf 1441187619047604256) (lf 112155286782004) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 127008828350631) (lf 1130522263792844822) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 7453223277486374420500) (lf 3514795) (lf 3514795))) (node (node (lf 1297089473536073756) (lf 8264916049926136627228) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 7047159881) (lf 8265060179407863906358) (lf 7047159881) (lf 7047159881)) (node (lf 974965) (lf 1130514569895690302) (lf 974965) (lf 974965)) (node (lf 15033491552) (lf 828755800259641370) (lf 15033491552) (lf 15033491552))) (node (node (lf 94569476931722) (lf 1035913684658733084) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531287650886656020) (lf 7822338327135587500096) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 2056413) (lf 828752500516749320) (lf 2056413) (lf 2056413)) (node (lf 9329164340) (lf 8191147093527231856678) (lf 9329164340) (lf 9329164340)))) (node (node (node (lf 1155211) (lf 426024) (lf 1155211) (lf 1155211)) (node (lf 101717107859607) (lf 981879282807029804) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373646) (lf 136347898544234) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391803) (lf 7305658327697637818380) (lf 3391803) (lf 3391803))) (node (node (lf 3959660571) (lf 112163608428616) (lf 3959660571) (lf 3959660571)) (node (lf 7121298999747529801888) (lf 1008916274136809524) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121032777) (lf 1130525562596212762) (lf 8121032777) (lf 8121032777)) (node (lf 3482023) (lf 855785094202769428) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 8043600157037493141532) (lf 12013838499) (lf 12013838499)) (node (lf 1486246157188956235) (lf 100064014712886) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2056419) (lf 6051162634893771505672) (lf 2056419) (lf 2056419)) (node (lf 900805696709787676) (lf 7305703374689027883040) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 103915460059277) (lf 116553870114856) (lf 103915460059277) (lf 103915460059277)) (node (lf 16577667223) (lf 1035933475868033088) (lf 16577667223) (lf 16577667223)) (node (lf 17248821441) (lf 6494019600652427411464) (lf 17248821441) (lf 17248821441)) (node (lf 119856096297018) (lf 8781541983078813581350) (lf 119856096297018) (lf 119856096297018))))) (node (node (node (node (lf 1335429) (lf 1117002668079775816) (lf 7305766433879904206896) (lf 1335429)) (node (lf 16040452267) (lf 8456192040) (lf 16040452267) (lf 16040452267)) (node (lf 15101272277) (lf 1117002667207360584) (lf 15101272277) (lf 15101272277)) (node (lf 3244301) (lf 8781505937789120135176) (lf 3244301) (lf 3244301))) (node (node (lf 1187975) (lf 126455380754476) (lf 1187975) (lf 1187975)) (node (lf 16644571321) (lf 918828890439909420) (lf 16644571321) (lf 16644571321)) (node (lf 1892579) (lf 1130525561388253192) (lf 1892579) (lf 1892579)) (node (lf 3195211) (lf 6125012668180596998164) (lf 3195211) (lf 3195211))) (node (node (lf 121506840682651) (lf 123159932829786) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295867587) (lf 1117015860944044084) (lf 14295867587) (lf 14295867587)) (node (lf 893005) (lf 101166210834470) (lf 893005) (lf 893005)) (node (lf 3539325) (lf 6493992586751244533782) (lf 3539325) (lf 3539325))) (node (node (lf 127005875298467) (lf 864776897476165660) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 981896874993221690) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 5903633718300100444168) (lf 2023655) (lf 2023655)) (node (lf 112159246352424) (lf 6494019616045590200356) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 1409392645) (lf 1035951068926492768) (lf 999907981276201030) (lf 1409392645)) (node (lf 864788446912544912) (lf 1008922871206674472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844702937114) (lf 112158642618444) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178789) (lf 7010429357724455305228) (lf 3178789) (lf 3178789))) (node (node (lf 1543675923) (lf 12214288438) (lf 1543675923) (lf 1543675923)) (node (lf 8523341883) (lf 864791188308672564) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 792714906532446228) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277145) (lf 7305631310497920057364) (lf 3277145) (lf 3277145))) (node (node (lf 516129) (lf 85765799608348) (lf 516129) (lf 516129)) (node (lf 13490512067) (lf 7822284278442500816950) (lf 13490512067) (lf 13490512067)) (node (lf 131407076245678) (lf 1130514568956166192) (lf 131407076245678) (lf 131407076245678)) (node (lf 12214951990) (lf 6125039693076896153626) (lf 12214951990) (lf 12214951990))) (node (node (lf 57727649128457) (lf 9150539909450900865052) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916739) (lf 1035951066443415610) (lf 14295916739) (lf 14295916739)) (node (lf 1121531562716496056) (lf 6125039683181291503624) (lf 1121531562716496056) (lf 1121531562716496056)) (node (lf 105562176487476) (lf 7969885242734605287460) (lf 105562176487476) (lf 105562176487476)))) (node (node (node (lf 1630343) (lf 10469457948) (lf 8781695132953935151192) (lf 1630343)) (node (lf 1499191) (lf 900814488306352172) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 9150593986731289870426) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 6125039685380314759180) (lf 3244337) (lf 3244337))) (node (node (lf 117108525670533) (lf 868410) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691389105) (lf 136347495383092) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394278) (lf 1130491477735243802) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457383) (lf 7010510426915794632724) (lf 3457383) (lf 3457383))) (node (node (lf 105563922071696) (lf 900805692213329948) (lf 105563922071696) (lf 105563922071696)) (node (lf 14564270279) (lf 8265096208204882935862) (lf 14564270279) (lf 14564270279)) (node (lf 974947) (lf 1130534361105285182) (lf 974947) (lf 974947)) (node (lf 1138794) (lf 891813891624452122) (lf 1138794) (lf 1138794))) (node (node (lf 26941055131661) (lf 94561892663336) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832836821) (lf 8043735284817523802176) (lf 14832836821) (lf 14832836821)) (node (lf 2105533) (lf 8560027915313891016712) (lf 2105533) (lf 2105533)) (node (lf 954863185889493046) (lf 891813892429758502) (lf 954863185889493046) (lf 954863185889493046)))) (node (node (node (lf 1155085) (lf 13690830888) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 864785693569187884) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338081) (lf 1130480481410842632) (lf 6510338081) (lf 6510338081)) (node (lf 3522875) (lf 7969759128750899150860) (lf 3522875) (lf 3522875))) (node (node (lf 85772310036618) (lf 13422641224) (lf 85772310036618) (lf 85772310036618)) (node (lf 9445602264933327044768) (lf 981896874993221684) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16712016103) (lf 1130496975696117792) (lf 16712016103) (lf 16712016103)) (node (lf 3252619) (lf 1044936278552674324) (lf 3252619) (lf 3252619))) (node (node (lf 15235080355) (lf 9150404801462079504412) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 954868679756480570) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 7305541231908302716936) (lf 1859763) (lf 1859763)) (node (lf 981870490002604060) (lf 972878685319921696) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 103915728511117) (lf 100059450884136) (lf 103915728511117) (lf 103915728511117)) (node (lf 16577716423) (lf 8043699260418551283784) (lf 16577716423) (lf 16577716423)) (node (lf 3227907) (lf 7010555456314998652936) (lf 3227907) (lf 3227907)) (node (lf 9329000506) (lf 8781695105466144456742) (lf 9329000506) (lf 9329000506))))) (node (node (node (node (lf 1335431) (lf 1035940073810214988) (lf 7969885249331675054128) (lf 1335431)) (node (lf 8781505959783715651750) (lf 1116998268757737512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711950553) (lf 8265123241897275113548) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 8781541966586139164680) (lf 3227925) (lf 3227925))) (node (node (lf 1695883) (lf 12214255668) (lf 1695883) (lf 1695883)) (node (lf 11585104751532957843482) (lf 954857687458938924) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504007331) (lf 1130485979237498892) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 7010456383720266088468) (lf 3490125) (lf 3490125))) (node (node (lf 103914654638229) (lf 14630764634) (lf 103914654638229) (lf 103914654638229)) (node (lf 1679561) (lf 8456585268) (lf 1679561) (lf 1679561)) (node (lf 1941677) (lf 1130525563401519142) (lf 1941677) (lf 1941677)) (node (lf 3441023) (lf 828759098526138390) (lf 3441023) (lf 3441023))) (node (node (lf 1035927981061849222) (lf 7822320292945868685340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 1117004865827602490) (lf 16040714439) (lf 16040714439)) (node (lf 13872496543863466164312) (lf 828744803935240200) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 136348502523944) (lf 8560054952304818077732) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 10000343173) (lf 123154631475296) (lf 1044953873154637912) (lf 10000343173)) (node (lf 3691421747) (lf 116556688949288) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 9150566961834990714964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 8191020978444014092300) (lf 3211559) (lf 3211559))) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (node (lf 12886466734) (lf 981884780365135924) (lf 12886466734) (lf 12886466734)) (node (lf 131407277777123) (lf 1130534358286712852) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440987) (lf 8560009907512451268628) (lf 3440987) (lf 3440987))) (node (node (lf 778267) (lf 1008892084880736284) (lf 778267) (lf 778267)) (node (lf 15503843527) (lf 9150449851752004452406) (lf 15503843527) (lf 15503843527)) (node (lf 909417) (lf 104465953628222) (lf 909417) (lf 909417)) (node (lf 13422878792) (lf 7305631313796454940698) (lf 13422878792) (lf 13422878792))) (node (node (lf 1400875) (lf 981870487788011548) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 126450951569466) (lf 1728659) (lf 1728659)) (node (lf 1007723) (lf 7453205256490795139080) (lf 1007723) (lf 1007723)) (node (lf 123154362794036) (lf 828755801064947750) (lf 123154362794036) (lf 123154362794036)))) (node (node (node (lf 1188989886728839172) (lf 116558702215196) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 11437512784544503578646) (lf 819749694074175532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 119855224012890) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 7305631306099873546252) (lf 3473717) (lf 3473717))) (node (node (lf 116558232961156) (lf 112163071557696) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197744817) (lf 954868679756480564) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870067985174806694) (lf 1130496975293464602) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441003) (lf 6494019607249497178132) (lf 3441003) (lf 3441003))) (node (node (lf 123158188531856) (lf 1035913683047710748) (lf 123158188531856) (lf 123158188531856)) (node (lf 15638143177) (lf 954863185017077814) (lf 15638143177) (lf 15638143177)) (node (lf 1007667) (lf 1130531063375659082) (lf 1007667) (lf 1007667)) (node (lf 1138814) (lf 8191210137324945391642) (lf 1138814) (lf 1138814))) (node (node (lf 26941055082509) (lf 981879282806915112) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967054547) (lf 9150539929242110165056) (lf 14967054547) (lf 14967054547)) (node (lf 1153058959399813308) (lf 828753600028393480) (lf 1153058959399813308) (lf 1153058959399813308)) (node (lf 1035927978913873974) (lf 1044936279760633894) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 1207006484530044932) (lf 15435874344) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 7010591510958326464662) (lf 7822320301741961707564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179297) (lf 1130485978969063432) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440961) (lf 8560081960708442816524) (lf 3440961) (lf 3440961))) (node (node (lf 119857170497674) (lf 119860458373196) (lf 119857170497674) (lf 119857170497674)) (node (lf 5570617411) (lf 112158642372660) (lf 5570617411) (lf 5570617411)) (node (lf 136355080093896) (lf 1130525562998865952) (lf 136355080093896) (lf 136355080093896)) (node (lf 3449251) (lf 8560181044298291658772) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 981870486714007580) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 105560230330426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958549) (lf 5903624711100845686792) (lf 958549) (lf 958549)) (node (lf 1116978478555529244) (lf 8781505950983259668512) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 6936768500368374268044) (lf 1008906378532012072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999917878626533526) (lf 918844283602698312) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3449251) (lf 8560081958509419560968) (lf 3449251) (lf 3449251)) (node (lf 981890281211904064) (lf 8560081977201117233194) (lf 981890281211904064) (lf 981890281211904064)))))) (node (node (node (node (node (lf 548869) (lf 1116998269764829248) (lf 8781541985277836836906) (lf 548869)) (node (lf 8707709976289488437388) (lf 112155286781992) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777753) (lf 981894678385999944) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 972878683709308936) (lf 3178761) (lf 3178761))) (node (node (lf 112711552966797) (lf 11543199788) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653868811560468630) (lf 9150485875051465343020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1013431976714764448) (lf 1130496974085505032) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162439) (lf 7969885229540465754124) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 13691240524) (lf 18143888187405) (lf 18143888187405)) (node (lf 1859779) (lf 1117009263874179124) (lf 1859779) (lf 1859779)) (node (lf 109412288176133265261609034) (lf 1130500274499485732) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3219847) (lf 7010456384819777716246) (lf 3219847) (lf 3219847))) (node (node (lf 94569074278532) (lf 85770363158556) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495254455082893324) (lf 981894675969933370) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8121147447) (lf 7010429355525432049672) (lf 8121147447) (lf 8121147447)) (node (lf 9328558120) (lf 6494001601647080685604) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 1335443) (lf 1035944471588290644) (lf 8781695110963702595632) (lf 1335443)) (node (lf 4362477609) (lf 109958276907048) (lf 4362477609) (lf 4362477609)) (node (lf 136904298930377) (lf 8486511192379956658252) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326231) (lf 5682263784414951669772) (lf 3326231) (lf 3326231))) (node (node (lf 9731940489) (lf 14227767348) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 1941737) (lf 1130500272888872972) (lf 1941737) (lf 1941737)) (node (lf 3375445) (lf 8781343814799604269076) (lf 3375445) (lf 3375445))) (node (node (lf 8117288054694580748428) (lf 15435907174) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1745029) (lf 981884780365168694) (lf 1745029) (lf 1745029)) (node (lf 8523735143) (lf 1130507971483648042) (lf 8523735143) (lf 8523735143)) (node (lf 10470121500) (lf 7969849206241004863510) (lf 10470121500) (lf 10470121500))) (node (node (lf 57727112241189) (lf 8486421093999130017820) (lf 57727112241189) (lf 57727112241189)) (node (lf 794701) (lf 116555346772026) (lf 794701) (lf 794701)) (node (lf 141303956185305) (lf 5903651732698609958920) (lf 141303956185305) (lf 141303956185305)) (node (lf 94567328596012) (lf 8560081973902582349860) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1155205) (lf 136348502524010) (lf 8560262132181328658494) (lf 1155205)) (node (lf 100067571941522) (lf 123152416636968) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956382669815962) (lf 1008922873220038740) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522857) (lf 6272586616372495335436) (lf 3522857) (lf 3522857))) (node (node (lf 12013756563) (lf 12885426234) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028272) (lf 100064014286900) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288199) (lf 101165137092630) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408225) (lf 828752501322055700) (lf 3408225) (lf 3408225))) (node (node (lf 4362346525) (lf 6715389547731715719196) (lf 4362346525) (lf 4362346525)) (node (lf 4899528713) (lf 900819989488533558) (lf 4899528713) (lf 4899528713)) (node (lf 892977) (lf 138003608961118) (lf 892977) (lf 892977)) (node (lf 14228217940) (lf 6493992588950267789338) (lf 14228217940) (lf 14228217940))) (node (node (lf 96218878664867) (lf 9150593952646429409308) (lf 96218878664867) (lf 96218878664867)) (node (lf 1531287650886656082) (lf 8265042170506912530496) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 208915397509228) (lf 6125057697579801018376) (lf 208915397509228) (lf 208915397509228)) (node (lf 136348502523956) (lf 7305703377987562766374) (lf 136348502523956) (lf 136348502523956)))) (node (node (node (lf 900799099506311300) (lf 136349911810076) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015777091751) (lf 819749698637578284) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 1117015861346893920) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424567) (lf 8560027917512914272268) (lf 3424567) (lf 3424567))) (node (node (lf 12282159251) (lf 12885770304) (lf 12282159251) (lf 12282159251)) (node (lf 141300197695665) (lf 1116998268757737524) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755017) (lf 1130512368456482842) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408241) (lf 7453277320681902964756) (lf 3408241) (lf 3408241))) (node (node (lf 2886000675) (lf 7379517370382741323804) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 1008906379203444790) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 5534653800828964536328) (lf 2023651) (lf 2023651)) (node (lf 819740903416971292) (lf 828753601639006240) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 103915728511147) (lf 100059182432296) (lf 103915728511147) (lf 103915728511147)) (node (lf 14967054487) (lf 981890280339488832) (lf 14967054487) (lf 14967054487)) (node (lf 14093884496544365527102) (lf 8191102041038283653128) (lf 14093884496544365527102) (lf 14093884496544365527102)) (node (lf 105562444922938) (lf 7969885243834116915238) (lf 105562444922938) (lf 105562444922938))))) (node (node (node (node (lf 1106053) (lf 1035937874518523976) (lf 972878686393663536) (lf 1106053)) (node (lf 16040468655) (lf 126450682773544) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 1035937872572366920) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 7305766411889671651336) (lf 3326217) (lf 3326217))) (node (node (lf 7527046286980976582794) (lf 116559775957036) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136352328261814) (lf 8486421102795223040044) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214430691488) (lf 1130512367248523272) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3293511) (lf 7969669061156398088212) (lf 3293511) (lf 3293511))) (node (node (lf 88521223397525) (lf 14227947604) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 119855223881780) (lf 14161633475) (lf 14161633475)) (node (lf 893035) (lf 1130496976098770982) (lf 893035) (lf 893035)) (node (lf 3441021) (lf 7305631311597431685142) (lf 3441021) (lf 3441021))) (node (node (lf 1324114368224616482) (lf 8043645193033766928412) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 14832738445) (lf 1117002666804314170) (lf 14832738445) (lf 14832738445)) (node (lf 16712130791) (lf 8559955857719852957704) (lf 16712130791) (lf 16712130791)) (node (lf 105562176487464) (lf 7969741127546529169444) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 872488965) (lf 1008926172627337306) (lf 1071961177267748926) (lf 872488965)) (node (lf 864788446912544912) (lf 112157300195368) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 1035940071595622476) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 6272559594774731063308) (lf 3490077) (lf 3490077))) (node (node (lf 11879456905) (lf 868404) (lf 11879456905) (lf 11879456905)) (node (lf 8523358271) (lf 94566456573996) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 1130488178797658132) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 6493974571253223391252) (lf 3539285) (lf 3539285))) (node (node (lf 8117414157133615890572) (lf 1032298) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468229558448218178) (lf 1116992771199549494) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131407076245678) (lf 138001058758704) (lf 131407076245678) (lf 131407076245678)) (node (lf 1105972) (lf 8560181045397803286550) (lf 1105972) (lf 1105972))) (node (node (lf 26940786647049) (lf 8043735265026314502172) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 119853881704506) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315186392) (lf 7969687068957837836296) (lf 1153058410315186392) (lf 1153058410315186392)) (node (lf 1116987274916986924) (lf 972878685588357156) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1122439) (lf 94568469331996) (lf 8560262136579375169606) (lf 1122439)) (node (lf 11363716796102272647188) (lf 8456585256) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832853149) (lf 1117009264277127252) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 7453178237092054122508) (lf 3309867) (lf 3309867))) (node (node (lf 46732801187861) (lf 14630469690) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926222913568) (lf 116553870164020) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143297191) (lf 1130525562327777302) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539297) (lf 8560027921910960783380) (lf 3539297) (lf 3539297))) (node (node (lf 106113677893777) (lf 774704904928591900) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973286921) (lf 918834386655871030) (lf 5973286921) (lf 5973286921)) (node (lf 958563) (lf 1130522266477199422) (lf 958563) (lf 958563)) (node (lf 15033524320) (lf 828759098794573850) (lf 15033524320) (lf 15033524320))) (node (node (lf 95668988559498) (lf 85770363551772) (lf 95668988559498) (lf 95668988559498)) (node (lf 14564368595) (lf 8265060184905422045248) (lf 14564368595) (lf 14564368595)) (node (lf 2056381) (lf 7010501413119470108680) (lf 2056381) (lf 2056381)) (node (lf 100064886734902) (lf 8560081975002093977638) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 1269899) (lf 475176) (lf 1269899) (lf 1269899)) (node (lf 135802102669479) (lf 94565114003500) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 137999045009434) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 8560036924712169029644) (lf 3440955) (lf 3440955))) (node (node (lf 50031738724379) (lf 116561655005256) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933595545776) (lf 1035937872303685684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032745) (lf 1130531060154433562) (lf 8121032745) (lf 8121032745)) (node (lf 3359091) (lf 891813891221798932) (lf 3359091) (lf 3359091))) (node (node (lf 15235063971) (lf 8264961085922410414108) (lf 15235063971) (lf 15235063971)) (node (lf 1486246157188948034) (lf 1116992771602710582) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2056403) (lf 6124949611188743929864) (lf 2056403) (lf 2056403)) (node (lf 918820095219302428) (lf 8560081971703559094304) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 130303739125901) (lf 119852807651368) (lf 130303739125901) (lf 130303739125901)) (node (lf 14967005383) (lf 1116998268758081600) (lf 14967005383) (lf 14967005383)) (node (lf 141303889002688) (lf 828755799051681800) (lf 141303889002688) (lf 141303889002688)) (node (lf 126452897726522) (lf 8560199068592405823526) (lf 126452897726522) (lf 126452897726522))))) (node (node (node (node (lf 1597573) (lf 109960223506504) (lf 7453340386469849055280) (lf 1597573)) (node (lf 12819226791) (lf 954868679756480552) (lf 12819226791) (lf 12819226791)) (node (lf 14564368585) (lf 954875278302806092) (lf 14564368585) (lf 14564368585)) (node (lf 3293453) (lf 7969885227341442498568) (lf 3293453) (lf 3293453))) (node (node (lf 1433745) (lf 11543593004) (lf 1433745) (lf 1433745)) (node (lf 34638576050203) (lf 8265096202707324796972) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859779) (lf 1130531058946473992) (lf 1859779) (lf 1859779)) (node (lf 3244363) (lf 6272586620770541846548) (lf 3244363) (lf 3244363))) (node (node (lf 86322065875085) (lf 126458467762266) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679555) (lf 123153758814260) (lf 1679555) (lf 1679555)) (node (lf 892973) (lf 138001058676774) (lf 892973) (lf 892973)) (node (lf 3359103) (lf 7305649325995941199894) (lf 3359103) (lf 3359103))) (node (node (lf 127005875364007) (lf 9150449837458353291292) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 1008918473160097850) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 6051207670890045292552) (lf 16577781943) (lf 16577781943)) (node (lf 123154362794024) (lf 828755800930730020) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 2483134469) (lf 123154631311456) (lf 1044943977549987910) (lf 2483134469)) (node (lf 105564995960976) (lf 1035944469373550632) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765696388194831515674) (lf 1117004866230616140) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195173) (lf 7305577262904345001996) (lf 3195173) (lf 3195173))) (node (node (lf 1812111379) (lf 105565330604086) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372719) (lf 900819985864507444) (lf 106115691372719) (lf 106115691372719)) (node (lf 65428391780423) (lf 101165002874900) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342681) (lf 7453205263087864905748) (lf 3342681) (lf 3342681))) (node (node (lf 778273) (lf 900805692213231644) (lf 778273) (lf 778273)) (node (lf 13893181639) (lf 8265006136212335362102) (lf 13893181639) (lf 13893181639)) (node (lf 7449976937) (lf 1130525564072607792) (lf 7449976937) (lf 7449976937)) (node (lf 1105978) (lf 6272613645666841002010) (lf 1105978) (lf 1105978))) (node (node (lf 10920940892388331929636) (lf 954848891365916700) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14295916691) (lf 123152416636986) (lf 14295916691) (lf 14295916691)) (node (lf 1153058409375531192) (lf 6493974564656153624584) (lf 1153058409375531192) (lf 1153058409375531192)) (node (lf 109960223064116) (lf 8781623046772594769956) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (node (lf 34638307581975) (lf 918828887084269612) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 1035947768177016922) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 6272613637970259607564) (lf 3375413) (lf 3375413))) (node (node (lf 85771907383428) (lf 16643981370) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691389089) (lf 8456192052) (lf 106115691389089) (lf 106115691389089)) (node (lf 8781695141208057757862) (lf 1130493676758532122) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539303) (lf 7305658332095684329492) (lf 3539303) (lf 3539303))) (node (node (lf 123156108116112) (lf 918820090991247388) (lf 123156108116112) (lf 123156108116112)) (node (lf 15638012103) (lf 8486457137089800208438) (lf 15638012103) (lf 15638012103)) (node (lf 974931) (lf 1130514570432561222) (lf 974931) (lf 974931)) (node (lf 16644104312) (lf 972878684917268506) (lf 16644104312) (lf 16644104312))) (node (node (lf 24741897609229) (lf 864785690750451752) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368533) (lf 8265096213702441074752) (lf 14564368533) (lf 14564368533)) (node (lf 1941725) (lf 8781388844198808289288) (lf 1941725) (lf 1941725)) (node (lf 981884783653765174) (lf 909828290939273254) (lf 981884783653765174) (lf 981884783653765174)))) (node (node (node (lf 42334217805837) (lf 14227767336) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642742935) (lf 9150449846254446313516) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288929) (lf 1130484879457419272) (lf 6510288929) (lf 6510288929)) (node (lf 3350935) (lf 8560054939110678544396) (lf 3350935) (lf 3350935))) (node (node (lf 981870491076804746) (lf 136352864600136) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9445602263833815416992) (lf 1008918473160097844) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638257865) (lf 138001058627616) (lf 15638257865) (lf 15638257865)) (node (lf 3375481) (lf 1071957876316946452) (lf 3375481) (lf 3375481))) (node (node (lf 12013887651) (lf 819740902544556060) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 981890277923356730) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 8559919828922833928200) (lf 1728691) (lf 1728691)) (node (lf 1008892087498440732) (lf 1044936279357980704) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 130304007577741) (lf 864791188308672552) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966907031) (lf 8265060189303468556360) (lf 14966907031) (lf 14966907031)) (node (lf 3252619) (lf 7305703361494888349704) (lf 3252619) (lf 3252619)) (node (lf 136348770959418) (lf 828759099868315690) (lf 136348770959418) (lf 136348770959418))))) (node (node (node (node (lf 1597575) (lf 112159515033676) (lf 8191246178216592326704) (lf 1597575)) (node (lf 1450033) (lf 105561572507688) (lf 1450033) (lf 1450033)) (node (lf 16711885001) (lf 8486484170782192386124) (lf 16711885001) (lf 16711885001)) (node (lf 3326229) (lf 8560262102494514708488) (lf 3326229) (lf 3326229))) (node (node (lf 1433735) (lf 475188) (lf 1433735) (lf 1433735)) (node (lf 11585104749883086422042) (lf 8486484153190006341676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1908963) (lf 1130488178260787212) (lf 1908963) (lf 1908963)) (node (lf 3178833) (lf 7305604288900155785236) (lf 3178833) (lf 3178833))) (node (node (lf 121506840682645) (lf 126458870415456) (lf 121506840682645) (lf 121506840682645)) (node (lf 1745097) (lf 136347898544180) (lf 1745097) (lf 1745097)) (node (lf 15906480301) (lf 1130531060959739942) (lf 15906480301) (lf 15906480301)) (node (lf 3473791) (lf 7305703369191469744150) (lf 3473791) (lf 3473791))) (node (node (lf 1035927981531652230) (lf 8265042150715703230492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 112158642372666) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 7010438362724686807048) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 136348770959400) (lf 828759099465662500) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 11074084997) (lf 126452897759334) (lf 1071975470918910040) (lf 11074084997)) (node (lf 3959857203) (lf 1008926169741606952) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 981901275455766612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260711) (lf 8559955859918876213260) (lf 3260711) (lf 3260711))) (node (node (lf 14161191059) (lf 119858981978166) (lf 14161191059) (lf 14161191059)) (node (lf 105565935550638) (lf 1008906378532012084) (lf 105565935550638) (lf 105565935550638)) (node (lf 128108608643271) (lf 1130488178931875862) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473755) (lf 8781370836397368541204) (lf 3473755) (lf 3473755))) (node (node (lf 516119) (lf 1035913683047612444) (lf 516119) (lf 516119)) (node (lf 8486430125394151096454) (lf 864791192469504054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944113) (lf 104465953677374) (lf 7449944113) (lf 7449944113)) (node (lf 13422911560) (lf 7453205266386399789082) (lf 13422911560) (lf 13422911560))) (node (node (lf 58827831877675) (lf 9150566931048665137180) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 126452293746746) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 7969714090555602108424) (lf 1007707) (lf 1007707)) (node (lf 123154631229492) (lf 7305676356389798494246) (lf 123154631229492) (lf 123154631229492)))) (node (node (node (lf 1188989886728839172) (lf 119857237147676) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 11437512780695877238806) (lf 7084369473998944649260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 1117012562812010586) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 7453205258689818394636) (lf 3506485) (lf 3506485))) (node (node (lf 954848892909928580) (lf 116561118134336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557171377) (lf 981890277923356724) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 1130500273828397082) (lf 1908841) (lf 1908841)) (node (lf 3457387) (lf 828755799856988180) (lf 3457387) (lf 3457387))) (node (node (lf 1335331) (lf 1116978477548339228) (lf 1335331) (lf 1335331)) (node (lf 14564270217) (lf 8265123229802647207990) (lf 14564270217) (lf 14564270217)) (node (lf 811091) (lf 1130534361910591562) (lf 811091) (lf 811091)) (node (lf 85771235426332) (lf 8560262112390119358490) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 59926403915789) (lf 1008900880973791272) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564352199) (lf 954868682575216704) (lf 14564352199) (lf 14564352199)) (node (lf 69826438225983) (lf 7010510420318724866056) (lf 69826438225983) (lf 69826438225983)) (node (lf 1035927979182309430) (lf 1071957877524906022) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 95118293082253) (lf 868392) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651925158) (lf 8043681230626878980140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490593) (lf 1130488177992351752) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473729) (lf 855785093665898508) (lf 3473729) (lf 3473729))) (node (node (lf 1286173) (lf 123158993305676) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 981901273039798324) (lf 6644359235) (lf 6644359235)) (node (lf 61030211084363) (lf 1071944680097038368) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473785) (lf 8781623037976501747732) (lf 3473785) (lf 3473785))) (node (node (lf 29140078370853) (lf 1008892084880883740) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 1116998268757737530) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 6051198663690790535176) (lf 958517) (lf 958517)) (node (lf 1116978478823964700) (lf 7969885240535582031904) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 8707709976289488486564) (lf 1116992771199516712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108007568621060246) (lf 8486457146985404858440) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3482023) (lf 8781442887394336833544) (lf 3482023) (lf 3482023)) (node (lf 1008911878707740736) (lf 909828291207708714) (lf 1008911878707740736) (lf 1008911878707740736)))))) (node (node (node (node (node (lf 548883) (lf 1116998270033264704) (lf 855785096081817648) (lf 548883)) (node (lf 11879702699) (lf 116553870164008) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 1008916274808094792) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 999900281473581064) (lf 3211529) (lf 3211529))) (node (node (lf 6346382602072256233604) (lf 105564659515436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 136902151184567) (lf 900814491930394668) (lf 136902151184567) (lf 136902151184567)) (node (lf 9445746397716005191840) (lf 1130500272620437512) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211591) (lf 8781695091172493295628) (lf 3211591) (lf 3211591))) (node (node (lf 1279039888305635348) (lf 119860995244116) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 116556688949300) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261609002) (lf 138001058660388) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375485) (lf 7305604289999667413014) (lf 3375485) (lf 3375485))) (node (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 14832738507) (lf 1008916274136809530) (lf 14832738507) (lf 14832738507)) (node (lf 8523800679) (lf 7305577260705321746440) (lf 8523800679) (lf 8523800679)) (node (lf 100064618266664) (lf 828753601907441700) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 1597587) (lf 116557561544788) (lf 891817192172601406) (lf 1597587)) (node (lf 1369129474381414440) (lf 954875276826345512) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117015867454554312) (lf 1008918473831350348) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375389) (lf 5903624713299868942348) (lf 3375389) (lf 3375389))) (node (node (lf 10805715085) (lf 14630469684) (lf 10805715085) (lf 10805715085)) (node (lf 35738356244535) (lf 1035922479409578028) (lf 35738356244535) (lf 35738356244535)) (node (lf 1908901) (lf 1130507969470382092) (lf 1908901) (lf 1908901)) (node (lf 3391829) (lf 6051252713483388846100) (lf 3391829) (lf 3391829))) (node (node (lf 8117414157133615939732) (lf 136354877866086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 954875284611940484) (lf 1008906378532044854) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 69826438324327) (lf 1130512369530224682) (lf 69826438324327) (lf 69826438324327)) (node (lf 1105960) (lf 8191210135125922136086) (lf 1105960) (lf 1105960))) (node (node (lf 26940786663433) (lf 918820093004709916) (lf 26940786663433) (lf 26940786663433)) (node (lf 794697) (lf 1117009263874179130) (lf 794697) (lf 794697)) (node (lf 141303956185273) (lf 828747002958528520) (lf 141303956185273) (lf 141303956185273)) (node (lf 1008900883591462956) (lf 8781442902787499622436) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 11074183301) (lf 136348770959466) (lf 8560199086184591867974) (lf 11074183301)) (node (lf 29140480991253) (lf 1117015860944044072) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305051) (lf 1035944469642133588) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 828747003226963980) (lf 3162411) (lf 3162411))) (node (node (lf 14161240211) (lf 13422362682) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028256) (lf 105557411708980) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608413863) (lf 1130507970141470742) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 7010501419716539875348) (lf 3440993) (lf 3440993))) (node (node (lf 6510092321) (lf 774704901707366428) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964745) (lf 7822338321638029361206) (lf 48933166964745) (lf 48933166964745)) (node (lf 860209) (lf 138004682702958) (lf 860209) (lf 860209)) (node (lf 14630838362) (lf 828753601236353050) (lf 14630838362) (lf 14630838362))) (node (node (lf 783720904639398026) (lf 1008892086894460956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308436063486623764) (lf 9150485886046581620800) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105595) (lf 6272631650169745866760) (lf 2105595) (lf 2105595)) (node (lf 136348770959412) (lf 7453277330577507614758) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 109960357789828) (lf 10470015004) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091735) (lf 864785690750566444) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321423) (lf 1117019159479009382) (lf 15101321423) (lf 15101321423)) (node (lf 3522871) (lf 6494001588452941152268) (lf 3522871) (lf 3522871))) (node (node (lf 100065692762246) (lf 136352327729216) (lf 100065692762246) (lf 100065692762246)) (node (lf 141300197695649) (lf 105561572507700) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500754985) (lf 1130514567479771162) (lf 66527500754985) (lf 66527500754985)) (node (lf 3441009) (lf 8560081965106489327636) (lf 3441009) (lf 3441009))) (node (node (lf 11208532131) (lf 7527091322972686172188) (lf 11208532131) (lf 11208532131)) (node (lf 1486237360156401730) (lf 1008906380545622070) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2023635) (lf 5682227753418909384712) (lf 2023635) (lf 2023635)) (node (lf 864776899690758172) (lf 7305658338692754096160) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 97318390292621) (lf 3892740136) (lf 97318390292621) (lf 97318390292621)) (node (lf 16577667271) (lf 9150593972437638709312) (lf 16577667271) (lf 16577667271)) (node (lf 17249018081) (lf 8560036922513145774088) (lf 17249018081) (lf 17249018081)) (node (lf 116557292929082) (lf 8191246172719034187814) (lf 116557292929082) (lf 116557292929082))))) (node (node (node (node (lf 1138821) (lf 1035937874786959432) (lf 1044936280431722544) (lf 1138821)) (node (lf 11745452199) (lf 7114014760) (lf 11745452199) (lf 11745452199)) (node (lf 1549291054346960968) (lf 1035937873914544200) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3178765) (lf 7969849198544423469064) (lf 3178765) (lf 3178765))) (node (node (lf 7527046286980775231620) (lf 119858310889516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16644513974) (lf 918828889097732140) (lf 16644513974) (lf 16644513974)) (node (lf 1859683) (lf 1130514566271811592) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 5903651739295679725588) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397517) (lf 136353669906516) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 1035951066443415604) (lf 15235375299) (lf 15235375299)) (node (lf 7315742797) (lf 1130500274633703462) (lf 7315742797) (lf 7315742797)) (node (lf 3473789) (lf 8560009908611962896406) (lf 3473789) (lf 3473789))) (node (node (lf 1324114369164140578) (lf 8265006121918684200988) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15906480269) (lf 109959619084346) (lf 15906480269) (lf 15906480269)) (node (lf 2040055) (lf 8781316786604770230280) (lf 2040055) (lf 2040055)) (node (lf 105562444922920) (lf 8560036937906308562980) (lf 105562444922920) (lf 105562444922920)))) (node (node (node (lf 1409359877) (lf 119856096428122) (lf 909835988728627270) (lf 1409359877)) (node (lf 105564995961004) (lf 1117004865827602472) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765696389844703002698) (lf 1035940072937799756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522845) (lf 6493920523659648335884) (lf 3522845) (lf 3522845))) (node (node (lf 11879587985) (lf 16643981364) (lf 11879587985) (lf 11879587985)) (node (lf 4228341815) (lf 1116987274044571692) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616135) (lf 1130491477332590612) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178841) (lf 828750302298767380) (lf 3178841) (lf 3178841))) (node (node (lf 270363) (lf 16644030584) (lf 270363) (lf 270363)) (node (lf 179227241021511) (lf 100064014319670) (lf 179227241021511) (lf 179227241021511)) (node (lf 16040706222) (lf 1130507971886301232) (lf 16040706222) (lf 16040706222)) (node (lf 1138740) (lf 8560262110191096102934) (lf 1138740) (lf 1138740))) (node (node (lf 57727649128485) (lf 8486457122796149047324) (lf 57727649128485) (lf 57727649128485)) (node (lf 1745107) (lf 1117012562409111610) (lf 1745107) (lf 1745107)) (node (lf 1153058410315186360) (lf 8191047997842755108872) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 100064886702132) (lf 1044936279626416164) (lf 100064886702132) (lf 100064886702132)))) (node (node (node (lf 1237127) (lf 10469408796) (lf 8781695123058330501190) (lf 1237127)) (node (lf 11363716796102272647188) (lf 136347898544168) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305045) (lf 8486511200076538052698) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 7969687071156861091852) (lf 3457325) (lf 3457325))) (node (node (lf 10182981046450943836164) (lf 15033172026) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691421881) (lf 123151745237044) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805189808295) (lf 1130531059885998102) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359079) (lf 6494001592850987663380) (lf 3359079) (lf 3359079))) (node (node (lf 123705863938193) (lf 819740897712701468) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047028745) (lf 918834387998048310) (lf 7047028745) (lf 7047028745)) (node (lf 958515) (lf 1130525565012131902) (lf 958515) (lf 958515)) (node (lf 15436144742) (lf 7010555466210603302938) (lf 15436144742) (lf 15436144742))) (node (node (lf 1417261) (lf 1116978477951549468) (lf 1417261) (lf 1417261)) (node (lf 14832804051) (lf 918839884214009920) (lf 14832804051) (lf 14832804051)) (node (lf 2105581) (lf 7305649318299359805448) (lf 2105581) (lf 2105581)) (node (lf 864791193073483830) (lf 8781442903887011250214) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 1400971) (lf 12885426216) (lf 1400971) (lf 1400971)) (node (lf 105015642841255) (lf 94566456180780) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338137) (lf 138001460928574) (lf 6510338137) (lf 6510338137)) (node (lf 3473723) (lf 828755799320117260) (lf 3473723) (lf 3473723))) (node (node (lf 6107389979) (lf 123158724870216) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 109959619084340) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047028777) (lf 1130534358689366042) (lf 7047028777) (lf 7047028777)) (node (lf 3391859) (lf 972878684514615316) (lf 3391859) (lf 3391859))) (node (node (lf 11476983971) (lf 8486322014807327686684) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 900825483422728250) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056371) (lf 6272523563778688778248) (lf 2056371) (lf 2056371)) (node (lf 954848891969896476) (lf 855785095008075808) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 103915728511141) (lf 136347495333928) (lf 103915728511141) (lf 103915728511141)) (node (lf 14967005335) (lf 105561572851776) (lf 14967005335) (lf 14967005335)) (node (lf 3187075) (lf 7305676339897124077576) (lf 3187075) (lf 3187075)) (node (lf 126453166161978) (lf 8781559997477323096102) (lf 126453166161978) (lf 126453166161978))))) (node (node (node (node (lf 1138823) (lf 1008918476045942860) (lf 8191210149419573297200) (lf 1138823)) (node (lf 16040452263) (lf 1035933474257109032) (lf 16040452263) (lf 16040452263)) (node (lf 16711885013) (lf 9150539935839179931724) (lf 16711885013) (lf 16711885013)) (node (lf 3326221) (lf 8191246156226359771144) (lf 3326221) (lf 3326221))) (node (node (lf 1695889) (lf 136350985551916) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957909034) (lf 954857686116761644) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859747) (lf 1130534357481406472) (lf 1859747) (lf 1859747)) (node (lf 3293515) (lf 6493947549655459119124) (lf 3293515) (lf 3293515))) (node (node (lf 103914386186381) (lf 14630600794) (lf 103914386186381) (lf 103914386186381)) (node (lf 1745091) (lf 126452293746740) (lf 1745091) (lf 1745091)) (node (lf 7315497005) (lf 1130507971215212582) (lf 7315497005) (lf 7315497005)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707))) (node (node (lf 819750800901554310) (lf 864776898818342940) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 1035940071326974010) (lf 16040714443) (lf 16040714443)) (node (lf 2023607) (lf 6124994647185017716744) (lf 2023607) (lf 2023607)) (node (lf 126453166161960) (lf 7010528450110397169700) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 2483200005) (lf 1117015861950873696) (lf 1071965575314260038) (lf 2483200005)) (node (lf 105564995944592) (lf 116555346772008) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245066955) (lf 8486484175180238897236) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 7453151215494289850380) (lf 3227941) (lf 3227941))) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (node (lf 105565935550638) (lf 918834384642424884) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808136231) (lf 138001058529300) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 7969714097152671875092) (lf 3359067) (lf 3359067))) (node (node (lf 221207) (lf 918820090991149084) (lf 221207) (lf 221207)) (node (lf 15503794375) (lf 8486367065097252634678) (lf 15503794375) (lf 15503794375)) (node (lf 909421) (lf 1044931878425788464) (lf 909421) (lf 909421)) (node (lf 1138746) (lf 828750302701420570) (lf 1138746) (lf 1138746))) (node (node (lf 10920940892388331929608) (lf 8265123215508996046876) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1794259) (lf 1117015860944044090) (lf 1794259) (lf 1794259)) (node (lf 2056315) (lf 828750301493461000) (lf 2056315) (lf 2056315)) (node (lf 112159514787892) (lf 8781695104366632828964) (lf 112159514787892) (lf 112159514787892)))) (node (node (node (lf 145138219294724) (lf 109961632350236) (lf 145138219294724) (lf 145138219294724)) (node (lf 65425170161687) (lf 94565113954348) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832803997) (lf 1035947769519194202) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 828750301761896460) (lf 3391797) (lf 3391797))) (node (node (lf 954848892909928580) (lf 1032250) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197744825) (lf 900825483422728244) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076843046387410583718) (lf 1130494776270176282) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359083) (lf 7969741118750436147220) (lf 3359083) (lf 3359083))) (node (node (lf 123158188531868) (lf 954848888547082268) (lf 123158188531868) (lf 123158188531868)) (node (lf 13490512009) (lf 954863183674900534) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 1130525565549002822) (lf 974899) (lf 974899)) (node (lf 16644137080) (lf 1044936278955327514) (lf 16644137080) (lf 16644137080))) (node (node (lf 59926403964965) (lf 900814488306286632) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832803989) (lf 8486457142587358347328) (lf 14832803989) (lf 14832803989)) (node (lf 1941693) (lf 6272640657369000624136) (lf 1941693) (lf 1941693)) (node (lf 1008906381149601846) (lf 972878685722574886) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 1206988891270258692) (lf 14630469672) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 135802505322647) (lf 864785694911365164) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401457315872) (lf 675614718748180488) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375425) (lf 828759097855049740) (lf 3375425) (lf 3375425))) (node (node (lf 119857237680266) (lf 13422805064) (lf 119857237680266) (lf 119857237680266)) (node (lf 1597507) (lf 112157300195380) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 1130507970812559392) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408249) (lf 7969849205141493235732) (lf 3408249) (lf 3408249))) (node (node (lf 15235113123) (lf 918820090991296540) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 1008911876090232890) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1126035161941164210) (lf 5534689829625983565832) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 1008892087766876188) (lf 7969849211738563002400) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 103915460010125) (lf 900819985864507432) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577716375) (lf 918844282260521032) (lf 16577716375) (lf 16577716375)) (node (lf 3318163) (lf 7969786148149640167432) (lf 3318163) (lf 3318163)) (node (lf 9329164346) (lf 7453277332776530870314) (lf 9329164346) (lf 9329164346))))) (node (node (node (node (lf 1204363) (lf 1117004867103031372) (lf 8560181059691454447664) (lf 1204363)) (node (lf 35737416605737) (lf 918844280247222312) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622493385) (lf 981896876067078220) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211543) (lf 8781623031379431981064) (lf 3211543) (lf 3211543))) (node (node (lf 1695879) (lf 12885426228) (lf 1695879) (lf 1695879)) (node (lf 12953559213) (lf 981879283881033772) (lf 12953559213) (lf 12953559213)) (node (lf 15638225061) (lf 1130491476795719692) (lf 15638225061) (lf 15638225061)) (node (lf 3211601) (lf 7453178241490100633620) (lf 3211601) (lf 3211601))) (node (node (lf 103914654638221) (lf 15033253984) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646725) (lf 864791188308705334) (lf 1646725) (lf 1646725)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999)) (node (lf 3506559) (lf 855785094336987158) (lf 3506559) (lf 3506559))) (node (node (lf 8486322024707295297670) (lf 8486403079600620503068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 981901273039798330) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693419988264583256) (lf 7305586267904576503816) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 9060728872) (lf 7010555471708161441828) (lf 9060728872) (lf 9060728872)))) (node (node (node (lf 1122437) (lf 126453166194790) (lf 1071984267011932264) (lf 1122437)) (node (lf 3959873587) (lf 119853881704488) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 8486511196778003169364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309863) (lf 8781316788803793485836) (lf 3309863) (lf 3309863))) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (node (lf 12819284142) (lf 1035927976698888244) (lf 12819284142) (lf 12819284142)) (node (lf 135805726957799) (lf 1130491477466808342) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490139) (lf 6125057704176870785044) (lf 3490139) (lf 3490139))) (node (node (lf 778263) (lf 85769020833820) (lf 778263) (lf 778263)) (node (lf 1646665) (lf 7527172402059630149686) (lf 1646665) (lf 1646665)) (node (lf 909361) (lf 138001461477438) (lf 909361) (lf 909361)) (node (lf 13691314252) (lf 7969714100451206758426) (lf 13691314252) (lf 13691314252))) (node (node (lf 1342130966025822242) (lf 981870489130188828) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14698569875) (lf 8456585274) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 8191075019440519381000) (lf 1007675) (lf 1007675)) (node (lf 126452897726516) (lf 8781415882289246978086) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 145140367032329) (lf 123155772080156) (lf 145140367032329) (lf 145140367032329)) (node (lf 105015777091763) (lf 7379517379178834346028) (lf 105015777091763) (lf 105015777091763)) (node (lf 8523604059) (lf 1035951066711900256) (lf 8523604059) (lf 8523604059)) (node (lf 3522869) (lf 7969714092754625363980) (lf 3522869) (lf 3522869))) (node (node (lf 116558702747780) (lf 119859653066816) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115557171361) (lf 1008911876090232884) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032807) (lf 101165405528090) (lf 8121032807) (lf 8121032807)) (node (lf 3506539) (lf 7453250299084138692628) (lf 3506539) (lf 3506539))) (node (node (lf 2617548835) (lf 85770363109404) (lf 2617548835) (lf 2617548835)) (node (lf 15638012041) (lf 9150566945342316298294) (lf 15638012041) (lf 15638012041)) (node (lf 679987) (lf 1130534362850115672) (lf 679987) (lf 679987)) (node (lf 774704907143184412) (lf 8781695098869074690074) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 11068532859376786292772) (lf 1035922479140667432) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14564352151) (lf 8265123235300205346880) (lf 14564352151) (lf 14564352151)) (node (lf 14093884496544902529118) (lf 7305658325498614562824) (lf 14093884496544902529118) (lf 14093884496544902529118)) (node (lf 100064887128118) (lf 7305766428382346068006) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 112710479126669) (lf 16643981352) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925142) (lf 8265042159511796252716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890961569) (lf 1130491476527284232) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506497) (lf 972878683977744396) (lf 3506497) (lf 3506497))) (node (node (lf 18143888236565) (lf 126457528238156) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630403) (lf 1008922871206674484) (lf 1630403) (lf 1630403)) (node (lf 61030211084331) (lf 1130534359092019232) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506553) (lf 8781695095570539806740) (lf 3506553) (lf 3506553))) (node (node (lf 10773096719422698307588) (lf 1035913683047759900) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7315497035) (lf 105561572507706) (lf 7315497035) (lf 7315497035)) (node (lf 2023543) (lf 6124985639985762959368) (lf 2023543) (lf 2023543)) (node (lf 85770967695388) (lf 8560181050895361425440) (lf 85770967695388) (lf 85770967695388))) (node (node (lf 8707655931444491223180) (lf 100064014286888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108004269683425430) (lf 954873079279550536) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3514795) (lf 855785093397463048) (lf 3514795) (lf 3514795)) (node (lf 1035933476472012864) (lf 972878685991010346) (lf 1035933476472012864) (lf 1035933476472012864)))))) (node (node (node (node (node (lf 548899) (lf 105562176995392) (lf 891813893100847152) (lf 548899)) (node (lf 11879702695) (lf 119852807700520) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 9150593976835685220424) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 1044936277747367944) (lf 3227913) (lf 3227913))) (node (node (lf 7526974222789667537028) (lf 109962706092076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12886417590) (lf 7822338316140471222316) (lf 12886417590) (lf 12886417590)) (node (lf 1153045214564941984) (lf 138001058430984) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227975) (lf 5682272796012252938260) (lf 3227975) (lf 3227975))) (node (node (lf 1279039888305635340) (lf 123159530176596) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 119853881704500) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133265261412394) (lf 1130507971080994852) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391869) (lf 7969687076654419230742) (lf 3391869) (lf 3391869))) (node (node (lf 56628540153895) (lf 7527136358968959959068) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906480331) (lf 1035937872303685690) (lf 15906480331) (lf 15906480331)) (node (lf 8523800631) (lf 7969660047360073564168) (lf 8523800631) (lf 8523800631)) (node (lf 100064886702120) (lf 7010510435711887654948) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 1597603) (lf 1117009264881107028) (lf 972881985465417790) (lf 1597603)) (node (lf 106114751783085) (lf 981896874993221672) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 9150593979034708475980) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 6051198665889813790732) (lf 3391773) (lf 3391773))) (node (node (lf 11879456909) (lf 15033172020) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956091) (lf 9150620983040286703660) (lf 69823350956091) (lf 69823350956091)) (node (lf 1941669) (lf 1130534357749841932) (lf 1941669) (lf 1941669)) (node (lf 3424597) (lf 6125039689778361270292) (lf 3424597) (lf 3424597))) (node (node (lf 8117414157133615939724) (lf 15436071014) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1035927976698921014) (lf 1630279) (lf 1630279)) (node (lf 16040902862) (lf 1130525563669954602) (lf 16040902862) (lf 16040902862)) (node (lf 1138728) (lf 8560145016600784257046) (lf 1138728) (lf 1138728))) (node (node (lf 57727649128487) (lf 9150503880653881835548) (lf 57727649128487) (lf 57727649128487)) (node (lf 184724396539976) (lf 116556688949306) (lf 184724396539976) (lf 184724396539976)) (node (lf 141303956054201) (lf 7010456377123196321800) (lf 141303956054201) (lf 141303956054201)) (node (lf 1035922481624170540) (lf 855785095276511268) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1220741) (lf 136348771008632) (lf 8781560015069509140550) (lf 1220741)) (node (lf 1387172460461703204) (lf 126450951569448) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853205) (lf 1035944470984310868) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 7010456379322219577356) (lf 3195179) (lf 3195179))) (node (node (lf 7748434236364146507923) (lf 13690830906) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1441187619047604256) (lf 109955995090996) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407143526567) (lf 1130514567211335702) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490145) (lf 7305649324896429572116) (lf 3490145) (lf 3490145))) (node (node (lf 53330676293661) (lf 7527046286976412385308) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 8043699250522946633782) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657385143260479536) (lf 1130512370872401982) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 14630871130) (lf 7305658335394219212826) (lf 14630871130) (lf 14630871130))) (node (node (lf 95669055742090) (lf 1035913683316555804) (lf 95669055742090) (lf 95669055742090)) (node (lf 1531287650685304852) (lf 900825487046672448) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056429) (lf 6493992579054663139336) (lf 2056429) (lf 2056429)) (node (lf 9060728884) (lf 7969786164642314584102) (lf 9060728884) (lf 9060728884)))) (node (node (node (lf 109960827576452) (lf 11543085096) (lf 109960827576452) (lf 109960827576452)) (node (lf 135802505339063) (lf 918828887084318764) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967070927) (lf 1117019159881777254) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 828753600296828940) (lf 3359035) (lf 3359035))) (node (node (lf 1269787) (lf 12885934144) (lf 1269787) (lf 1269787)) (node (lf 141300197630113) (lf 918844280247222324) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273269289) (lf 1130522264061280282) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457393) (lf 8781442893991406600212) (lf 3457393) (lf 3457393))) (node (node (lf 11476967587) (lf 7822239228152575868956) (lf 11476967587) (lf 11476967587)) (node (lf 1486246156249423938) (lf 1035927978309894198) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2023603) (lf 5903588682303826657288) (lf 2023603) (lf 2023603)) (node (lf 900805696441352220) (lf 8560036935707285307424) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 95119232770189) (lf 109955995041832) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564253847) (lf 1008911878103760960) (lf 14564253847) (lf 14564253847)) (node (lf 17249018049) (lf 8781397851398063046664) (lf 17249018049) (lf 17249018049)) (node (lf 116557561364538) (lf 8560181054193896308774) (lf 116557561364538) (lf 116557561364538))))) (node (node (node (node (lf 1204357) (lf 109960491778120) (lf 1071957878195994672) (lf 1204357)) (node (lf 12819226795) (lf 136347495383080) (lf 12819226795) (lf 12819226795)) (node (lf 1549304248956297288) (lf 109959619362888) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3195149) (lf 8560145008904202862600) (lf 3195149) (lf 3195149))) (node (node (lf 1187979) (lf 123156845821996) (lf 1187979) (lf 1187979)) (node (lf 136352328261814) (lf 9150503889449974857772) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181492323) (lf 1130522262853320712) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 6051225691885624573972) (lf 3162443) (lf 3162443))) (node (node (lf 103914654638235) (lf 14228111444) (lf 103914654638235) (lf 103914654638235)) (node (lf 1646787) (lf 123152416636980) (lf 1646787) (lf 1646787)) (node (lf 7315742765) (lf 101166210785318) (lf 7315742765) (lf 7315742765)) (node (lf 3506557) (lf 6272631657866327261206) (lf 3506557) (lf 3506557))) (node (node (lf 100617059360931) (lf 8486367050803601473564) (lf 100617059360931) (lf 100617059360931)) (node (lf 1062970472097464460) (lf 954875276826345530) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130743) (lf 5682272789415183171592) (lf 16712130743) (lf 16712130743)) (node (lf 109960491499560) (lf 8781397866791225835556) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 2483101701) (lf 1117012563684425818) (lf 972886383511928902) (lf 2483101701)) (node (lf 97318457409680) (lf 981901273039798312) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765696389844703002650) (lf 1117004865827848268) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277089) (lf 828743704692031500) (lf 3277089) (lf 3277089))) (node (node (lf 1204243) (lf 1032244) (lf 1204243) (lf 1204243)) (node (lf 69823216705591) (lf 100059450884148) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616103) (lf 1130494775867523092) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227993) (lf 7010483405318030360596) (lf 3227993) (lf 3227993))) (node (node (lf 270359) (lf 819740897712603164) (lf 270359) (lf 270359)) (node (lf 179227241013314) (lf 7379562420672666271798) (lf 179227241013314) (lf 179227241013314)) (node (lf 131407076245678) (lf 1130512369932877872) (lf 131407076245678) (lf 131407076245678)) (node (lf 12214919222) (lf 6051252716781923729434) (lf 12214919222) (lf 12214919222))) (node (node (lf 57727112224777) (lf 954848890023739420) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698586323) (lf 119855223881786) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315055288) (lf 6051252706886319079432) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 9328607284) (lf 1071957877390688292) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 1368199) (lf 100066027552796) (lf 8781695125257353756746) (lf 1368199)) (node (lf 1387172460461588500) (lf 819749693805723692) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305037) (lf 1008926170412744794) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 6051252709085342334988) (lf 3178801) (lf 3178801))) (node (node (lf 117108525670547) (lf 15435874362) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691421873) (lf 7114014772) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394310) (lf 1130534358420930582) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424615) (lf 828753600833699860) (lf 3424615) (lf 3424615))) (node (node (lf 123708011454621) (lf 85765799706652) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745161) (lf 8043735279319965663286) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007735) (lf 1130531062570352702) (lf 1007735) (lf 1007735)) (node (lf 1106026) (lf 7969786158045244817434) (lf 1106026) (lf 1106026))) (node (node (lf 26941055131685) (lf 819749693805658152) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916693) (lf 9150503900445091135552) (lf 14295916693) (lf 14295916693)) (node (lf 2105565) (lf 7969732104954111623176) (lf 2105565) (lf 2105565)) (node (lf 900819990092513334) (lf 855785095410728998) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 1663115) (lf 13422362664) (lf 1663115) (lf 1663115)) (node (lf 105015642841239) (lf 8265006130714777223212) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690018337) (lf 138004682154094) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506491) (lf 7453250294686092181516) (lf 3506491) (lf 3506491))) (node (node (lf 120407060603027) (lf 126457259802696) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595480224) (lf 954875276826345524) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500509225) (lf 1130494776672829472) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506547) (lf 999900282278887444) (lf 3506547) (lf 3506547))) (node (node (lf 12013854883) (lf 819740901202378780) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 918839882200645690) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 6493884492663606050824) (lf 1859795) (lf 1859795)) (node (lf 954848892238331932) (lf 891813892027105312) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 97318390243469) (lf 8456142888) (lf 97318390243469) (lf 97318390243469)) (node (lf 14161600663) (lf 1116998269160849472) (lf 14161600663) (lf 14161600663)) (node (lf 3195139) (lf 828759097586614280) (lf 3195139) (lf 3195139)) (node (lf 9060565050) (lf 8560262118987189125158) (lf 9060565050) (lf 9060565050))))) (node (node (node (node (lf 1204359) (lf 1035940073541779532) (lf 8560145030894435418160) (lf 1204359)) (node (lf 16040583343) (lf 105560230330408) (lf 16040583343) (lf 16040583343)) (node (lf 15101272265) (lf 954875279644983372) (lf 15101272265) (lf 15101272265)) (node (lf 3195157) (lf 8560181037701221892104) (lf 3195157) (lf 3195157))) (node (node (lf 1433739) (lf 11543756844) (lf 1433739) (lf 1433739)) (node (lf 11585104751532957909018) (lf 9150539918246993887276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007363) (lf 1130484879725854732) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 828747003763834900) (lf 3375437) (lf 3375437))) (node (node (lf 88521223348365) (lf 136354072559706) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295867593) (lf 136347495776308) (lf 14295867593) (lf 14295867593)) (node (lf 1941709) (lf 1130514568285077542) (lf 1941709) (lf 1941709)) (node (lf 3408255) (lf 7305658333195195957270) (lf 3408255) (lf 3408255))) (node (node (lf 1035923583015338118) (lf 7527172387765978988572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 112157300195386) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 6493929528659879837704) (lf 2039929) (lf 2039929)) (node (lf 9329000488) (lf 7969759141945038684196) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 9463472261) (lf 123154363039840) (lf 1044946176573243466) (lf 9463472261)) (node (lf 1466419) (lf 1117009263874179112) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 981901274113589332) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 7969660049559096819724) (lf 3162407) (lf 3162407))) (node (node (lf 10403094675) (lf 112162400469046) (lf 10403094675) (lf 10403094675)) (node (lf 12886466742) (lf 954863182198259764) (lf 12886466742) (lf 12886466742)) (node (lf 108203214782563847118798886) (lf 1130507970007253012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 8191075026037589147668) (lf 3391835) (lf 3391835))) (node (node (lf 516123) (lf 954848888546983964) (lf 516123) (lf 516123)) (node (lf 15503777987) (lf 864791191127326774) (lf 15503777987) (lf 15503777987)) (node (lf 7449976881) (lf 1130534360165761072) (lf 7449976881) (lf 7449976881)) (node (lf 12886040640) (lf 7010483408616565243930) (lf 12886040640) (lf 12886040640))) (node (node (lf 10920940892388331913224) (lf 8486484144393913319452) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1728707) (lf 123153758814266) (lf 1728707) (lf 1728707)) (node (lf 1040507) (lf 7305631303900850290696) (lf 1040507) (lf 1040507)) (node (lf 119856096297012) (lf 6494019617145101828134) (lf 119856096297012) (lf 119856096297012)))) (node (node (node (lf 145140366778372) (lf 112160655638556) (lf 145140366778372) (lf 145140366778372)) (node (lf 11437512784544503578662) (lf 94566456131628) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832738461) (lf 1117012562409242714) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 7010483400919983849484) (lf 3424565) (lf 3424565))) (node (node (lf 116558702747794) (lf 109964048269376) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691323553) (lf 918839882200645684) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266164902) (lf 765696606900404250) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391851) (lf 8560036929110215540756) (lf 3391851) (lf 3391851))) (node (node (lf 1008911880453062800) (lf 981870486713958428) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128107668906183) (lf 9150539923744552026166) (lf 128107668906183) (lf 128107668906183)) (node (lf 1007699) (lf 1130534361642156102) (lf 1007699) (lf 1007699)) (node (lf 1106046) (lf 7969849208440028119066) (lf 1106046) (lf 1106046))) (node (node (lf 59926403964941) (lf 918828887084204072) (lf 59926403964941) (lf 59926403964941)) (node (lf 990910679573217428) (lf 954868681233039424) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1810621) (lf 6494001586253917896712) (lf 1810621) (lf 1810621)) (node (lf 1008906381418037302) (lf 999900283486847014) (lf 1008906381418037302) (lf 1008906381418037302)))) (node (node (node (lf 1207006483456303108) (lf 15033172008) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 135801968320663) (lf 7527172396562072010796) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345490649) (lf 675614719150833672) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408193) (lf 7969786150348663422988) (lf 3408193) (lf 3408193))) (node (node (lf 981870491076804746) (lf 116561923440716) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033746499) (lf 1117004865827602484) (lf 5033746499) (lf 5033746499)) (node (lf 16712016073) (lf 1130514567882424352) (lf 16712016073) (lf 16712016073)) (node (lf 3424633) (lf 7969885233938512265236) (lf 3424633) (lf 3424633))) (node (node (lf 8338730055520019054755) (lf 954848888547131420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 1035933474257109050) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 991349) (lf 5682263782215928414216) (lf 991349) (lf 991349)) (node (lf 85771235967004) (lf 8191210140623480274976) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 130303739076749) (lf 954863182198259752) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568621060294) (lf 9150503904843137646664) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3326211) (lf 8191147077034557440008) (lf 3326211) (lf 3326211)) (node (lf 900825487650652224) (lf 7969786166841337839658) (lf 900825487650652224) (lf 900825487650652224))))) (node (node (node (node (lf 1335435) (lf 1008922873824018516) (lf 8560262124484747264048) (lf 1335435)) (node (lf 3288703017) (lf 954873077803057192) (lf 3288703017) (lf 3288703017)) (node (lf 136904298930389) (lf 9150566957436944203852) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 8781695088973470040072) (lf 3277079) (lf 3277079))) (node (node (lf 1695919) (lf 13422362676) (lf 1695919) (lf 1695919)) (node (lf 12953559197) (lf 9150566939844758159404) (lf 12953559197) (lf 12953559197)) (node (lf 1941731) (lf 1130493675819008012) (lf 1941731) (lf 1941731)) (node (lf 3244369) (lf 7969687075554907602964) (lf 3244369) (lf 3244369))) (node (node (lf 121506840682637) (lf 136354475212896) (lf 121506840682637) (lf 121506840682637)) (node (lf 1745101) (lf 900819985864540214) (lf 1745101) (lf 1745101)) (node (lf 7449960551) (lf 1130500274902138922) (lf 7449960551) (lf 7449960551)) (node (lf 3539327) (lf 891813891356016662) (lf 3539327) (lf 3539327))) (node (node (lf 26940786663461) (lf 7822338307344378200092) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510190665) (lf 1008922871206674490) (lf 6510190665) (lf 6510190665)) (node (lf 1693419988130267224) (lf 7969669054559328321544) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 9329164328) (lf 7305703376888051138596) (lf 9329164328) (lf 9329164328)))) (node (node (node (lf 10000375941) (lf 1117019160754192486) (lf 7969885257028256448574) (lf 10000375941)) (node (lf 12282388643) (lf 1117012562409111592) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029609626) (lf 1008922871877861460) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326247) (lf 6051225687487578062860) (lf 3326247) (lf 3326247))) (node (node (lf 12013723795) (lf 12214681654) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 100062672109620) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 1130496975025029142) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162463) (lf 6272631656766815633428) (lf 3162463) (lf 3162463))) (node (node (lf 778303) (lf 1116978477548240924) (lf 778303) (lf 778303)) (node (lf 5973286983) (lf 8265042165009354391606) (lf 5973286983) (lf 5973286983)) (node (lf 893033) (lf 138001998348358) (lf 893033) (lf 893033)) (node (lf 13691347020) (lf 8560009910810986151962) (lf 13691347020) (lf 13691347020))) (node (node (lf 1342130966965354539) (lf 8486511165991677591580) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1744981) (lf 136347898544186) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 8560009900915381501960) (lf 2056411) (lf 2056411)) (node (lf 126453166161972) (lf 828759099599880230) (lf 126453166161972) (lf 126453166161972)))) (node (node (node (lf 79174032212100) (lf 126454307012636) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107957927) (lf 7822239236948668891180) (lf 101717107957927) (lf 101717107957927)) (node (lf 1576329145255452762) (lf 1035951068054077536) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3359031) (lf 828752500785184780) (lf 3359031) (lf 3359031))) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (node (lf 106115557105825) (lf 1035933474257109044) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274569) (lf 138001058578458) (lf 7047274569) (lf 7047274569)) (node (lf 3539307) (lf 8560054943508725055508) (lf 3539307) (lf 3539307))) (node (node (lf 2885984291) (lf 819740897981153308) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874296258696) (lf 981884782781349942) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 111830139851395718072385586) (lf 1130534363923857512) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85770967089180) (lf 7305649331493499338784) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 11068532859376786243596) (lf 1116987273641295912) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14967054535) (lf 981890278997311552) (lf 14967054535) (lf 14967054535)) (node (lf 14093884496544902529086) (lf 7453232278088559411208) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 1116992772475125814) (lf 8560145025396877279270) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 112711552868493) (lf 1032232) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076626847213796245654) (lf 8486403088396713525292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345441441) (lf 1130493675550572552) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522881) (lf 1044936278015803404) (lf 3522881) (lf 3522881))) (node (node (lf 18143888236557) (lf 13691076684) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663171) (lf 1035944469373550644) (lf 1663171) (lf 1663171)) (node (lf 59930564976683) (lf 1130494776941264932) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539321) (lf 6272586621870053474326) (lf 3539321) (lf 3539321))) (node (node (lf 11611185315) (lf 85769020981276) (lf 11611185315) (lf 11611185315)) (node (lf 5167996941) (lf 918844280247222330) (lf 5167996941) (lf 5167996941)) (node (lf 8523817079) (lf 6493920521460625080328) (lf 8523817079) (lf 8523817079)) (node (lf 85771236130844) (lf 8781695102167609573408) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 8707709976289488486540) (lf 105557411708968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108007568620961942) (lf 954873080621727816) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3547567) (lf 891813890416492552) (lf 3547567) (lf 3547567)) (node (lf 1035933476740448320) (lf 1044936280029069354) (lf 1035933476740448320) (lf 1035933476740448320)))))))
set_option maxRecDepth 524288 in
private def p32988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaf289ac52110fd44c68958ce9027a32ea895c1350272332a891c0030655445e0b280410305444666d910d826a3302877c53d0f513476109804f04c6065265ccd2b0356321a3d4c5cb0b8e1ea48958069197233f4109911103f605b40e54d0985a2098c15b4cfd9972342489591231a3a33f40d0910c99fb32e46848d1d02ba1ea40e685cb0b8e43bc67e8d451a6e07ec10782bd0572443e12882bf225d193e3278224a21b325401b9088a217443c31b4d29842609fa65cd10b04a244ac3d481ef1a6e44c464a90ef19fa079c6949123221a0ae40a88213022e347465c81a513ba00b488b8636a21b43bc8865133821a447a885d0ef19fa442c15b5131a1de33f48958041211544be112864f031144b63808636a2571ea489491119a8a4442894c5cb0b8e07fc101806d041e4492891c7a90b96171c0478093057208a489181ff224f080c892c1670395448e0529110a2431c0434145f38be61a1c1944d4584120b5c15c47a98f52351288fc5bf223b01ac07a511b8b96171415b82bd04120bca53fc56d0ac20134027827f14fd1ea63d491152221446616882b8a22f17b43018054a22b0b4c15c51138146017a3d4c7a9056e0b4c888d0ef19f9329e05a80e48f5343dc69487a9041234dc0e78d0903a2329c1328ccf0082060c01190f9026a33b2887c7010c05185e3818616a21b33f4885c2d31a8943de03690f6a13b01bc84e51098bea18f2883c03700bd441638b86d78e121b5a881c26501c9440610480a7045d31be2df8c6ea1ef083c0e350f184ca0b4c15b50ef8b7e04b40978ced199e43060358c6e93bb058c0c447a98f5229fc4ee4c6f817a03e253fc09b0579277653f87a91abe31bc2da85690ac20a8c86082130412347469b90ef13be278483184db09a213744ee50ef834a41dc64a50c18f52357c15b9077192a219c6a282d11a6e06940d58d1d1ab6342283bc03d00bd357e04982bc9ab705940ca4a7f8f520adc53f84f11ab6002c008803d0332325468e8d4505a234dc0d288669ab729fc27b87a9056e356c6a282d1030634dc00c816510ce019468e81a51929356e15b8d091a8a0b4469b886703563254556c04b00c929fe3d482b70b8a15846af85ad05a243da3d4c7a914fe325454dc04b007a0d6c0324a7f94fe17142b08a9b1abe16b41318d1d0352219a553c3d301b12a6e53f87a90b523512373c5470bf717ec3734a7f94fe225426d87a9080616d41518897151715fc2ef90610b3129fe3d48aa7155a357c2b4856109ba29fc2678351218129fe2df8a7f0f4e2a9454d8319061e356c5454aad89d2357a553c5691abe15845568a8313be139c55390f109a12ab63d585bf153e2aa418c830f21dd1ea62e285610546357483b8aad0f5216ac6af834915051ea63d482a320ee2ab42e285610b5e13c413288871aba0cfc6ab805105fa43ca87ec013004e060a3d4d07705462ab43d48a831aba171c2df833f06960e841d28d57192a2a3c55190b9007a424c0518062955b31bc2da90fd09ee13cc5548aad154e142c2c285df21ff1c4c30087058e0a170a87ec5c50b7e15842d58319061e2aa454f87ab21df2a3c6adc37706c6356a83bd0ef20ed43ee054805ea1f316fc87ac06b01f141de87885bf0ada15ac2b082a304fe43d46af83fb07fa0e5c234907705a60ae410490f78a8a34da87acc6f0b6a136c44b90638afe418a879c56b0ac20cec1cb83faa1e3098c6a250ef84ca3512332c56b0ac20ff22ffc5ff0cc9435686a8666a1db10542d7417182de05c42ba45fd8bfa1bf2875c58109c61662874c0eb0209439e2bf90d8a1cb1bd432ac7090ca917e637b85f90cf20b0a871c58f0bce0a142d750e1a14200a286fc6010ce943762c385e0a1b70b1412c86750cbf1c5432f50d98b6e178232bc657058a17e433c50d78e26435638a8652a1a70924851c5c32146195a868c5770b391a9e37c86a6a19f1af4364866e8d6b1c5435a50cd8d6a1c5437950cb829e122a864c5f90cc60962314c629218f1be432b50c5853e1762861c20d03891b1637b86f90d89430627484eb13a942fe0078025064942f602580ab00bd42ee05c80d2a0f30c1483c50b980de0e441828378a16f02d406950b5a15a0d04709464f8c6e1c0432750b3812a11a2858c58d0b6142be14e85d8a15b0d2419f8e16a15701442c8833a80c3012c0548060a1531b8430f50a780a20e44261c33b0976130c2ba50a58132027401450a38df21c2a850c16902d615d21fcc59107f201441c8833aa13f01bc648909d87260de284dc58d0b5542662d48424a12f02a40a8509587360282849c44f071d42462b1856f07f5423e2c585b0a11b02a40a9508b81524226025805ea10f02a4025835b00c11afe38086bea10b02440ab5083809602ac031508180960d74031507f85c208ca83ec3a70d061c0434d507b841614ba83cc06f07220dc21ffc3ff0aca0fe283bc5c50b92122a83acc8d08523242839c5c305861c1c3848676a0e3115c15085d8a0df1c54382506d8422071a283c5bb0a1a0d8c283506b8b861934374870ca0d315ac28d9067889e1762832c5bb06c610ca831c59b0bbe4186379905f8e2a1c4a079c0c501e541762bb84ef0816167a82dc5770b0616721d8c3b1076600a282cc5770b3a1554123505782da08340ce5055830e06ca2ccc5770b31414e1d083a5184d) (ReplayFast.packedGroup 6 0x2344455823b052e199c38a86f3084224a42cec4f10b5910862bd8abf035e3412126c87b0842238c12682c3035646b4455424d8b7e2454468892b00ca31bc2e485b50b8a19dc33c867f0e121be434086690dee1c7c14b854d0aaa178422c919b08b624a448e859d08061212032c84310f6172c2e2824d19b618dc0328c7b034a337c66a826319c20bbc2104065849a336c0328cab009600e402f809322f614f4676463780ca32ac31b8c7b18d7012c01c90fa8c6f21ec1268cdb034a33540d88ceb230e130410a8528849b0194655824d00964622126cc7b0c6e460c31b806518d6210c43d856d0ac2093413e82851256234449488ab0476092432e86810dfe46a2126c6372346081c468892b00ca31ac421887b0ada158413d8cd5050a06840d4892911562afc11d90e50499468e31b8065195602d4421887b0b9617242b68561236e09ec66a82e10342334c02280d3024e029c8d151b7908609a466f51b5815a08ca8d9c6a10ce6185231bc6372363082415c4613837a01d432586c10c2546be1038232a29701a405381ef22950ac68c9867880cb22ac03282b1235b16d449588d111c60a9c8b44065856221ec4558cdf0522019463d81ab0342336c66a8d090c6f3384210c92b11a20a9c4714065819217242b5804b0c6e46941eb8421007a019231bc04b0b9617240948637222546ae0b6820d03950ac64218cdf050a31ac43d892b11a222ac49482b10e121bd48d4c4eb157d0ac611d85b50cd20ac414b51a79156469648580cb10c1468e0f7822ea343081c0ca51998b36446e2e186f50e121c1a86ac6590c831ba43204d5b801e00dc09580f69087234442188bf055e24aa2fec5fd0d5131b61038d5a8d8b1b1423a484390862342587c2d1056d210e42188be957f15fc2cd4843957e16d411e884302f22c3c15b8c6d21aa2b82587c843161e34f488d8cdf232f351487c91330046003c8948182961f21ec2b48561232e0b4415e8213042e2c3c0c3828d124613c42685197908621ec67091991a5a0b8407ac06b0b7e03e407a85cb0b92008c00780b7232e060a8ccc06b0b9616fc2e285c704360bbc07c80f52266008c00b800f0296060c02f81ff1912072c0d2820d1a29465e0f7812a961f43bc68646b78e121ada421c92b0b0e08f443d85b5232e2c3c2bd82970cce19ac33887150df21a0432986630e3e091c12c82570342037c0c3919910860a3469e8c871abe41da8ccc5b521ba15a42e3919f08b216fc2b0856b18a6116c8cc8c5ca33f13c42544b0f9256465c58b8b0f0b6a467c3304b0f847a161c2da825901be2c1c86e919f0e2d2c1e2df8b070ac215ac22c845b23322c3a8cbc5870b6a15dc8cb859b0dea467e384866922e9465e2b485c709b612a255fc87b0b6a2afc11e9196a33b160c2cd8257034e0b0a8cdc4590b7e15842b5892b122a116c48e919988320fea55fc87b0b6a2afc11d9197852e199c38a8675232b088c16151938df21bda8c8cce118de33128c7cd45225146366378cde8d4b1c24352518b8af608ec1245189815644ea8c3cced0a7a336a8c2c41107ad460e1688cdea1bf0b0c86f8666a30312ac293517f8476091a8bec06b039245e601190f8994706e41709133193e328c0e98d02a2ef01ac2df802b005a329465b80b7022603da8bac23d055e0a5a389c7150e26439a4e8ccd90a023392327d0ef0c9e085c8ba89d11a26067c0d28d05190e00ec8b649e1a0ea31ea4e8c5610ada085c15e864f22ea09fc63785bf13c227444ec852d073603b422e8ce8a2eb085c15e82730a5215842b584cb1a37100467fc39b0a5932be1cd84688c9f193c877821722ea45dc657917904c645ec64081ab036233fc2528d1aa2f700e48b65179a1de44de10b82bc995f085c88a91370b9617240928cef19aa32bc07e884aa2ef43bc10b90f9057a008c007826322da32040c181ab19fd451e0519146a2eb193c87791750b7e27644f08217222a17242e2839b057a121c13189db08b634628bad0ef22e7085c2965171816e43e28b7c165030532b6656916f192e03f464d516f820603fc6554cad995a33440808c9ca2d315ec8b4516d8096017c04a852ca2070134881464fa1de085c88a90f70b9617242df9165057a0ae41288265057e456c03590f901ea008c00b800f016e04ac0c1911322ce193c4ee516b99ee04bc6635169847643528add15b197604b465e516599e204b40978cd918de32fa322c7010c89327e8b28c9f1941459e0cf81a518fd45960ec81d11a01458e3788606a2c316fc64690b9191545660d29158a1ab091c86a8296a2bf1c54333515d8af6091c872859aa2b704bc09a8cd0993f073c64f4061807201828acc02d00a9455e2b68561222a09fc15e51559a2e12d46a951538e06183a837c5bf19aa339425a90b919c51bae2af85c320de1baa8a8c0ed0381453e87f85e0a29b15dc87f90e68c03180438990d8a2970104042463982c6450c0de86390e06191a8a4c14f05e5451e03480370109448e5dd8521177118de2e585c9006e00e409445ed805617d402c818b0c06001c2f68683065517d631b863d0bda17d4301868b224601628a2c6f10d0d43c667c90f11a85450e0b1818aa28312d417b832ea27f008c0e5513d831227740ad8d1f2273083c0e54c6f80d631ba695d0ef227234aa89dc03900bd44e6109913784c6)) (q (ReplayFast.packedGroup 6 0x33ba1b5c0e903820dac58b869b1a561a1c09b8c6d8a7a3542343c5bf18da1a1c69b469b86d6027c1cd85f30d3644aa1b5c343064e03a40e085bf0ad2158467584d9026e04e46a8853d1a5a3434699836b096a0e4c629850123710dae04f8d0d1a060dac25a81a10be933ae04f834301d20e6c09c85f31a3234cc15c82bd034a0afc1288b89235e349a5c4c09f0132072c0e3815b039a44ba341c6030e021a0c194436b813e0af412880991a1a340c0d0913c81d333ac103804f038216fc1b58137026a2e246a280ad0be6331405083f300d201bc3f48d47194a352407491ca86d733ac103836b054635021b5c36b026e17cc1cb8d468d0f2eac2908bae86d733cc67581c1068604dc09a85f31aa233141c98d4905ee0dac34986f10d0e34f4103804f04d2066c255832c99e70e6c2f94ceb99d6082415c82d11a8a04b46794d09827204b467c4c55896a3152675c1371a2a17cc0e0912319d6354468485bf0ad2158419384b509b2315662a852118a5448e0e0839707360e4c6a38d511a9212d417b91b706d61a14348c7030d214436036820501410dd60378374a1e3029c0504d3f815a054a1b5c36b06ca348c1bf8d01194917ce09b81391a9907060e085f3239243c46958d3ea1e304dc2f982071a7e35066a28b888be717cc87881c1026e35046a88d3f224634bc1f9853d2219448e2df84690b9215b42b085c50412351415c82bd09160b441f1827e9a8307048b98d3f8be6348687881371a13351c1f98135198933de00183288be717cc0e0813719ee47248e28d5099ef17cc0e0813719de35440768561064e15a426c8d2099df0d0c29682170422348c68a8d2d02c6069464e832905ea0bdc3248d48993b1a2c360863d2302062a5c4c0e7025a456c67a869b84e60af22f9c1c123ae04dc2f98d491a8a04b467b45f3838243c42df846908d617cc1a185c90b8a0bdc19486830e021a6c1d3836301da1fc45c491d9082e4732324c5bf0c8f01bc1bc45f3826e07046758d510be612d468a8d45025a33ba2f9c1c1026e0c9c6758d510ac215a426c80ed2245070609b90f1072e0e6c6a881c11a5e027c09b90f1072e34fc0e0c13721e20e6c6a881c1238a43c41cd9155038304dc8788393238207046a48d091a81070607691c1026e43c41cd8d51193a0d0c04a809f013a0bdc2808647032e056c0e085f30c91191e25591b70d0a08bc38181cd0c8e06fa8e0c13721e232741c9809f01da47046a482b905a235028e0d0f1073615841cb856909b204dc6a8809f0a022ee425a91c0993b43c41cd8137193a476c58b8d2b1a45476e878839b193a455609b8d51072e15a42b084d901da348689184b50a7a343264ec137193a2c5c6908d22993b04dc878839b1aa20e4c1cb85690ac21364076915523b632746808d231a8a459264ec137194a35140968c9ca3b717242e3807106fe0e3c5cb8b9b0a4a2e528e5c02b05ee0dfc03b86110de21a1c8e551d9809e081c05051d780de16fc8eac2ff06f1437e10a90de9aaf0e5c1cd8d56a3a7025404f822ea2ab455489151d187364722697c53d1a5d473e2e485bf0b8a0e5c23480a107be4736056848aa3970d0c19451c9842a14b28e3c39b19d543c609c81371a9a44ac09690f09a03081468051c59a56470e29e8d2c9a7f351c15c82d11a7d470668a82b905a2344a8dfc5210a46448c07589c69aa31ea46a851bd805601e28ddc095046546e629e8d30a36f0bdc1a1832aa35f27742fa84ab0a5146b60e7864ea3570e542964d219a1234828d4c0f523472744676436b8a020daa8cdc3270ac215ac200518f85262992376c7090dda157a8c4c2a713e1460e02280d2a2fb06840178054a2f7458c3285125895614c286fc4cb0a61347610482bc8c971b043254d039a06347c0369124957f059c55f4d05816a440a346c6730d19340603481e5038d33ae105852c9973045c85b4ca382ce060a636cd1f052634b258bc06d23552b8615882ca957f01b40f081c89553059468e484380ea015c2dad1630c2109360278c6c81eb210c032824d01ea31bc03585cb0ada15842e39133231e16d413e46f78aee2afa2f0d0f9016e04aa126c5e1049a341412685e101ea01948be8d011156224c65191ac8bc301942f091790305178603585bf001e03e22dac283235607fc05682e1235d0936032806b10f605e412680f521f244cc0118b07163205ec555424d849a03d2210c2a70585093643d81af049a15dc55f86f70df219e40d5817900ca31bc035884300a6050421090f92266008c583917d0b6a05ec1658ae119460b8468f45b580ca01ac0bc913321f2008c5838892849b21ec0d5817900ca31bc035884300a616d407a814121f244cc01184210bc205ec5838aab14d62aa4126828514e12c1e2e585c704060804334c205039517860328c6f108616d458c8b17159e2c1c1428ae105960a9c33b867f0e121a04334871f052e15542f044218ada158413e8d4519710936153823b22d20a5c0d590de81eb210c12680f5050a16d449588d1115624a411d8421027a04ec87382970ccf1c5c31bc7090cd1108612680f500ca22ac4688c6f10f6172c2da85c50842330417781ab054645a2210c06518de32f41688131232103d612680650b96171417980f50ada15840328c6f108609f453f820904fe21ec87c8023032e0a8c2da85c51256) (ReplayFast.packedGroup 6 0x1a1c64449d98732437a343c5cb0bda02ac1038b17009e171c1179107040117b601d90bc86d70dac4ec8ce5193e1a1c2f6837901d22c1c63d45ed99aa16fc1cd846908f2339c66d80e918f6338431d8cd302ba067c09d8cbb07e617b4671468793b21a1c6704c9f93b23276668813119c131b6036906c93b30dac09b8d491a5a1bac6368d151a5a03a464485bf13b20e6c23484791a96327431d8d06993b0e6c0ae819f026a33141f98d470bdb0bdc19f85ec93b334546a684291a5a03a4644863b1a0e067c5838d2d1a0e172c2df85c71a4607ec0e789d88dd704dc3754bb9809600ec03146eb825a33d2215c42b0dd52c1e054804b00da18ec02f8011006e2c1c0e44b89a27632b24e8c06d0b96171c89381c68d830d8c533463d806e012c889463b8076422a1b5c63b01d20dac63d463b826e03a4644836b81560dac036820503960064307c01100bd0dae2b485610c1e0de409b81350be6352468a8d231aa233141f9850109b2351c1b584b501da2ee2307c60f19c2471c343460fa38e17ca1bcd1a300c9019e01e8066838300dc889418d8852350a07ac20b046503a60c680e904260af413980f5038235148ad86c1072633ba0e0c0f50c7603a207ac18d01d2084c15e826305722c5c2e585c501ea0704179913322520de43279197193d0de6074818d038234ac07a806b0426013c88f82b90b8a172c15e826305e6052c050839b04e6330409e8d32838303d40c680e904260af41398b171a8a33bc65286c107361ea207ac18d01d2084c15e8273162e44c48e88b8881d306342df80f500de03a463780f9004a0de404f839322ae1b02074c0f500de183c0c680e90b7e335466d863d19b2083c15c82bd03960afc128802703820de231ec60f01d2336c66a81a50b7e03d485c8ce306c2063431e87a920de450c1a185f48c7b063410b91aa81eb06342df863d00d603e401191390b7e18f403580f9001e008c637860f031a03a407a8c9d0f52274465291332252193c0c18c9e994b03a407a91650a0245aa64ec18d18de085c8ab8cff0d8331bc360812f027a33e2360ccbd0266332a31ec60f031a03a466a8cdb034a18f403690f7041e072c0e682b9057a056c887463d834a03a4672818d1712336410b82bd04a2277431e852d0a521b041cc84ab0d1646dc6714c998746233230fd1b11a3a0b4413f460f831a03a42b6856104120ae415e82d1231a09fa0c6c0e90b7e063430f8ce11a5a01ac07c80250c1e35241bc839518d9183e074861f232203d43078d15162e348c2808d51027a47446a6460f81d2187c8c88ce10b7e01ac07c80b7196e447c07d818d22ee34b48ac86050e06183c0978cf52266329462ac37f00ed18ee55f85bf217201bc2b0856b193218ec62a4c9998de315255fc3952391187e30f80e90d0e0e4c8eb463b81f200941bc83930801187e31d861f031a2afc637813b198214f466749d19a62347c2808d368c770c9c30f818d18aa31bc4e8863a98ab03a48c3461f8c3e33cc0c680e90b7e2afc0358c6f223e03e407d80b70a5a084409d81310d0e18ec6608ca9197e32f41ef802d2266332464c81d10696210a55fc0e919c633ac1f9869b827632ea30fccf3064e187c637863b81d216fc2b0856b027604c43438cbd08d211e41fe461f99e603a467291c905ee06340748cdb0b9616fc2b685610b8a33540d2852d042233640b18ceb08d2187c67383e3082e11e465d828305de3344129834305822cba30fc3450bdb3274194418d81d203d42df8c55031a33848c88d5100d603e401285ed0a0235241bc8393027a35322f6c18d0d360814691418d98aa16fc2f6818d162e081c6778ced171106362f680e90b7e2afc0c6806f21720de4671802501f1063655f8c550bda03a407a85bf19fa01ac63780f919de005c01280af040a340468185011a2e354c663816304a6038430f86e10c76063425584af06760d4c6ac4d0398de04ec65f4d018276333a67ec0e919c62e24028806d040a473c3434abf8bda16fc55f8ced80de475255fc5ed0b7e33ac234832718aa15b42b0856b157e31bc14183fd082e0d0c45a88f5055e231255fc0e919da33546728b89096a0bdc55f832f19a61a2c0ae81a10d8218f40c54cef8b9617242df8cee971303a48d445ed81d217b4343809f013a026407480f51aae473c1c98b890a02354a2f6cc550bda274604f80990b7e03e401181cb18de03a407a89d1072604ec6678cc70a0232fa4e8cc6f233517b607480f519da17b458b89d107261a1a2f6c0e919da0d0c07a8cd5096a17b44e8839319d517b60748abf1a02334c64d81a10bd933ae074868698ab03a42e585c90b7e082c67e8ce100d6447c07c8017016e33ac0748ce122ee0e541cc8d491a8e0bdc62a4cfd841614b4679c0e907361a1a677c06b223e03e400b80b719d7028405380ad025531561a1868300ad314e89086028d3703a42df8ce11a4601ac34d4b8981d216fc6718d250d3744fc07c4687827604fc6658c6f19d10dae68a8d510b7e15a42b084d91a8e12d462941c1834a2e22074c0e90d0e0dac6958cfd0a7a0704074868706d634ac67e8d2f01ce04e488883f31a651a1e0e0836b22e60e6c1cc81391aa90dae69081c181d207042df85690ac20c9c1b586871a5633f426c853d18aa3432343c0e906d604dc8e18d5086d703a41b591c9026e))) (q (q (ReplayFast.packedGroup 6 0x350e02180869a83350c09a8d409a87350c781813d1eb1350e09d8137027e3c226a0c139026e3c9269bd1530d0934ce1958c5300b134c6228812a9a5f00dc0434d2d817a0392693c467076a10ea692c0bd01e1348e04a8489812614b2241c4890b9e120a690c0ab1a3f00f48404d1b892600a268cc3b5088a118421d4d17816e042c0784d1583e21762184c4550bb10c1e18483070ae9343634683289a17331c19242df85ce0b7c2ec4d0981b211540934d07841202b416b822a9a0705748be910b031134061a9833a99ff08243604cfd8046034a67cc2db0bb133d602b85b500ed33ce0f985d899e3114c2ec4cef88e60e9a675c39b19b509d613a826f0ae933a610b90948c3318643084613820600c43094ce784760a52309c1d10c2507de12386550cee0b0a0fac1f703ea176216ac2d50521339616a85d899c7457c3824ce185fa0c9266fc34b00b9336e10b852e99b300640c14cd5a2c60162669c2fd0675334633f85c283fb0e6405041f983fa17540fc4ccf842e0ae2665c3530985063603a818d0c2133262e1867f0589331e1818cc5860215d2660c5a5051132fe10f8892997b085c15d4cbb8cbe194a65bd0ff0bb932b60228c95216e0a0a654c0392111329e1ae8aac994b05740ec817c951702d48c142818b2a09ea13cc2790ace0a024f0c5b7229d130e02884c287f30fe41fd4715860a429a388c5b722991c3e02890f28e1b16dc831470989b642d2383c5bd22d11c0e2de91748e0303a44f046f98b6e2a2a378c5b721b91ba61a590ac8dc316fc84f46db81d241d2282c5b90a09140e2dc8502886316ec218442d8b7610b2125c57b049509262bd8248849f15ec12743c98af20f221e3c579078d0f162bc83c4848f15ec123459b8aee166a2eec5b70bb90a562de8294886716ec219442f8b7610ba14dc5bd05350a662de8298852f16f414b459f8aee167a1e1c5790785177e2db85de8bc716dc2f146cf809a44ea364c6f90d9d198e37c86628d5f1c2438346278e12189a2f8c6f10be11a3e37886ae8c6b1bc431a46198de21862340c7010d1d19fe340867e8ce31a04338465d8d021972321c6810c8518b6340862c8d8f1b2436346bd8d921af2354c6c90d511a6636486988c571b2431546d58dd21b6a368c6e90da11b3638a86d48d671c5436646738ce61aca350c6730d411ac637086b08c5f1b8431745ef8e0617ba319c7030c65170e38885c28e171c3c2e147078e0e170a377c70d0b8517de38585c28abf1bbc2af40098bee00222f8c5f1001117be2f780089943013c8d04c9f8af645fa64ec58d21d9326e03690c2992b011485d4c93809242021b8c06f06e10236034808c811301a40444195809e06521b9c06f06e50dde0378376833b013c0ce4199809e06620cbc04f032d066e027819a839701b40e541c580da07120e3c06d038d072603681c8887b16fc21e443f8b7e10fa220c5bf088110ee2df843a8677014419d408780d2021a042c0690109022e034808a80c7012c03140f380d603ca078c06b01e103de03580f6888716fc221406586c20192334c06d0cd132460749160991f00ec8414c8d807a421a645c04f20ad32260748c94990f03a46484c8581d2323a641c0e9191932060748c8a98ff03a46424c7d81d2320a63dc0e9190131e60748c7e98e703a463e4c7181d231e25c4c0e918e52dce0748c70959f03a463d4a7f81d232224ecc0e919250bc602682f0936f013465346878cb21936374864c8c3f145c2ec4123a34a2b3a072c04d01c9048609185d70241183e28d81fa8c0f106c84d437986f203fc07e8e3486f3396c0808eb285e300dc87d42e9812614ba0e0c469076a11020c6c6f10c0e015207cc2f10ba20ba2032c05f0ada15840328c6f0c3d019602f8209057a017c07c8a7f06d602ac032806d0c1e19a2032c36b00be15842b680f904fe29fc6a2856903820de40c683f3238e13643d480650b96172409380ab0b7e44ec65689b9237e272a0c6cd4500ca172c2e48127015629fc2df913b195a06344dc41c180be29fc0e0437980be15842b680f904fe35142e585c90b7e15a42e381270d0e0fcc8e384d90f520de42808d0b19e2328469280ff096a26dc1b1838f13451a1e2e585c900be3514093836b015603e453f85c50b8e1a1c6688ce919360e3c243847106fe2e244d0468780be3514684436b8d3603e602f82092231017e02f806b01d216fc1b580f9002e003c87d89d919110dae02f80e90d0e017c1b589d998de03a409d8c788d0f32241b5d1710d0e012c2e585c922260daa375c2010d83029c119469b81d2321a343c03900d6172c2e485bf1ab50dae095911e80bf0dac3438c9d19c2337c0748c7b0152013c02f800f0d821a6a343c68706d61bac0748c890152013c83b46c1809e09a407246878d0e0dac0278c9f0dd51a1e65282930d0e1bac1b58b1701d2172c2df85c7190a32a43608cb7140e2dcc10e8a69190e07ec0b289d8996f03a48e889e08d830dac2e585c50d820baa654c0e9190a14f464a46c1962e1b04052806901d2321402785cb0b7e171c10a89d902ca31fc0fd81cf14d242544f049d993b2085402785610ad606541348d1a8d8303a46428c8d0b9617242df85c703fe31c40e88a6b14d20e3c3604ca58dd60dac58b804f01d2320c64fc0a920ed2c1e07482e1190d1a1e09b836b01d2) (ReplayFast.packedGroup 6 0x15dc2de806900d60a7c22a812901921cfc2e1865d23161cb239fc45500de01a42848515071e1cfa0eac73103aa1d0c20385770b7a01bc034905b0dea1abc28485150e7e076e22b838e83ab07d439885830aee16f4034806d0ede101c3b090d10dea19543578c9f03b6075473642ad8e621ca40fa858308d615dc2de85130d5e1bd4868840b0f5e08f415690c88f5f03ec034806b104a203c8ff87af062e206c72252178caa462a90ac2492427197437f90d0a42301a4036851903fd483e6e58788a41b08e412447a1853e01a403587a0a417143c3f84f4182f608e47a08246a2231134888481b80e6206a8e5ce5723fe1d1a898cea501fe389a83bc577055e1c327fad1310b853e562c185810fb53e1e8518c9e9f031bd432a8c9e8eb71d6c3b0858302f6327c7a0c65d0dfe372a0fac1f505193aa62c18e6f8aee39ba729d1931b95390e0368e431ca603fc0808ea89ca7390c034806d1c5603f47294f0f812e01bc15e805e9cdf446c6e5c4eb0b351ebe8e587768f4311440a781268eb315dc203870b0bee1aa483b473f8a1e206a0fad1db012e023c0378069001a01b400f85e7211206543ac829f1a120b84169814f00be1cc439f87af0f0607d40c187a11b961f040dd8f0f0bb2115c22587b50f6e0d8c73781d91fe93c3e3dd851707461ed26e5c06d1b9507d616982e1053e01b428c81f48e7f01bc14f8d0905a6017c17085e700d201ac39f845523fe176409480c90a1208e42bd82490cba431c90585bb0b85372e7a08f0f05263e1c6e581a51f393c3e7ca8f0f04a63e02905c5090af61fa42de85f68e7f01a400e800d00da01ac06c81290ba6115c22581ff0e8e08e439f82470e4e05ec394473f8af619742dd873f0e5214542e1520986c610b2903c3ab07891d6600f801d0486179c8ed8759003a003406980990042332e20a83ad21be16341fe85c9199616aa8ffc06f00d6111c8ff47599cae1d643984e879a321f4a72bc7230e5a032c3a147598e461cd400e800d01a6025c00f819523b61d6411e806b0e5a1d1c12480eb0ca63a1c748915f04a60a5a3acd1e3003a0034069808f088a054c04b82bd0eb20abc72b5205878a480e12492018cba1aaa684c069003a00340358d0902413d06034806d00d638fc7a081d11e8547fe1d78440a3fb003400f8182a3f708cc0fc44b9897215d28fcc57b0f893a4e2f38e9299af16f4036806b0536335c6714f338a1e06ec14d85050daa19b2373c6e70ddd3a4e3ef82af108d390e034806d00d6390c79981031d2547de0ff91f5812e023c11951f3892215d28f8d0570a0947b628585111035472e075882ca38716f435750c98b7a470a72bc06900d6391e72b8e469deb160c8f64e819dea04047404e57a3963abc0808e569e6f432438c4e479c8e3cda74cc65d1d3147be034806b1e6a39140818e96a3db096486891eb8bfe1bfa8f4c50f0fb9479e11d90d2a3cb116c21751e380de01ac8f0c3b50881477e01580570b6a46f265dc583047a092465d8258904b20942038832a3bb160c11e82a521b5476e00e80e4a3af16342d751d5812e023c11751cf8bf61bba84fd09f0bed446688c83c2a39b16ec3574e998dfe166a723ce990206391a8e5c0fd01fe38c272ec1011cb94726106816d032d471e10391b8a38b010c04451c38a1e06ec382915f052947062e291bf82e605d42ba51b982ca065a8dbc301075a13cc1924d0185fa34028d7c1b11fb146a605381e50111468e2c285de870f113c1c385d8a34302b4050519b840a08ba808c2e105a6404282cc2c50cee19e432a919320b11c4e38986f2a32f0eac2175191866200a28bfc04d22fd46068c0828ea31b15dc88d905aa30f08848394d5b9ab614128c2c5470bf61bea8c0c58d02b210642f29180a30717942c6841923030a1c2d7517f80a20ffa62ac02b18a945de02280d8a2a314041bf80770c1a1914340836706d2001c8a851758d8e1c2a8b8c06d041e02828b5c213032945a606190f4a2cb010c1c685190111458633b82c4a2b701240145133872244ca15ac20f05691c7635e871d0d761b5429085030aa217728abc411082e0c9211ac0a7011108b611a8093045945568638678a00306ec290900082370bb408d85d883eb07ec0ff863b023e04340fa8acf18fa0a4c53f514f855e416c83090d8a29b115c041812aa27f1b1c38e513d8bce176206ec0b701e1035e06e800f01ad44ee29085dea27313dc3035133860a0cea898c62d021144be28c85d8a25715ec37746978d2e0e0a893c04307120bfc19251238472197412351198d521c2a889c447075e0f5a888c3ad23090a661538298a21f14442fb510b8b2a1002883c59504f943ee2f48480a1e708e41548258a1db15bc254804906020c9286fc3ad07ad437633590c72315430e22c843ca17b18ac38546978d9a1a5a85dc495005142d629c85dca15b116c21850a78d521bf4868509f8d4e0f1284ac57f21a1421e10782b8a1031bd48685077a3260f142a990d0a0eb41d41244d1b892a346a83ac55521a141be1d7843aa0db0ed421e506385620b1282bc6d50ddd3d662e1854f21a13c96382823b22be0a6a784d11b0b313c0e11d829a9cb7059c0e24d5ba3261b626acd11b21a1355e0a381069aab1ae46a9d19321a135461d584329a9b083c15e4d4b80d202940504d49801e060a6a3c4490881)) (q (ReplayFast.packedGroup 6 0x3ec61a58fb09def0d2c1a6904a9b0f48a46c38051009636141a6834b00a23bdc77c8eeb0b521d4c88887410eae1bdc37a86a507913b1e028804b1b0a0d3477c804f1da6129491f8ec69b0f0d0c6c34d89834a1e4a6c3c04b1b12012c0268d75247a361c0978d78a47b012c6c0804d009635d4048813b025e360c91e8d789b0f11e419f8d86a49312442544df98ade158c1fe4de59bf23792923c09b0122146411744d7886e11a2269c4d70ac6134a922c45321bd3ce604881588c33040c30c4e499c923ce40808e589c93040c07e8e48a487128c2ec4d1587163452920c57f0bb948fe0d08724a47b0b4c0ac523b854e439a1b2c2f706c948e600b90f4a46f1bd432a82469aef368c6bc8d6101fe35da6d1d2371ace04046d15237820603f46b2461980ee18640664d33800e00046994da180a201340258da10682367291ac051009636fc1a08db6a467486c20d8738a463486c20d92290e7148be20d921a9a6f34dc03b522d8b1e0a143b4522b8b1a16b2914c3a50e9107de11c81f6a44f088c1654f899f1206ac7e1522580a2013c025833f06963772911c2230f9948860cf81a11be9487604e8051009a487290fc051009a0eb41fe521d87fa0ed423450db8e4a436c397521ba2fe0274028804d08d216341da83fca433179c8eb520f802e002c06c520b8122056414f8152a40b16343b451f98a4617728f7c2a90de247a616191cb8cfe1c7a6fcc19f1bf14536150914ca2eb195412450db830e1d32864c45508ae0c92857cdb1034e36ca82ac09b012208ca7b0c1a903623d827fdc44b0bb13f367728d7f03523b327e2d20123153ede0d281a11f353e560d287249f0f01440278f6b892213522fac5f503153d2609a813721b53c660ae818a99ab0e9c66a869e99af00dc66b4f0fa14a0cea780c39906753bfe26291b89db73dac0d28f669d2702540ac42e9812a0ba2743c38906e939b60b881949a4f0edc186857499bb02e400880d286db11241b68d2699af028c0314cc38542049c6988847816e43d235dc6d50d7520fe366865290731c843a080cb0e5520be0278197003e0282414c3ad104b16542ba481d8bd242ba40dc039155920562a985552409203e22884868fdb0ed421d913308011f5e285845b0fae156c2a98503220a17723eec7a9042e14a23ebc45b0a161c743e547d38afe16623e8c59507ed1f2e22d842c8f7f147c24785028f770a8428d808303fd1ebe187831d00511eb615482c48f2f010c04647838af63e1a398c1f503aa1cc414e806900da14643c18201094a1da23c1c58d0e631cc404b873503aa0a740fa809900d201b428c852b03fe080410d81790f051e1e7dc8fd30a023f6a3c1c097003e06543c1883f0fbe1e6c42281870a3e3f6a3c1cf950b361bd437d86550c82327c3d687bf20aa1e0a398c1f509b61cc43c387690f2e1e8e41f84e10f351e1e39887870f2f13ac26e87948f0f1cc43c3858d0f351e1e26d84ed09c220fc40687778bce181a398c73503ea026404b87310b160af43c387df108e0abc3bb88448f0f026404b84eb0f0e1e7c15787970eef14b4290902a8ee3124419a84d48e631cd42de81d5053a01a403687310aee13ac28c879704021e0c28581791f0d1cc60fa84db0ed21cd42de81d5053a01a403687df047a146442282010f8a142c0bc857b0e611dae2c587698bce16b2398c5f7218e091a0eac1d50e621fcc0fa87cb0b06476c90785770f46482c03586f50d5e330c09a8cdc8e873c647df825320091cfe2bb840b1ab11cc60ea87cb03ea179c3b5858d0b5a13c43f687a30132025c047806f00da1e24117821f030e3f147db87f10a5614047e641d583ea1cfc2f481d70e62075404c809700da1eac15e88470a5a1d0c422473f8e6208f40ea81f51e1e01bc036873f0f561da48ff882f0ee220743d788448ee321143d591f90a1e06ec22991ff105e432466b8e9301d61dec14f861e8ed3075439f87ab0e6220a442288470af208f415790c88e8f0764736473f83ea008400685e70e7e1d1c3bb877106491d1e2f38c9c8e7f07d42f38c9d0bce07d439f87750eee0e943b4473f83ea023c00e800d0e7e054c06a91ef01d61d1a3bbc41b23ad1dc622b875a8ed7025c3b1c01f03291d6e03780690a2e0e3a39fc5e703ea025c04791e30bae112c15e815305d90ab68ba847483af10648eb41d583ea476c037872903aa0ab40eb87630fae1cfc74387d123d215dc2de80eb07561c1435a842f01d601b403587dd037604f477f473fa3fe1f4c075806d00d63d240dd87dc83af476c0fa872903aa0ab43ad873f03ae144c8ff87b70aee16f42e1865d2396462a0ebc577012e01a4036801f00d603ac11e85bd1e92391478081d70b8619c414b8253032a3d1239fd1ff0eea1dc439f81f500de01b428b876b0f5e1dda39fc44d0ec21cfc11e85830aee16f42e186af0cba1bd464f824921a2166c0bc80c90806136c1eb856f09511d6e39481d503ea0ab43ad87510376143c11e8069003a00340368cd71cda040406a8eda8e870abc80042ad8f421f5c15687a100de01b43a184570896205441588330f5f06ec1b18ffa8abf157c35483c28e870a7c396c069003a003403580d902510ab611e87a1053e01a40358455025203243dd918b0ca6457c41981bb052a0abc41c41d58e520ab40ea872d0e451cfe28787768e5b) (q (ReplayFast.packedGroup 6 0xc941e586651b0e05241a1804b09460e1c2ec843b05ba48e431787d5826a3592004c01b0016455c02583431ace0e2402780091b610e160a48111023219940648385222248a23c8c2e51e7111de0649110870f006c04e864901220dc4251843d24aa17621c2c07106860cf404e804b0036002c192923d0faa19241c287fb070e1e4423b813d1b791e461c2848708c248e43c84387803602743248091009611fc23c838705ba05440878135027a36b23fdc33d084a16a42d39235241617623eac33d247a006c005832501221f548498457084a054c2d492348fab006c0058325247a0e3a004c0b1013a026c0258db9246a0bdc2528daf006a0574004868d22820cbc8928dc08f7310dc07b4793820603f472641118592052419f81108f2303240258da302421c82088c04b1b760cf4025811124ae046406481351b56496c3c841118cca012c3ea813b0122055c0a0804f1bc2321409a83a5246236ac3fd883502223b1c3dc87931bea067c82c47d580960b4c09d8e0c8f3315cc14147918f22437c91e47918096321482485d88ccb012c164804d1b3204f433282c9009605241a08799009e01347028479074a48c441a881f0faa09e41518790903f48c441a804b009a36640278dd904a61e4692e88368ccb0b24025804d1b3204bc6da46338036002c1c58f9e85930d0c0a4c81f00a218cc0a4834d20650526319804d00a23c7c0a48665059211e409e9030859318cc0288149009a3c7c33284db0806013c7e89231074a20d43c882c90546094c13c87d4859301448038141204a0b5c3fd82c9194b0ac42cf4791903e014431983a5009e36247e84665903e014433286338292207c02887911c2a3dec70a833d0292046440f802d00a2012c640809100163ca40588ca51cb23f8c0d291590c0a185c31984a51f62057468182511d060e2c1c6817d039a021408e85d905ca3302741c0910036002c043832501f6432272cc0511ded32960288ef7005a01447f181a522b2181431984a51f6232941a58e8288fb0244005815102a60214043847d071a207270ac81f02921e44028804d1c2a3e5478d813b20223ce423c813d203538560268051009e3c5c70a813b1fb938560268051009e3c5c1698f3908f204f47f24cd984420b2a3c8c2e120a918be0488f3902a211f423f81f3823a17620a4c81f0232014402781491ede3d943178f6919b2492c0f98e1503de3d7c0d080910016021c028804b190235d43c88451073e1e4a70ad24b03e601440258c81071635d266cc051009a3c2c058804f1eca00b419e801b0016396470a8f130c2201d403b81cd06f633647af917d0c0a185c06683bf06493c4e028804f1eca00b48b1805522fa06a47af84a51ef93856028801701f603c4724462f903e0524028804f1f2a3d920a4c119103e00b4028804f009a3854842812f1e2e3c6c1a683a522b2069479586050c1218cc3178149009a01440278f17094a3c4c0ae822102f943261df80cca10b01440269085025e3c7a842d085067a01440258c810036002c8648ec6a10b1c8470ac01701f604640788e149f3f0f441924f0588920e3a70ac0fd00a201340978f049c270e943b94da9802e04540784d9d83423e7a66cc00b19b1207e0258051009a367408c8dff103e4962413c10300ed207e40f8f39009601440268d9d05a604ec705481f80a2012c40f8e13009a367423c813d1c29207e19e80910036002c201881f077e101419288271b52421422781529b53012c028804d0806005c93187491b5249441ff5085a47a012c0288c8124be17641729085209311ec8bf4827867a207c1df801b001601440258325247a1024202804d1b3a115c90d9049104d486e0258051248e36da824c40300960144640810f0bb24124028804b1c2a11ec90d8834903f032440f9260a4c7012c0288db701fa1c82930c04b00a201346ce9239104f04d46d4481f88060144026911307fe1184918881f0816209a92dc01724b5497e0258051009a367400b81351b52496e08780f0a4af006c005844d24ad491e0258051009a04bc6ce461980621862907c051009e164426a51158b221002553c1d900f1046688a801700162a9c08c4ec7a48e35d682a8cf985c633e208cc1191d8e0d0c025804d027a35d2763d20f1d8d495616e810f02a1483e90791148bfb17f42cf52258cba093a88ac119209311648bf50198b3643941244d87813a026c00d8649222a017a3ccc05124aa19961a18798823304641a18d872452489408c866500a23bdc074833d24b519962f486650686014482a8f7b86964062332c3430cca3f8a3ccc34b205d19960d28f2900a21e6409786648f330d3c09d85e50f3a49743cc4f2980a201341a58f288ccb412423d8f7a823348949148d87067a0144026804b22fe199438481191b3a385c92d847b24b304bc6db411980a2012c384917f0cca0cf419f8e1b24b20464025804d1b3e11ec6ddc12f1b75497638986f6a4b7496408cc48b2486005c005811901a5496600d800b07aa495e2278324a4ab01440258dff067e380a929c19f0e49494623080f68ccb01440268664a49f3a64906524d8a16428a8d6d1ad18f9492e04d8091045d48fe0328c82a44b361c9129228a427484c8c5523d8036002c28b8324a41f0f4c90752258822483a3d2c2a10f49412e2aa82489fc7014402792251fc5) (ReplayFast.packedGroup 6 0x49c293ac5b90bed36c62bb8db0a4e715dc6ac527183221362784c5771e1139660a38e588d8b1b148684db1a24a17dc2aa8db0a4df44942c089c8985b15fc2c08c2ca4db051c3d652398af61aba0fbc2a903ed441691c910524c91d660658758a4c31974930526b832a1352934c71724c9499e2c09124a4cb14942c285dca1030eac88c46ed84721bb48405263a18e49862aa8246a4bf051c79c525b814a0212901d20307911ace35986f2a17712a419090baa4b316dc2bf9124a4af164c13f5255876a1f428f9c59523e544662bc9118a193432482d525388321202928c591066a0fda925c147114d491e2039124a48708e4123523d8a2a01cc6c35225a44a170a91cc48f0a4a140a91bc50f0a1a294a91ac0730e161a641c15233880e48a60658f5ea43700243e7520b8082021a8acc23922b147e60a38cc8a3cf086c0fd51a3880e3d7e40a8f5ea3030ed48854f3985523ce28bec55d078d43968728598a2b305e41234ea39d463aec07f8e3ca2af039c836514f8cb6197435485c30aae0f1a8a0cd8f078d44962bd8d58a2370c141c88372a19b00f41af50c9847248da84cc491210b16442ba505985c2422434d4c0d981a0ffa82ac55321b1412e0a388609aa74334219466b8cd615fc6a95049853a44f281bcd170909406e00488128fef00243fb5011855236ea7fac5770af61f0a7f2c023004a072c04f86469ca7394c36c4fe382820b127eec5e50bb13ec61db802895c32b848684f9f8b0e0aa42ef4f958b2213627c4c5b9091e16043768f289ef716f47b7c57b23cd3c5e8c590e50ded05d60ba81670951355657d8f1716011f2e2bf84071aaa1f2a7b4c4dd1e3636d66da87189ecb101c2048c049ec313a42cc4f5fa1a2364637a86550d4a364279ec55d07893ce632b920c9e5716dc6d54f298dea166a78bcf1716093c9635785f70dea431c825859a9e3f13c42488f129b2f365c1e24f1b8b0a47e278bc7d715f93c4e2c584ce9e17148c6224f01a18e093a77bc0cb10c91f2e1d587ca8c6b0ee42ba46338c6618d2777c0bd08013b6e1dc80e322153b1e06588529d0715bc07180c69d03483472ed1550595396616582b10b35006600c809b039539361148202858f33441634e158a3e311a709c5430595370638990d08df3148437c4dbd8d52142c3854dbba0c6416a6dccee91de6176c7774db5a3261bda6d9c66b1b63431c1244daf8aee15e45814dad8a46468a6d5c6af0dea1bda6d4c0cb10b936862db86af0dea1f4a3d9c0090f65367e2db8d9d8afe39ba6ccc20504651d9e00487669b2f48041274d95828e04126c9c0cb028e3ad26c8c3c51b1f15741244d898b7a3c926c3c57901963fd26bac5b70afe35626b3d11b0b3d2c662db85b91631359620388ac998711446614d638b0e453a699c0a900cd2a9e7b08eda806700cc55347d78a421f5a38ec50b0e39288610491a0908700ac421470d8aee1c320b7c16f1441209e01888268f7f142c3df4d2f85521bc2370c0e90dc1340e00b90f9009a012c6388135159d075e2f281d6998312d42fa4c9ba326166a407c14f101d31de0b2819498eb107c2d74c0d8fa226da605c2070335288612f8198906f05940cc48358ae2135240fc57304fd1fee16991808beb34cc2fa47d5854a051c75747a5a06e40f42808ffe8f27144c54a47919d023d5a3b9c7931cba3cf2384c44d07ad1ba63748c0d0a3e303a374c5230a42302a332c5930922133a328c4dd09d62882319c6330e1118d631986e91c3518ce1a18ef6831b00ac0c6462f814634ba30fc3af087914a624c80288a4f12fc78044d782da326a23ecf89034a367223cc39309ad0e1e05e91028593164426741498a4e027c294411d82a620740a841198e92101c9198752803712d40c54009803600240a48343009a012c19f8d9e80370134025800918e219940a4833d0592047400d83431b221e446d083872131006e0a483430282047416480090232032419e804d0096006c00584791ac6040c23e83251c260f44095447d82320024026804b08f2358c0818141023a0b240648e1308ae04aa23cc04b0012013463a8c770592100c638866502920cf431983411b420e942d48ec7106a365c2cf86f50a861aba08ec2c924160134025800902920d0c6c8804b0012013433281191b420e942528d9308f2365c23e8d631b5204746c782a101fa1dca23ec3a50232040c0ec87a51c2511e62eb85d5009a012c6388d74823b0244026804b001636a40428d8f023a04b46c842c980120b24026804b1b4211e42528d9288f30134004804b05920cf43328c7124ae3b1c6cb804f24a636521e5c10d010d0e1e1e89242870b0eac1e141118bba41848684009825e05241a08343067a044408c866500960e14004838718e648d46b385a90c663b1c2128db3063e012c0278db10122002c04484a5039a36bc01a815d033e05f43188635225a19440c4822504a20afc14543878122012c00d800b1b0e054c9058791070e0c941e885d9094614640448d72870f361c087c4570c3d00261c2814906820d0c19e81110cca046402592570012361c23f8387021e35cc23e838d029e18ba087c4a31b0e024402585d905ba0544317810f0fa90e1e088847908fe199419e925702920d041a1804b07960e1c6b943cb9b0e0244005847d0112053c28c862e870f044419e801b0016))))) (q (q (q (ReplayFast.packedGroup 6 0x4dbc0ac4ffd8ba204aa3a3cff30e8e3e4a73ecffd2016074473e4f97811e4aaa73bc06f272d39c62df93a09cc339847fb8e7703a63e82730ce61039e07647384e619cc207447cb4a5985520a9c52c51ad854e0a5a63ccc7f00be46b463c53a5811e025c11553a3854a2b0a9d0ce0f10494d060779340a73f08140e34825876a20929cec5e10bb14e6e0e0843e98fb0a8c386464fa1ee193c0e88c7ca73305a49744d49804635222f0c5e1024d4e5e17f802897032e045c28409173d2e062038b809b4315dc6d05395880e23229c9c20f039546b687b91aca72314040de538f8e1e0ff29c6c64900bd0c2e18583708caf195c1234daf8af636ba9c5d21d22fd4e261098196a70f44cc96783f6a70b0e5c19d53838b0e43ca9c0cbbf054a2daa9bfc2a705894df695a9155193d429622583bd01de42949a6d2cf08814296225934d087a0dcc07790a4a6e7164c7078574a6af4d5c9b95189854e2c7a7e4c02d00ad27fe4fe8a11054a286a4f9c9ff231227ca7dbcfc91b923edc7c241b382f606ca5c0c40b17014dee0bd8c9ea6df024c15c535da0163eac0e78ffca68709841fe518f86820d346ff4fdf8b2a18d253cca7d080e29e26acc577255a3562707c23f1c1d2a5e027809b26852a0e5418aa3080a2a5a1f4c3e907ba15d2160cf5305823ff48c790269f1315dc7c44fc9a6de4d72707c241005137de80b8e0f034a3f7a6f1cdf71f9206c46f14df7834e06a46fb49ff85520abc4ff5379842a065a830c57f20c104462bf8110a6ef15e464f850d21454dd6148869aa6e72dec1578b38a6e303bc220536f8356067c6ec536d9c0e4dae80681a51fb14da63d793618b2a0ee41208574a57711541d88029019e0f5a608cc1126c24aea9b3c08303b54d962ca857304f536262bd8d88a6c7101c5904bc197822f145ec840517c92f065e08409080e2f0a608cc111896101463153618812101c60442c1a04e402c1608f70a6bf0a9446a535d9f7e3edc6f7535b808e03629accb71055e2cc29abc2a9054e2caa9aacbe108b62f929a9c4511fb94d4605c80bb0ae94d3e278858b09a94cfe99f8fbf035237ba9a6c44b08754d2e11d823916494d267c086f6a68f15d405f83fca68b0a9c6d65343809a0ae413c5341877a10f299fc1a70362376299ec5111cdd2fc61d283a317e14cee11186e69b6b36d492053399116102444353379216102447853358b221342999c0e507f943361af90cd21114cc60ec818ca65f1164697532d8b261342995c5b70b723122994c2a905854c9e29091850fa54c9614385aca647116424052dda5ba1c128e5d1cb0bbd4c8622a83d6a0cb0eb498f46bb8d764192934c6af24d14c7e11c9125263b100c98683d695130c5c54452a58b724a9298dc5910aea14a624b8528a63315742174dc18afe370298bc41321bd4c562908504a62715c416453118d6a465a376c5830dd94c3e96e8652a5a71484969530d8192434a985c0e702494c2620a90dea60f13d430353058af20ab2981c553085d3cf62fb90d30d4e3cf22d8c41b0b614c06357867719b14bfe2bd89e10aaa434a97ec58513c14bee97b82c48cf719ec16152f9815204aa97bd15504914bd624785890a3e4bce0c384b6a5e31aec28141fd80a207f2977c3fb07fa0e5c23452ed824a049c01f80d8a5d7085473652e98092060a830d0d120c2177a33dc5fb0cf5394e2c08e530f7d4b9e27589f49aeb15dc6ba477789ee1dda972c39306e94b8e10f8546a5c3148494652df84421b9a96ec6b5085d4b6e2dd85b918394b661d28bf4a5af4b2c96ac04302514b4e28f8c5e94df29bc11189daa5a31abc38b85e2a59f0e4c1b952cd8b721aba91bc52104424a3257dc49115f5429e1648d55842a0652580c33506bd2bee19a82c895eb160c8538384950f2a1c28a850d15292a1e609850f150d295691b8af514a92bbe5778afb16020d8c6aa52cb824a04a40528088a5930eac83252c78022009c19252c587da15d262cc5b918b13d667ac865d048e15642aa8d58a3cb0eac8f24d5b9ab6166a961c5bb0b7230da960d0b907ed4afe2c385dea57b13ac26e8a40a577310c2058bfe8f27142c3c952b9843e077295bc2390b06095a5e0cbc117a54ad610e82c29783102c5e052b3923e23cc202890ca5634ac4203840b11d54ac64768409120d4abe034806f071d1ce60048738a55b15fc2c1858116cd2b9e1d183a515cd41062bb86ae95e7123c28f850495d32bcc1d08ae893cf13a427589e69acf15dc6b34af58a2a2bd2684c08f02b234227bbc46d08e63dda7bacf7508e24102955c159024d434e2bd90d2a553049409480a502b14a9e2dd85b918ad3d6637f8f58a54b1c1435a9064a5470c7c950c2ff06e54a7e2bf9214a53b148492047d786c61f5a94dd29b0a1a143c548529b9556145461852838a164a0a94cc4e90b3d2a76285851315394a5e27885b0951b142c54652958a262982949cc2907423022948d1e90bbd4a3e0bd8246a51b461437b528b9f3e0aa48f45057a0ae1efa2a8c5210a0615442ef52898196365262cc5b70b763162943c17b248544962c19124a10316ec84052858d5e19dc16552838a262aaa449c51311254a0617f8376951b14442898a8ca4ff15fc2c18b689b6336c42a78559242949f601f8084a4f7051c23a52798806444a93bc593093215d2938c56f0aca) (ReplayFast.packedGroup 6 0x368c3ae419d8e6247d40ce47df9c923a423edcd71096235aa0cec19d012e0af20eac06900da35b40ea8d69039e35ba0eac1d103a6371a0cec06b03aa37a40ce87df100a476c3f982a51b4e04d46cd419d9bd2075426d87db106606743ff4833812e007c248858b24d51f6e6f48ddf0fb6067604b80990a62007c0ce883328bd1f6e04b80990a6221043ed883d0a420aa47084ddf8132025c2968f1e906712c46ef482d854e01b41109001202a20cc22d882c83ab01a403681d50a320a740ff44d3811e005404c80970ec614b426948358ace20d2a31c06900da38ac71381cf1c59518604c806f00d6163434a85ab0b9e4e6a6f4c08f001a42226efc097013214bc04b801f033a01bc6ef806d1bd2379c256883c9bd337542808de69b8b0eb420883fc9adb35b46e281d91bd1517e70c84af1bb942ee28b90baa7cf14849f3545d8b721434357545b8402080c886c0192219351e01283bb01e2351aa2cc5bf1755515e1009455814e021aa29c5b90a1649ca8e5c2a723964dfaa28c2a727e64dfaa27c91f289b0e8c480544b9132512645c80cb109d511e07d8d36a88b02c407054438b063a649214c5398a64ff2a20c14f090941f683e93fc9a6f4ff41bf8d36a0c7160c831543f880e246aa1ec59305054fb611d81bb05354bce2c492f2a78f3f6479082532051356e247851f09ba356a97bd0d50365479e0dc91e6a3d716f4839430985420c227f4c04721bd3f2e2dd85f69f1b14642544e69a78e00a26f2c39b25ed3746157858309ca37448f586f69ba3061c9f645a7a2ca06fa16ac2d51bca374216ac2d5034a06847d142d59f1a06ac7e541bd9fd23f0c0de8e68844b169c16a405580aa06ac112543b8b7e111c2ec5439888a114407b53c38ba6175c0ff4037806e4f0aa1bd38d05fe017a981d0df22d7011c85b4af5880e2bd287fc0472221413e157823d0529411e2c18dcaa08b0e6c8b94feb8af215ec4514e459fd650dc7224fed816e02ec21e4feb82063912720c10301fa39025f4d02509623f3a59acbe916ee0abc59a471b82ca09cc8b545518422072a2a5c5b90a161c6c36a85030aa2152c87f471b8e361bbc2a485de8bbb116c82f86b5260617727f0c5790d5d3ac67538feb208a12d48274ea79d4e3f842568fec9d4f12c425790469d233a447194e559caa38a274dce371d3e03fc75a4e919d6203fc74d4e559d2203fc7534e459caa03f4722543782023cd23b1c763014139ae0d28e6a80ab00bc02a543583620172a19c02f00ad50c628c881ca85f008c0e4542d853e049aa15c393086e0dd2a14c3431df145ee02380d2844b45ec112405583560152a13d11f159d50960158056a84701cc44a5421880649caa0fc23d052d4bfe2db92fea83b012418a80289eef17942454f759eee3dd28cfc491233d506e0b6820d0329506663b9417807650560499088807300e406c5413815205628f4cdad044647a2a08c8e71242051c432540f841646ec83d4cef867e33baa06c441087a502e17f92cea81308540cd446388c61202376c57b0dd9501e20190c8a7bf17949ef45b18b1a16c2a02c497066e1352186c56f087a110418692ce84b7095c09d825a86e30e4c1b853e98ae6159c1fd536b911e101c44550778a46137483b52c1a2760a8c9f4528d8da21c6a8a8c3b907f93cae2bb8f2a98fb148463e82ef04364a32867c23d1aae0a94312915f052d42d684e92c09e6f012473b4a2b8e2e42d234ac5e5084616aa340d0cf085d192e029933f26d5183625a84af20650da62858511145507ce2c38f370de106fe08f81f2837b14041bf81bf03a2000c0008367037a192c34a41bf86fe0744280915100f218343228681037e03ac1b4540382e20662a00c06d00d207e43c053ff898a34029fec2f706514fee05e87b8a7e74fcc33b461f888e187a94fc23b253d4fe686b918aa7ef163440153f5854a4fba9f9c63727dd1fbe2de85b90fdd4fc6065920ca7df08ec14b53ed847a095a7fac0e70e051b1620386c48e9f16343a985910e9a16347fa84dd0eae3cac285874ea7d7104c90f534f89220144027934ea7d3086c17553e789d6087c289928ca7cb46fc0e553df8b1a4f7a407c5e9101d20fe222883ea683112c9a053b18a324ec29f1c5b7275146762bb919c9e9304b47a4411b853e046a72ece5d23154f86114822701414f7e20c85aaa7bb42fc9ad53db8196462a9ecc04706494f5e87486298c52462a831d0630b354bde10591a09ecb4bdc9bf4bfd9eca2ff42058c3e8fa7142c2888c2e8e271c4c3e953d58406080411381caa7a7116c3784e4d80f639329e8c03d15593e5e03580691f2d4f3e035806f08814f360718df8a797038c1fe938507f54f26071827ea78f383c7ef53c58ae6441a3f4c29308521fa29e1c0a301114f06254849306491d2e3a5840b0e754efe6a2805ea77b15c42b1827ca703112c9c04d31853e053c69853bb87560f1a9dcc45909094ede15388b0a76b164c26a43b3875e0ecc87a53b386ee017a9d8c49502fe12a20bac17503954ebe0958127016e45da9d6c24121e94e068f190a5005133169c08bee96e7165466245078376141a0eec1bb03b920fe230906c8a0b06ec9bd883f0a09193e63f864f16e54eae11d91aca6fb05ec9be53a98b7a16e45de53a78b7616f45d753a18aaa43629cbc1b919cd18d62c88634a557)) (q (ReplayFast.packedGroup 6 0x4dc71180bd02623894170815908c243d26f4c1a500b1377e7168e3b0a7638f265ecd9b197a38926e3c12f1c41369e6e38e309b3737a46ef8e3a8c73388409e8e39026a388c255813b1c62082471682171c7a164404f809b012e325c1fe83371b3638d428086391c4e428401480c30986369a4eac4ab1c6e00f40248d611c4e0d2ca198603225a2754715820d1c52068478c49d59c4e12ac0dc8e571c52081c71681f9039e06ac4ea4e659c4209cc7184e5782be06840c54e51815a393e0978e249ae304f409c8d711c41392e2c9826d099215d2724c04b01560282722ccc722b538660258d211c5a04c4099812d1c6238e470c8e229c870f8c71b4e1980d614f471e8d2319d1384601e833d155937b629e8e2c9bd302a468f4ddf9bbe378e2a28e2c9bbf38bc6ef820b015241fa6efc5391c79375e1a1833f1ac2323471b4dd584d238ba6e3c2631c5d370e1aa80669b4f14ec71d4da3834a0d0c6604639833e073c31c4d9b886e42e265ec12f1979363671083f31c7135ce1c38e2e997b0fcc71047fb9c5e35cc71280e5017a1fec7118e2d026e38c41698cbd1b0b14f471e4d73825a35c66968e228ff734b4711812d026e389471880ad0ff535be0988e30897b43749f744b9897a12e2293c3530a4d2eee95a9155251d2d9e95892b2966b102c4834a7590b22174203886294db2cd45dd82a516cd299659a82a9054e2c9a52dc3e507b615d252cca5914b629941578a7494b3296453182a514d935b63ed935f11cd35ae44288d9113a214c91e88da8fb71f6c4604cc5a6ae33126b4d3571ad20a9c3cf82a926c535a69ac840716672ccc1578b749a83101c56e840701962632553cbd91326032c5714845a6d62252420c7c1121d20f67079106906316541fd482d9116212c06588809033391475642c19cc20b02408c0130675203602380da900b21a443980cb1091068e0d18fad1fb2068470341a3900a06a40d18dc8900b3e140d78dd88fd31fa44028d6f034e35aa402c1a9036239923f4ce791cd635ca3efd33f26d91f6e9db88b28f8b2a9c8578dbe8f833bdc45747b7834606a46e9479f854e0aa4592479b90ee21b40a38848804311a401080a08ebb3f343ae8d8b034a3b5a3cac0c301e11d763ca81a71af90b5616a879f0eba1e6c16a879f0eba371a3dac2a923111e9e5ac8ba7054a2f6a3d1c58d082a16aa3cfc2d5035a06bc0d18dd68f37069c6e1478d8156019a3b9c0cb22fa434a3b0c2a723d51ca628692a48e4f051c87445db875a421221fc0cb21a50de63db87610f6a1f041b18378883b1dcc74d437980de01a40358379083a3cec0818e4a883b01bc034806b06f23a7200ac01509d61c9a0fac5772509070620e8708802b00543aa40d586c61434978842c804316fc04c806f00d64e6a00ac01500420074006801f03ea3c3c18d809709b600540068021003e00740fa8f0f0132106c30385e70b8a518421f87290572023c0ab806f0a5e01ac2e781c10b62035472b878d0f3650441438727032e201484487951bc636342ed8d828e53179c3c441f5887e023c394800d03ea136c0ac806900d6048400e87892136105406c47898b9e17447cb47298b1610fc26d872923fe10541d685ab25de173c9814729801a007406a81f5011e10fc2c5809700d201b400f84db1cae1e343c485ad0b9a174411987db0e511e260fa808f012e08cc3c4479b80de01ac7578eb71d1a1fa4759478983ea0a1c21f800d003a035472b878d0f12023c0318b89002a007c03584db0e52060c90885d121360f9c1ed83df23e609746a04795835206c4766472980d201b40fc87290f02518a3c6c08f02ae390c39141f589b648b40fa876a8f130cd400a478183a60744760443f89b64f7c21f44d38a3641c221fc7a3002a0cd440884ed0f350d1e2899186833b08ec7b24015833a025c04784d30f2a0d1c00a82332421005639380150f2a023c04b822b035e06c4006801f00d6060c21f8f9b1e8609a409a8f10868f1c9c0d781b1002a163c3ca8097011e0034036801f00d6136c2e885ad0e6a0d1c1158183087e3d0c7c8826305263e721a3c5d10542023c0a883468ec744c4747464b9c9e3cbc0808ea4868f1c8c006801d01a6136c034806b0fbe0d1c303873a802b1e541438014887f025c047800d003e08ac0c1875c802b005404c808f012e1d8c3ca84db057648ac26d80e90132025c047806f00d201b403585cd0b9e17442f2852d038208cc21f81ff0c96023c04b82330f1a1e7c3c4882d0f011e5626d922d03ea1dac398475d835206c40d78f8289a71fcc3cd88450b7206740d7850b0f061f12229c097057107562de8147250906f68a293fc833b134c00f8097032e20f40ce809909b614ac3d1858f1bd2075434a81bd0f2a13b440641d589b637a49168099012e14ac00f8197011e01a400e800d00da20643ad93c308ae114c0ab818301b607543ae87a69033007c04b8197037a20c41d18818837b06f44208de6837b01b46b4806f1d4e01a403584af095a06f47a34d699ad212bc2568fba9ad3400c2588fbc908312c470c483d89a620140ce483382023942402c097011e136c119922d0f45134e0ce84db09a619923edc1ff0305134e04c80970a59067626d84d303391d76034806d00d61f6c40284b11bda37343ae8d84900b01a4036806b1baa370c6be875d83a6) (ReplayFast.packedGroup 6 0x4c43894eb397b6032c4ca41df80e641ac0ef4ea7875e1044230883f1a320bfc752cd2507f13a7605681589d230ff405a9332896f148c6d6928d096d3a3e27092f49d1b011c1e990bf01b1092e11d824a9cf309f413f82131b351aee1b186bb0a0539ce20a90e29ccb15e484f417182e24de2731c5831caf15dc8cc4e518af616dc357871124b219dc23782c48c0315fc11d8c9f1c7a195c329846f0c01393e11d85b70bae4c72724c67f26fd390e0f987170c6e390a722c587047215ec2db86af0b86198433890f31c8704d48d64e3d9f02425271dc40b212938e61908e7089831304a044e3790621f4407191909c6b439c38b8e338c6e1adc98c82969c6301c40e887469c5f024c0a84e2d8046009c85d92c69c57217c714c909019622a25e3c2a5055e2f1a713c127007e0492712c045008204a2711c08f02ad38860dd8af29c3302ec7d84e1181ba47826f6d0bd21d137a605b80f69bcf00fc0434de5a71a15d26f1d35716d5377e01d8aac9baf16f49394dd58a223caa6e3c57b20e51ede3db8ff11f6a068470f47b78f6e379c0d78f8e9b474f3468d4d8d8aa6153c84f4d858542049224bc497066e133a6b9c25f03222aa4a1b8fdf1c8935c62bf89188cf719ec2a34aa3804a004c0694a8f95460e8c5474d6f86ae13148994d61a87e2422686c06f072602820c4c1891cf2398c0e78e7299bf17342ea82ea99b723dc47d840712011ea682287a8997b013c0704ca181963f141e44c978a2a48d2579c50b15e5275686b86f08ff7428c94347db8376413a31fc51b26cd18e62b8856304f518863a7938a8beb085c050452787124a0225fc7db1ada0aa415788c2869f0a7c177418983123fe40e98fa2831307640e88f9882c7173c7fe400787124712000c163000e38840008e4f05a638ba000c16326de00020b1c007194103860b28e44815f106c14840078ff6000400380ad1c4a3a446b74007800e38cc71685450a7a38ec71e84bf0a4d001e070860322423844716834f1c5235c46b081a5225a02bc19480070c420622070c0af01ca35c46b08e2d069e38a40008091011e02bc64b82510b2a038471c83ed07c638dc1a294331c4e058c8508e4481c335c46b081a5026638946eb805b01c2000c686863e869f02bc6ea80e4800300047198dc7000238cc0288d711ac2377c66d8e29034a0d3c71891711c5617d42559143225a180c31c83e719be38da31cccdb1c5200047198051069e38c48b88e2b0bea0cd47108135027a388c71c806b07d60f7c05089d50c7117d61a78e311bbe17d4710813d197a38e22fac0011c660fcc6b9434f800238cc09d813f1b19058e05780e504c238ba000c3271bbe336c7148d711ac206946d18001068638f42fa84ab02c638ac036821101420134710813b1b0a38c20b1ccdb1c5235c46b08ddf034a0d0c2fa84ab1b4638f4193800102c60d3a6c2c13d19d638e20b1ccdb1c52058c6b88d610686377c66d8e29034a36140c4863f225a180c6f480031a19361609d8de499b7377c66d82151b09336e6ef821b19b6378c71d4cdb9bbe336c2608d8499b7377c10d8ded19b620ba6efcddf1c59379612887fb1c41377e6ef82331c5e082472b4ddf9c5e0b4472b405b8686016a6e3c3971ae735cc71c41fd841607f26cdc171032d35c66b88e3b1b36369e01e90889b3702ac6f14d719b3638647124ca7872a082c724468b807a329a000ce331c5214f471e8395073638d471c8e11015e04cc09e8e251c42366c6b093fd0d161a34884860b0c42000266dce3d073638e46b8813d027e3992650ce8f1c41188612880e48a4f35cc71c83f30a4e32f47184527827638821a7ccdb1c61094e17e8526815f02bc3108e24815f02bc719834f1c52375c1298e3d1d1a38e46508d9b1ac217d42558e431c4204ec6758e309943094c71e834f1c523a3471c8017003a18847128d9b1bca35840d28e2c8c43390c6e342539c86388472786210a7a38b472182531c4118867218e210c4238f409d8e31041237b2310ce431c42085c747434f869e390c71082131d1d0d3e7218e210046065409d8da6856b11ac1d34253827638c471782d12369062e06180c5099902be7288d610c4212ac05782511c8638840128017003a325c6508e2904a638c4717813d025e04d471c8e251c460e5c16980c3018a0ad45108e2b1c5a058c0d2818b225a180c02e833d09860f7c1a78e3a9943188405782510046132c2628ca11bbd39463108335001e2ab2310c6211c86388400b801d1d1a38e4097813b1c4a38c45108e2d197b14f46758e3c8c43390c3108e20815f390c71080af0c430e5c09e8e38815f3a3471c8cbd1ac239447468e3907be38dc0578621215244241a586091d3a03847144e8d9c863a3274ed43527fe38ea728ce511c590006000805881c306946f4800180020622057ce431c4202bc0704e519c86388472882091d1f04ec7184e519c86388400b801d1ca202821a7c34f1c6d390e747809f012602f47118017003a04e409681371c7238947188ce91b3628841098e3d1ac238b471481a507e638cc66083451c853a6e21386469d1f3a3c71880e305793a461328e2e9d1f02f409b8e22899b132426685749c230d0c7088d609ae704f409c813f1c42388c6b98e309d1b04f47104e6b847e49c493b4e579c6204fc0988e391c4a02b4718813b1c42))) (q (q (ReplayFast.packedGroup 6 0x1e544128d250b2a0a7415c821304fe0ed421d910b07220c144188491015e0cea06fc0df08060444150829d04aa25845988475054a0a9c4b987a701963d7c6f1841901ae0554a0882871d5911d62eb85d108ea05046dc8461090d3a266218147136536e623a829d0542504423a8b3112c20a74150811101be09541da85d71b72051c74493ef01ce10f422c8e43109d3a261508961109e18dc33b86710e3e3e447cf4db9917a04cc7214475853a0a8408880df04aa2cc411d896108060ed42eb82c50cee19f432a86370d8e09249f780e7107e10f422c84751b72032c4e28e4312d536e66218e4316a12cc6598889897db3d9484a4b31853a0a8408880df04aa100c5f68b31115d2fb606f8bed083222b25f6c2a1053a055445382a1109a037c4b08147053a0a840888255054a0adc1438f6c92c30a744b0889c9663161c15785d71b82434422c86f520da18dc7fa4961853a0a8408880df04aa100c1da85d712c20a7459888b2967313c49924b31853a0a8408880df04aa2ce45f6841917de4d5c5984bed8bae2ce483680e70542044414e80df04aa0adc5f68bdb132a3bdca0886298c523c625f6c2a1053a0abc2c387030ce21c7c2ef851d17d936ce06588da97db035c1438bbd1b712ce6150811101ae0a7406f8255056e11841438b39055e3ba45decec711b52ce60aa8bdb1dee456a598c29d02220a845538b390476175c83680e71b66507a4b0cbbd12c248a45984bbd8b06434490986f50de63acc31b905f055e1c0c86186f084ab175c8a18255118522c62d48eb884ab0954458889a93fb260c5d39233177d22c646a81231162233492f885084ab0adc2018419051609545578b21165627560918f5e84ab226c06b823902463a247748255055243cc5df412390a2032c46440df82220a8414e89fd01be27542e885d71fda2ef42858122977b2de42858bbd1156497c4bf4b798a162eca4eac50b16f1037e4fe829d0bae0a8408885110baa433c5f680df055e2f2456b89872022032c22c89d52315037e18c8111053a175c15082b7219e27f45f682af0ba23fb48ab836d06de08f41da833b01be453a0f9cea50875037e2c683f707fa116406f81f2a2af0a742e8859106323e5c8a7c2891782409a5f6c50b17d9433e15081110bae27f459b85d5054a404422c8e4308c2142c5de4e43854a08f47218d2ea0df142c4e55011876a41b421d80e71a4a1c1c1fd909107fe05e41828391215639761a984a893fb27f459bc50b115527f61508111202217444fe8b2112be48cc5959139074a2c7a4fec29d054204448088b3716b22cec4b980cb028e397411189fc966f0a74837850b166d41be150811120220a9c11d83b50bae433c8a781470196514416280e70cee19d421e863720be11645aa906f0529453e285896ea19f0a9c11d8249033a194c0a3905f22be0a5c14a80e7087a11644b7906f89fa178a808c5d70ba23fb42858b629fdb11842404bbd915631844e58bbd16d2312411c814701960a9497d4f1d9a4a0fea73dc45922ad309e266827e97330a741484619877e491488891430712055415b84bf1dd23db478e8e7b016218623eac58d26060ff21f0caf7134e2e645e78c27229e30ca088c5d705420c7c18a8111222645ec70892cf1fd90446288831f0ba2175c15083f9062a0ed42e584030faa0f8408885750f2a4b3c8f0411188b20c7c24888ff1206240447e852502211f562eb906f0542450c18f83b50faa446c20047d58bae41b4073829d054210440aa83d30806174418f83f90a22165415b88d9116e240c42b8901118e23ec80887d50206433a8ccce4912393a961da8ea520d90fe618d83b50b1a4c243d1841506460c5470890b709e20fe49c283fca3234fe491d518981fa4dfa8c3c2a71b814616200835107f545c65668add24762c4a8add4111d59453e0a3819ca2870f8c692906ca27f1d3c90e51318bae0a847f6917aa06f20fc2309036a187039c8615129826a507a884c5710ace15b42b991bf162e154426850f3a42a2b4a878c0f10881438606180f69a8f0e8460c436f86de351a86ec50b2629077628781dc88c71114231508580464212726c29f1c99432e0d291ae9f3b17a47ce44978b22125a653c06f194d193e894864e88a7179c22940598056016285ec591280941be223906ea15f042c6f443998ac215a40a484d5073216fc85c917300bd288687c80b70b96447c2e48d0300d600949c68a2102560824878455f8af2157a852c29d27a93d662bd8f58a13f15e48a75085801e42922f0c5cb0bc120962df8824a0ff08fc93b5073814a350a838c5770af62c221e5c0a5079541ae02290e0a09f081c8d042cf859e0b642ec504b8422396a40fc565103d400e109819a9c93412c47142c78b7a0b1a365ce490d95400689f927a9ffb065c8e3849509513c7e2c58f1f1ed6492410a8c769b6b14746da4ff989223dac8e884ce9fbf06440bb469589ee1a527e6c5e908a2122a7dec0eb25b93eee8c2859a9f6311448654fa381924c2a2fcc5f91b953e7622894409f33162c7cbc4f10b553e4629b82c29f1f144c2fb4f8381ce20fa7b2c2b126fd3d1e278922c9e87144c95c4f3b8a164c9a797c0cb0791267649984e113393c66065810498d3316c07589cc98cb14842918c6498cf319c28f8c689247148429189229e2316441fe4eb78266) (ReplayFast.packedGroup 6 0x1c143858717218e457c31589a7176a2dec4c08ad125122e924d3c99f054e4e848d6499f954e462c571454d854234940738021053a037c1da83fb0a9a104c4cf83e1130a0f842db8ad112fa2c0a1f0c9cd16362efc62585bd07c1267e1da82a11a4a0fec2a68413053a0554201802101be35d4a08829101ae210475649858af616dc382915f11ca4eac469454d8bae0a8469287ed0a9a0ed42008021053a26141488922930b0a843ca495992b635d44ae49238b96309a3d6c7ad1656378c9f747ad8f5a1c0c9fa8bee8f5b2efc5bd926d13011b1e6ba912516591866152941e8a9b0ed42eb843b05423494200911b06320a74150802105160ed42eb843b06f6037469283fb0c3210921fccce327dd07a615382a512e500861508021020b16341da883f08c2106478e40218ba2175c150802107f2037c14e81e9020a2b144a78ad315962b342db8fe1028e19dc165822313c9041614e82a101be00840f485d10bae0fe44288923174e15ec15085d10bae0fe406f85b70e161b1c2e1862d0cfe0a745b88b9f028e0ed43d68b2101ae05540918ead020a1534073840323c226a421e492383d22144335c57b0cd61dce38586a90ee519ae0658559213e09220f4c5d10bae17540f4454da4f639ec6ca41e987f207a442685bd124619ac2a68fe10cee256457c8aed073e2c4a4acd24b26fd15362de8b0515fa0a9c0a3937f199219dc33a85490a9a18dc82f90d91cf646b2335d30712b22bfc582866b13d125662de85791fc219dc38b8959161a4d145894959828e07549bf822313dd248e56b8add073e44e456a41e987f207a20f8c985080a26320f4c23b0af616f40f4843f124507a642c823b0af616f42e190d3133e19fc7158ef70b0a214c15389e102664dfa010c58d01be0a8414e85d10baa00843d185ab27be100c9f181e903e225644be899f8f0605e48cf497d9fc219dc42688a7115e0dbc44e4959914615ec491cf6f0b8619fc389c8591082236c483836f828e4dfa0f8c8c9113615e40918f3c83d30a842e880210f46037c0c5858d0b56175c8a1840327be1fb422c81e923c20d840f8436d8af60ab20f8c14927c625640f888af0e26243a0f8cfeb01ae248c0f88e2b12123bf47f08d8d145507c678d91050e2e3f8448541e980424f7c2c685d7054217442d59143053a037c0c587ed08b24f8c3d180e727a207a403881f106da227446d8d8710a50db61b6879b10d621fca28886886db05240aa80d706da0aaca08822312463b9a1b6cfeb27c621047159269234d0aae75c8d7903623aaa0f4c4370baa3c12010c29d0542037c0c5858d076a175c2e582ab082a450c20c85a901ae13c43f68149246207a401087950433126c2ba402188b20db406f83b50542175c8f0802106c225620f4c2a10bae0dbc1da93cf0b9638e42b88e7880430a7415081550bae172c15b9403097e391c0f481f100fe0864010495990be2184882886492a7401429e902a855713c415541f3876a07ca155c5d10bae3fb40c5836d06de16341da833b0faa0fdc1fe84591a4a47841b093e30556254c4ac8bdb0e2626524acc57b27c61c142e1905f0cba3c6c5bb8bd527b6263a4a9cae515be441445542aba7c60d8415588ab12b24414576895d160a254c589495995d62c3457f895912a710140a3930485570d846928953055625f45d19105174125f61b0897d0af6390c15392fd23ae2d4c13280d702aa449c723497d935e44144d642aba7c60aac4be857b0e0a170c8af867f275604b49bf497d92fe44144be42ab81960aac97f4953a7c6254c5d3823b1082434a4a9c57b27c61c4c4e5905713911c4e2bd80cb0e16434c354855d04760f145c68405176d0f860658f6e84ab15e42bd89e88317174489c4111942a286c9328a1681bf17440c5913904aa118422c82a10222144414e89a701be336c57b84db0e26254c1f08bc9171e267c0a38b3092a72f2c5258b9287c3136c389923312a5037e4d3818b04aa118422c82a101be16540888511076a175c9e7829d2762368c1f046fd8a16304a1f0ccdb12a60f8461690d10dfa1b1c69388d89b47172c8f98f871adf09043d74d27949649ec5c94a4b9ade461c4b049a78632062a4bac50b149519ae15391e8831719ac12a80df0b2a0ed4150829d0b9617444ba8d250f2a03c41fe8825060e4e140c584bb04fe16ac14849758cd6095423084590542037c0888511076a0a742eb85d123c2269c4ba91d7135316542e592cf22364d0c69349a78bae478415080df04aa1184335913f076a4f3c1b78e39092244cc1908da292eb055406b829116ce254c7a98f7101fa3bb24a9c975130e254c4d48db9134d368e6d18e709b7308ec2bf9187242a2e3c06589749adf2b248c38af8982b2f542928bd695ef269c1f0cc1515ee032c1f04b3197da258661489a92466305a389cad715922be457b82a70e2519ae08884030542142c455886112163284468425581be16541da85d7279e0a842e585d520da10ec692883122160144182825508361fb48f98961233d095612a83b50bae10ec06f82a120da34948858831053a19ac6b7829104f119ae1da85d708760a848368d2522160c1402893cf0b96175433591f3249225860c08e0e8cd70ed42eb843b054241b4692910b07220c142ca91850675133633593aa88eb172c266828284ab037c2eb906d0542)) (q (ReplayFast.packedGroup 6 0x1044572810724522f6a083c41917dd037e14e82a1113a214c46e88db118603ac1d580cb078a1a8c35a845d085d0086150829d01be0084083846105160b1c20185d10bae07d447385b71b5e17dc8638d7508e90b1e2eb85d109010a2e08382c7080617442eb81f5107e039c15080df051615241f08841099a048a2a4c28b058e100c06f8db107c335d4457428b854200842e885d7020e07d41638417107e3494230829d01be0ed41f0828b0b2a442c3f682911a4a1e54491428b81ae0adc14593571dd20db64868863019622b2163c5d10bae3fb408341f5882240dc8884107853a0a8401080df076a175c083857d0b2a0adc0fa836d0cce16dc2a682c70d8e152439f931f12bd1cfe7278d748a9316dc2bb82b70e7e152418d87b48d8f15dc6ba840b0d8e152415482a7155d1b1e18d8950858f199c14e82a101be0084083859503ea0db42bb857d058e35d45628ab108060abc4f0911308b244c2163c5b7076a175c163931f16391536333829d0542037c01081070b2a07d41b6857d0d8e199c14e82a101be0084083859506da16442a646c78bae16dc1da82c7263e2c92333c29d0542037c01081070b2a07d41b6857d0cce2c4c1638bb68ccf041c2ca829d0542175c1da80df004207d41b68d6d0ccd0b1e2de823b058e375a361d3a315a5199e2bb82b70cce25742a48ae48ccf1b0c5be866716751b0e2bb82b70a92260c4b986678b7a4c7a2a4d1f9051634ea1b6c36d139a318c58d8bef177e2dac0a3857b0a910db648f93570b6e0adc1b6866711ca16dc8fc87ac8ccf256c8fc8ae286db0a2c69c41f5820e16542c8857d00420a7415080df06da07d46d786670d862554363875892ab264c3d6c9811c8a25c23acc5b70eb2101c6ac47599ca22622361c5b70bae1abc382867722be1b0c36389e108b241b407387ad27de35642038b708d8f16dc9ab8d691ab11b0e2db86af0cee47e41b793571ad21b1a333c5b71b5e199c36191f926ae35a46ba46c392b6256420389548ccf2b8c6ba840715b10db614e82a101be0084083857d0b2216540fa836d162215365868acd20ee2aea1b6c1070b2a0a7401082a101be15f42c881f50b6e4d2c1b6897b087e2e7a1b6c1070b2a4d2c14e80210542037c2be859103ea16dc1b6843f138626fc4b58dd112710db60838595053a008415080df0afa16440fa8c41187a2d446e88a3083eb07d458989c5176e310c9a585bd087d07d61f08daf03ea16f44fe8ad283eb07d44ca8ae50eb22f6a0fac1f512ba491c4d941f5828e356466484070f4d041e14e82a101be07d4083836c887b06b42cd436d86da21042a6436d95a62c142de897c820f07d42eb83b5020e10f422c8021053a0a8406f836d0cce100ca0889210aee4ea41564667a2260324457854d9ef623522a4c5bd054a33221b6c459139a318c58d8bef177e051c2bd823b0b7a0ab4163c403261a444a0fac10700420a7406f81f5058e23941b683b511a6393c456436d8b6e175c1da843d08b2008414e82a101be0db4153854d0a9215ec86c8b112002256a2a6c5b7123e1abc361927b10c50b1e2db85d7076a10f4010829d0542037c6d785f7218e0b1c23ac99f16f50b1e15080df0042116423a88d31b5e16dc15392d110c636bc0a3853d058d11d66d785b70bee431c6208b11176a4f6c4e143f9a18e267a0fac5b70bae0ed4083843d08b2037c2bb857f0d5e11d414e81f50a9a0fe420388da8a9b07d414e88c301be15340649113080635d22a6c1f5053a227411d85b701be434a23aca2b1b410fe614e88df03eb07d42eb83b5020e10f422c80df11360a9c38841f58bae0ed4083843d08b2037c3888f2b054e07d42758a0883eb0ed42eb8107087a037c22c85770b6e1abc37a87110afe38ec92382a703ea0c6c46441f5854e2312083c29d0542037c1da80e71a4a153422c80dd07f215dc08385b70d5e1b0c38b81f50d9611d492c84031e560ff48898b81066a199c20384dd1761199e26e8ba088eb45c44a7927b0806101c8898aca83eb037c1fc8577053a0a8408385b70a9a116406e86af0e2e11d40fa91711aea100c203911315b111d64c68d750806101c889898883eb041c1fc80df0b6e15fca10829d01be00841508d250a9a03741fc810708b207d42bb85b70d5e1c5c920857f076a0ff488992731782101c19a8c1483eb16dc5ba823b087e35d493c8bd283d348ec33393aa820f23541fc85770542153406e845901ce0a7406f85bd0e0a457c0838be715ca4fbc0f4840328220ab20f4c9950aee1c2c315911317b604c478c410781be0fe42bb82a10b7a1abc361854d01ba11640838b1312ba49ec201840722262c12083c5bd07f215dc150854d08b20a7406f8107080650441568920820f16f406f82a107f21e0c0bc85770e0a457c07393ef054636240dc823b0f2a037469283b507fa444c08389c503d226cc203847524dd041e2bb870b0c560a8421f8e89020e07d4038821b03f10fe6150854d01ba11640738021053a037c1fc89cd18c62c6c5f78bbf028e15ec2de82ad0e16100c31591131e32312a1fcc2a10a9a037422c80e700420a7406f83f88d970a9c2db870513c2457c2aa91ac87f316dc4d3911308060db41fc898515c50fe61fc8b1112b649ec0a386ca87f30a9c2db857b07f10db65da8b7b13022b440a3836c934f16dc6d786af0bee) (q (ReplayFast.packedGroup 6 0x2c24874895a858f150480c41e383c6044406f840300420a842eb85d106061b2c1638711090211644328919121e2544457471185422102163c2a10042037c08881e306061b2c3f1836d058e116415390e70e3e19fc210925d0a821c42163c0df08060b1a3f1c1e302220a8401080df0606100c2eb85d126460a9c3fc82a72316194c32a905f0cee178c210853725fd1b2e2ca8403075a43fc88880c901a602d41fd84590fc61ffc2bd9191122e200443180eb0d952006288831f12011ffe15387f9915a21343d688a48fc722bc20191110192175c2e8918b0cb618ac432891921d20504245430381be100c15085d70b960c0c87f91110ff20074069430380420a842e885d701be100c240845903c60c0c457884110ca24644a8890e86070a842e885d701be100c240845927be078c08884f1054e0c0c39a884910d221e49ed90d71e351cd6153822323d2108471588a90a93485c33b4303921247a443941e391aa226c08882a10ba20c0c2e585d701be100c9ef87350ff215f414e848108ca035c3f181e30916050471788010af616dc2a487ff0e16434c50286a922f92006278852e8fff15ec2db92270a9233423fcd3df0b2a0eb487f9111243e4c0c1fd87d515460d4c2328e0f09851f8e2e880df05420a742eb87e30af616dc2e8830327be037c20182a1053a175c240848b08ca05449b780a5015a07e40bc824f0cba1fe42a485c28ff3165406b8cad15164ffc6e247e38806120424584651c5e14b2181c3030fe61f8c28587f08fc7005479587f48eb3009400980da8a93150c29a8ee68a6315c474143039732165406f840305420a742e58a9706060eb487f91111546034c3f18e0f016a4f344918e78860717442eb829d0542037c2018021223a172c2ea80d70afa3a5c245811d26de04dc77442378b2a1d62088c5cb053a25544af8303046e17442eb82a10042037c20185492222032487f81110492194c32e915f0dfe14c43ff87f913251ffe124865d0dfe196c31586530d6a1bdc4ca8be321d203ac0a0848508b210bc2a990188a632df437b8b7a846f08dc11c823b0ffd0446181895f12aa0a742e58531022208dc11c87ff90522c72088c955222203244af811104911fe65f08bef01d64fbc9ab87e3a6c2034a298c955222203244af918b0223194c82f801509b60c0c2e885cb0bae0a7415080df080625542a4911121fe175418d93b109520c543fb802903da32546ef93610522176c240819908b21f7c08843038922255406f840306060a741508021222243fc2988563243e0eb418d8d1b016a0fec3b2d3851bf114c60358097013200543b287e30ff220243ff88010a6203ac292849b1eb925f628590d292bf0a7415085cb0bae037c20189550a922b8c572895f09d20c6c56a495f9baa0c7c56b4549a22243fc1d6858d0a924f7a4aac0df08062554163462981d6032c3144959a7621eba4aac02105420a7422c88dd11b6214c46183ab01d610bc35c90c727b622724a7c0eb129d254607583ab129f4c3c8c5468181d60eac340941e8f5b03ac71a47919e9e0a4c7fb475987fa4f14109881e878b025c70783c48d47032c5d24667955e257c0658b208a9b2b4c4c180cb174d0f86561897301962d621e2c5951a5220f206fc2a1053a175c2e880df078a43fc88880d3016a02dc1f08f07091638bc15c813b1ead12ee1d685db09763c421f0c29d0542037c1e291110eb238bc87f80d3016a0ae409b81351e450f161e283e101be008415085d70ba2035c2a684650d460134333848b0542447474f804d053a38bc6a582b9026e1e42333c2a1223a035c14e87591c5e352c33382b90f211d662eb85d109151cfe48280cb11491a8e15080df053a175c2e886a326de1b1e0a8848a8d470084150911d01ae0f141f080df053a175c2e585d10baa122c08e80a50f22199c74f81351d15199e2be82a71b6622722bec1231135153606f82c6878b037c2eb85d10902037c2eb85d10916008415088af07c2037c14e85d70b96174446a8e2f0572447423288e702820f1442093d7194230ea1e2c141075a43fc88880d3019242dc05c854d1eae03ac1e28c5b0b1a4f7c3ea84750ae9153688880c904760a949eb8b5f0b2a0a0c6e293ff0f46316c6b8921487c30a841f0884c8a931f54981854887c3037c01082a1053a175c2e585d107c111d625d8d0087c3216c428886510a60f842c693df08ea4c0c1d693090faa43fc2a4c3fb15460d4c06983970172130a23ad3df054e08ec2bd8859051611d40a0937f0cea417c2788dad10bd11d6153848508b211d433b84210446212223ac859075616ec31b86b70d5e0a5421684ff234d0f86429886317da461c0fac1412771037e01082a10832104406f81f507c211d42a4857f21a21bd442d88510c6e08ec15381068a9326ec1b689b10516260223ac5b712b6253c2bf927321a20a9c37f90610cfe14dc21043e183ea037c20c841100420a841f088a5113622b415380eb08ba38d21f0c3e106da032c09184cd01d624121f0c3e1121a4a7c46443e19ebe245c4699207047603ac351915f235907d6208841903ea22bc48780cb1ebe24b21e2c2c50cee19e432a919320e907d6150895d08320a8420880211366216c0fa89d5130107d614581f506d90a2e7e2920683eb3bdc7af410781da0a5a06fc41100420a8414e80df10a6) (ReplayFast.packedGroup 6 0x28d428584130cf2464c2cd85811889104e913850b028e30fa14ac4f309c5051606480df0542175c0a2840321be0a544e2840713650a5606485d70806437c088802105420a9c14a84070c0224dc209845b1355104e153923b24ba1c7c33f81ad08410a562bf8111054e037c15081e30476041c2bb874912d61dd449c82950dee136c27284e3137d0a562de86f50de618dc357905f052a177c27e89c0828b044406f82a1028a27145f6812d09990516150802101be04440a281e3020e0f843be877f12e6104c2cf90d109b616044e484e38b964ec4248936888270a84088802101be05141f085bd0aee1bd437f86af0cfe384c15080df053a50420a2c9b5137a05145f643e188b6461a181c4ef127109269f982c483d316f40ea87830b86362410d81790c5a06e40fc80711aad078e064859701be175c0f1840321be2d9a0f1c2a104921d9c0f481110b7a041c01085cb10b6213c42a81e310b2212482e82598dea1a941c241e38e460eb418a831f0646215c70791f310be078c43042498192041c08885bd03d2032c01082490e72051c14e80df054205542cb85cb04b20c0c24882911ee210941d683150bb60c8c8708f35103203ac034937311750c0e714831f05330e7c47e425997da43ac37f867f073e240c18f871284931ce42e5873b11d622d418a831f075a23a41918e0f23e623bc0f188f083d3044406f80210542244442e80eb099a2482091c50b1acd044601085d70222032409190df082607a42dd88ca83d323142748d670a220c7c46341238246037c56683a3074a2b2418c8ac682470a8408880210246032c4bc85bb126213ac6b3850b12fd078e286926682470a744618111054225dc06f8b9f028e28142758ca5244d044615080c90bae100c86f80df0222048c5654111880e25ec0658acc820f0a8408388510bae0a7415081071186094406480df0afa233486f8147080612fc6dd41078b06037c01082a1053a041c0888d4121a2514c37a86a503c6032c1c28ada83c70a8414e89908223008414e82a1020e16f42c180c903d249cc28881e3022107a62eb829d0aee100c86f81e90dea411c50941e98d5e142c5eb41e38b06434437a863704a2078c25f941e83c703ac46e411193120c7c4c34107847a0a940838dbb025e3bd2083c2a50192037c15085d70806437c0838637283e044409a91dc82230a940838637283e165c07e8a74820f0a9411e85bd0b0615dc33086770dea0964161859b0a82338c89440df80420a8406f81111002316408381e303d203248888daf03ea092420182a50a9a175c2e886af0532050424284590e2247ba14cc583054a0a648e54249819244440fa82490f8226ca124c0c922220924152823d0d96032c33086770dea467451c4249854a100c2eb85d1049225745858b0501d61a04a0f84590c6e121433b8fe284930a94201854d0c6e507c11e85831e9107d6064911106d907a6083811103c60a9411e85d10bae037c201880100420a840f481f50492194c32f915f283e31a40ce812f270507d658d8b0912b603ac381866f0ce218ac38f830303ea34ba0f4c1070222078c01085d10bae037c2018c5910020a842bb828909c607a41f081412646189a1f0c583054a100c242845907c248ea2a6c5d70ba219dc38b82c503ea48ea0f4c2a512ba2c2c075941f0ce218dc2e1867703d1138e2c182a520c6166c0a086f50de6121431b905f08b2507c91d895d01d62c2a1f0c23d0e2e1c6431b866322520962144c2a5047a32ec124865322be44a20f1c1070ba2175c06f8403100204441f0854d0b06078c1448ad30472406418d84e917190a2624084590552439c92e87170caa13a418d920d158d078e088810705420a740f183e10042138c06b82888a9b2efc5688f39241a0504329848520be4cba271c2a90d861e9c5d783ab241a10b632d86a9078d0a2640083e1053a078c15b82891dd10f8608880df1002041c0108c5905420324888854d1b5e0aa42c3842d07c2177c38687170e3e1abc33f854126510f8615483e108b247bc29d925c87c3100c2eb85d1090a0f840a08cc8885b2b44351898087c3100c2eb85d1090a050414cc53320c5041e40081e30222037c01082a1053a041c14c80c92222199a14cc0df0ba2175c20184810222078c14e82a10042037c4008107155e2cac5918b2d18b2175422c8299248210b437a86551b1e0f82216cb2d0afe372c4f843e188b22abc2bd86b70d5e10b427d8b2885331c5c38c86550d4a464c124824f0dee15740bc84db24922c9c1e384e316420c6c58f41e98a820b0a083c3e1054e0a6422c81e9020e46444b88b5d01d61fe49d54107854e07a40649111020d07a655c894d0f5a2b02083c107019618945ab80fd03d1041e11d82a712d225c491d87170c6e041a14cc2a70ba2175c2018c59090a050414c80c9222236bc44c862512e20ac42bf91cb0a663322312c0cb169e03aca284299854e067455c894d158203ac87485770afe18946f6905f22be177c14c84fd11550f865af897315860f84075823b2316194c8af84bf052d0f86064911107c11b2e11e86550c6e0924a0f80c901d64444365480183c60a748c147ff8a163f823fcc66f0ce21af438f9055085d1f8e11184208e23150492e42b1858a0ac437b46cb9876032c5854627854e067416286770cea189c82f90e70607)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c2e881f116ea2f744c68be504962f4c9ed80cb075610b20f8c1f100420a7446e41f1853a041c0f8828b17b20c6c1d28bc4851717442eb829d054205140f8824b11b507c606f829d054204442e8828b0536230c155913903e10aae075862927b611bc988865285370efc08380df00420a8414e8b7b132603ac155919707f21ae2145c29d054204444618ec705150a56900920682230a7444e814501be0a54088424b84961e8a14ac29510d10a5e44f88a7080a228a14ac2230529092e1d6841526121f541258aa306a64e1214ac89b114e22a40a382cb0cea417c9a288ae849716341d68415052d078e17e9342828b041c06f802103c6092c5888b09028a116c58d4145820e078c1258ad1028a008458480eb053a2b8c06f8b11028e0a547199160852b2b4457182a71635092e06f8107054200840f18145053a175414a8b7b17c203ac14d8aa717b20aac8cb86b9218e1a9c125920702f213345e042aba6aa2fba14dc29d020e078c14a8b7b028a00845f080eb01be2f945f7829b0a220c7c5e7429b853a2dec2de857b1b121c2c38286bd0bba42b42808bea852b0514010810703c6245c46980eb01be247c0a381eda8a224b20f1c5910ba207b414d8295028a078c150829d0bae172c2e882ab06060324065930911b50c0e98387f70516236c39b841526121e8c98184bb1546011c05c8cdd00510aae0f1814505360a5406f82a1053a0aac8c580eb0ca6196c8af862b2756504487442ab828a0a5406f85d70192032c98489070bae03249848295028a032c2e89307074a23aa14dc0df0ba2233498383a511890a5e98183fa852b1744983889f01be0a261d288a683db100c7cb41e380420a7446e829d01be0a842e88021028a055498385d5122221d40a384f1233e1e8c0f680d71bbe1cfc155414581be0a8442e85d10542041c0a281e3260e1dec3bc829483c70a840f14259880a21520f1c3a510a90516150810710c6174414e85911671041e0f1814504b208ec2de810701be00848c586530d6a457c14b828905363c5c80c85531ae203ac8698f03086613fc630429b89d2078a144d18b0cba1bfc1444297828a041c12c81e301be0a8414b83031e2e271214bc145020e09648c5865d0dfe078c144c40b2531078e0a28259020e0084150829703c60a2414d831b10a90a6e8c586550cee196c315836f0e4e0c6c6014289828a041c12c81e32316196c315829700420a84144872705350a260838145052e078c15091a304b20a248c5865d0dfe1dbc3b6899912ce0a544d6854d126d0a6e8d1918b0caa19dc4d5836f1875078e010829d05420a5c0a28259020e078c18d88d683c7468c8c5865322be1ad411d85bd21a62f444c480eb03c50a5e0a282590476041c06f802105420a7414d8bc317ba263418d80eb17a60eac8c586530d6a457c217813f052d0a6e06f8749028a096408380212316197437f829b070203ac600882b05122d6c14a8c4d0a9a28ea1c0c145020e09648c5865d0dfe037c3a482a113361dd4144896b052a26fc2a689388537051408382592316194c8af80df05424eac1c0829b13890e060a2810704b2462c329915f0476186406f8749004230044158d7116b6406414a92bc8537051408382592316194c8af823b2756196c31586b50b7a037c869810918120c6c14d83811aa2310a14dc145020e09648c5865322be4eac06f82a106360c644b042598536051406f825900422ea42dd810706362e142748b79058f15dc792429b828a037c12c8021175216ec150897b173e2de42bb877284b300841508145020e0964209829b080e2e744bb85bb028e10c4590858304723a0416390d28863104c1508259020e051414d840712ee10c45d08581140a13941118e5888630964083814501be104c14d84070fca1f9c14a8b8085370a847af8977028e0a6a209c259028a041c14e91a316e10f8617e938484b30a7446182a110a20514083814704b20a6e14d82cb15c219dc2aa91748537150c6d8425988160c6c46241e98f6a2e320ead1bf03f1051608880df00420a74083889b114a229c44e80eb1b2a18ac33e836f115d0446150884c820f041c0a2802105420754088873f12ad07560a281071145044606f8145114e04442cb829d1aca22741f088ae820f172c2eb829d0542008406f80c9020e05140aa93170f660c5418f832303aa0de40f441d5a62e2aec559839f1569051608380c900420a8414e85cb028a075418d831506461cdc3fb88b303d3383c4148d1b223a14c20f1c29b03d2078c21841d5853a05140ea88da83d313fc5eb41e388b62f6a0eac29d00420a840a280cb13160eac06f8d41022208ec2de85d503aa05e40f184db04b2167a0f1d2490952263c24685810abd075614e82a1028a032c06f8d41022238f44ca4145828a032c06f85d70192078c98b8111020e15dc20991c30dea07543008b5083ab17540f181110b7a00842eb80c9262e104c3c18179099a05142bb91c30dea032c0ea81e901d630d42c0843d145d104e0a280cb01be0a842eb80c903c64c5c0888107082605e464f865d0caa1bfc33b84fd0c020dbc420460181be1d244108a31052a30f42a6c58109ca166a27ec0cb16a227dc271c147244d104e2ea81e30826133627992488827051406580c903c6175c98b84130a1628d42728c448827175c98b80df0a16) (ReplayFast.packedGroup 6 0x416c37686f3091a197c95b90db09e6483a026c09d08d216c200cc7450e92027457a872f08d20062005c31b0015012e3a4921d08061d4c41c87410096468c3af400b8c4e002c31084030e421d4c3a0804ba4521caa005c00b0282189c3a487530e821d5c026845908b6012c3978745076a0242026c57f0d8900660048051009e013400c404b80120144027804d08b200662d8859522160b4c3cc401780a201348c0400b8c4e1d2419e80170016006406c87530e821cbc08c804b0ead0246028804d080216443998dd10e99012e82d86f50d6e002414f8051009a049407391e50e8a0ed43998dd11ac61d3422c91148033002414f800b002e0364976874f013a026c028804d0122453400c817921ea0ed488583fd08b2100c296829b0096192c3a984e50b02092c399404b8f861f1c7b487bc8033002414f812b00a2013c026804b002e006416c82d5069e136c15190f5076a442c22c866685b3340c67940198012013c026801905c60b6413c40198b9a00640fd409180120a7c005801701b204ac04883190111199e3a9925d0ead19867668d7f03423b02313c4170ea645fc3ab84591ed2189c3a6462b8f8a040c3f440098c56002439c922f052118ae39c862b0cc10c2628c83088cc711843f6462780a201348bf8df908b2189a330c2910011192e3f78823102e1fac9bb883a8c530a84041851b040502be150851926a50026004874106361ce2004c739067a0024057864b0e9e1d243a981190cc21164314857f0ead18a686886f320be18a43ab466180a201342d884010e5e0ed457a87448c97105c3254629809e01346e08d2f054618a2325c051009e01343a9917f1bf211643ab86270e9a137492e82a3055218a613c872e8b630144027804d103e442a2a6c3d326b5002654b862901360aec2a680af013a02449a782330a5e406c15480090b6118a690d854d8136024411980af009e013415d86290a9a13d404d809d0a5e0244119864b0fb21e142919223201d192e057854d09ea026c15d809d0a5e0244119833d055216c2314c7e10f3a088c3a145b180a2013c0259005205640946fe8fcf044633022a6c5b101360aec057800900a2013c3e7881305524d3c3148be9101502be3fb80af0a9a0c0c401454d8c961ff4057809b0122013c026804b0f1608cc2a68fb70dea1bcc0bc865520be19843e68279054636b44034661a4861ec2325c4f3015e026c048804f00961e2c11987de8c53013c02693c6815f201c3258629015e1fda314c051009a45fc6fc8459243a18a49fb464b8fee105c325465b83563782325c7f700a201348bf8df908b218a4401862b89ee4f7a314c6271ed21ff2313c051009e483c7ca84db1b69189602392d48c4715c42b3856d0ae6135497593128c330e941d18b7e818b03149654601a6a20f3c83545dd892a059425440fd81fa1d8a2a5c5390a8a40822a1c501201103f6325810301fa38fa242c5e9090914c6039800089ff34ac02f44fda1ea048225dc1cf1cbd03060608dde861710d41c9830a896b14842a5446f8b2a0ff46fc856b0ae610ca21ec521186501e61bf83a7236601e2219cb731cd10eee58b81fe859316fc2ba8277877a0eec01440e18062040c69b40c18076422404991b909220d7401d9089012646e41aa80c10096059400a94191ade164c13b936101c109de84480930ad245b4267426b93be088450c40c1818200ec047908881830c3c13b821518ee05949bc84c7086609ac01d804b0f5e0b2438d80c100be4dca164c7af26f2131c666936084ef059402582c904ee065c9c48097013e50dc2509368859320dc1aa84a1059110ce0b28abf0866065404f843185fe10c2219c2ff02ca09dc0cb809f08630c641b9426ba832059401d826b282a065a135c33d095610c413586230d1a0cb2135c251025e09ac31d94451d7110c609783550c763df213bc3550cc909ae218812f283209ac13b8f2715523c8213bc04b04e61b3c05a827104ee353c04780e084d7506402582a304d61b3c05a827104ee023c04a943701c109aea0c804b199a3c84a0b8ca9237209ac12f8491011e4d44070443198d600ec0b2804b2112023c3d780b5016e3c3409a8f3e885f3dfc7be84b51ecd10b62f2925288271ea402f40d5891e147c06a43f98716350a1c0c5811ab50dbe2bd80cb24490c0e27b85b0855735d41a48f2a853713cc332428b872a0dca125cf810b3109263b2909083e310242038a7c83db0ed41fd41b78f0200020c5c1210256112c87a414598ca319a0a1d0d5036d04462b3857109a1037e073824880430a84083814310c6037c0838143123e041c0a188d30286041c0108917022207c40758147020e07b40a1c1f10222051406f82a1053a175c2e8824b0286062c145829b1192174414e82a101be051408881f10bae092c0a1818b05160a6c0a380eb28a2243a14dc1470c52032c0a3815501ae3ab4065814710d6233c89c88c5080a139c4588d92851707c415085d10bae0514125884910a21cd4432418b80420a8442d85d10bae0a840a2824b004224140a181f10042037c150814502220a7406581470ba2175c125815501ae3ab40c5828b080a3ad42d48eb91226139c43a428b8196051c5c1819d1805050e01080df054205140f88111122217442eb824b119a217448381430c5107c60888145020e037c01082a1053a)) (q (ReplayFast.packedGroup 6 0x29423a9c3b50d85134629484d08e8b0c5432546fd8b7a16e453546cb854244ba160d1c905811a0628886fc808b0104022812a8ccb1374164465187721ed2319c3150ef1132641284950ce9125e22885e92189118e68c911b0ea50bae285851315490b2628585111855031e06382c9089a005426d859506360eb420890ff04be0c7c24883150cce1aa4940805f0ede098c3ab41df8b6e077a164c4eb05920baa21dc4171a32118c1b942c98992129c21d84c90b26005426d86330e260b2420183350772038c1fe42c98b26132421d8049002a0c3c313849109b6031c2cb8497052218cc9d882c90f7a0c640bc8651190a0ddc1a8805f04c63daa328c6a9103a0ea422887c7212a1bd435283c313d238f4502463380921f0224bc593099210ec02484db0f7a1a6c00a84968993005426d92490b8e10ec18e8497861e189c2488593002a136c19a843303223daa05dc0bb26b510ee274886e818f13ac06382ea867313ac26e879914810bae26e8878859b024c6a142c1832e081c0fd425f89d219420a8c4eb12e9031e0638593002a136c19a8f6b032217e47fc8eda818f054426d84911f1a06049d88593002a0b041d683150052199c07192ef09b612447c68181002a0c541d686a90cce0c7c1bb805f276200a407186270b260f4c12f80c722160ce451091731a561342160c15109b612447c681810a324ec42cb801527a210945b38497190a0c4c3a2425f87be3fe20a8c491002a136c0a88d4921fa097c1d684a700921a0435485dd0ec5097e0a8859309b6097c7b5819125d109b61668ce484bf0ce40a88ddf0b2e10945b38c8521fa12442c9801509b6097c02486cb27321aa499a83ef22e60a0a12fc1511bbe165c2128b67190a43f46a484910b26005402493990d5232f41f7881e82a3124400a84db0952171c0a883150bb608fc3bc415189b64f4424884a90a2e164c2cb842516ce05443328f6b0c66348c0c984d7045e4714730888682a3124426d84a90a2e4f742cb8b67084a0cdc19c83250086054424884db0952171c9b085d50ba614246ba825f104a1c9c3e6425f84be44249f1933524e614b42a9820b0f9d054619c849109b612a42e385170b26165c5b3850902a245cc268826d23e620941d48c5922320ab648388eb073e23da0a8c4db092212a428b8337064a010c88d83390b8e4f742cb8b67084a4b1c9b085d50ba617342848577002a4f8c0e484c923e60ab499a876d0a5a348c21d820b22d21c9c1758151058113261f793c4855b064c19c8337099220c4234845921e2028409580ad02823984156888e8ef3124419187788f9f35d4730911915311f3627587c68f97105c58047c793de28e44a08ca114211f163da80d28f87038c14147c18b26060c2ee87708f7b0d540608f6a8f6b16549e547b390be051c48d47b18c4e20a2263c571098d1ebe2b887ae898f158c26347afa73212a2263c27f098e09f23d6c4930491131e2ee9388892f164c19290ed084a42f424b8337098e0fda3d4d1bf03f51e7622285d88f33101c519478ba78a366a3c2c61f07261dfa3c0d11b00bd1dfe2238e108efb37f40d78fa687af15d42e483d68ef716fc1d785748c9f48fc327472981d61ca23bcc37d0d511dd601082008ee709e413d83e71069131e26584c71e2209c44128cae8edf0f5c7f4881b0d361aa2264c59304e209cc2648de48edb164c13d827907e620d23b3c409113d1d962b783ef27691d8e1cc800a87370e6c3afc20b014111be071846e8eaf0e64268475388c249520efc51503bd1d3e64f915508411d362888fca8e9306449da47458c4e10ca3a1c3b70d851d0660283a317e9150614690388a671504299928a8e7f1164226841109011cf6227848a8e73020c22b81268de30abc82f915f0de21164a0f80e70c3d0d3e2f4814f069d1cde0a78fcc83d307a459781e9178e2db20f4c1e9054a1ed45a14735a37e0722183c30709851cbe53d84470e5d1cce0278b83163e2b1c1d78447263d1cbe0278a5114f60ebc98f472b812a0542393d0f502511c9687a942c81370a8404d46eb8dd607ea391c2211f75180611c897c85c70b8c42a400980121802237c00908dd0b2600482c884ef002413b4433801210ca390c00920d51c6e004904e878b00241e2471380122562388c0091add1c2e0048d0c8ddb002471646cb801235ca362c0091c3114a600485288d87002498d46bd801238da35cc0091e6d17d600485f48d6b002441e46a980124dca351c0091a351a06004941c8cfb00249f0467580124e02337c0091ced199e0048e708c97002495d46278012383a310c009217517e600487ae8b6300248d0445b8012352a1d8c00919d1028600480a080530024014437d80120ec2171c0cb113d0b0e16181b904361eea16cc04f1acd0a6e88c855324e5092e28d904882332e045c5409d8c9a3d0a04dc51b01060802048c4071acd01462c08e56809f16e42db8c0e809b088c2fc404b815a3662005c1912659002600580090bce44e439c400b80161c9200cc2390192406200bc5e9053e4522005c7390032189c3a7800b0e920cf4395828d0ea64fac00b87410e8a0464914872108ae1cf43ab87cb06fa35d200bd3eb0016189c00b844b00950066313874f0016175c2e7874900124fac39587410ea6101c914872108961d142dd83ab00320bb4151804d0e5e) (ReplayFast.packedGroup 6 0x2382397c5b70e5d25de0a287dc8907173c173942c88cb119424145018a021e1a1cec39d014125d69c289b707f525ce0e98a8e92e304b40978acf18de31c24b3d0b92666009485a49618dd2257e0a487b692bb0abc43240fd81fa35da315c62b0eb9217e52d84d48e87061c42f46358c6a1d0c014495b9af6067c6be495985a6017a4abc3a5074228a2258c4b110f525565fb83a3180d1dbe47483a311d903f607e81a10edd23ee1d283a111f521d64aa8dd8896321dc43888750fae21fa257c44d103912b625684af096240d2256cfd1095a3f6a42ac8550742215a4aac3431fa1196e32d92211b9e06947d0465b9f8e196c7c545439f0a399c0e98fb88a03150c0d285008a873fcc2a1900e92a3368451c4937a31e24da4a0c34b067e37fa2a5c54b20a214f480f49379c0e0d0c8194931945a0d8c51f476b89e21daa08ec51b0239248e04f82bc921340d47ed84b12079233e1798d1d05d9230620b8462917f16fc225912e8c3f1a8c3d8450788c60c5c888883f08c2141c7534441875e187c17f84408bbf16042bf85de916715fc45748b18c52026c10293e4914f18a43dd863f02ce1ae49a08fe4914b14445a5489da75646248c5489b8a26395a44ccb3d08162d22424c94b01962a5241ec06d107701a48fb4839a656395a41ac06d00d2080226ec4f309b920ce247852525e520c628590408a03380470485011bd520ae66b8d210405208e27c93b090430abc37c461f875e4d3430f4813902622fc40981070b06238c2cd86f30dfe417c33f892b1f3e4ca429b8f2a9027041c409850b1031207e2858f2a90333cac46048179e562d62409c107101716e42858e629013228c20388a6900f15dc401c50b2599200624885da809718a4025809a8ffb17ac18441238b72048a3fcc06719ae206c97c47f78b72398a3f7c66f0c7d1fb6925884c8f5b12443d647eb8af65172376c01f0dd90e06285838089cb142c2724621862618823f4c4f315f50546279815081770f3c05d400b8932002a3f3c025210917862e485e08fcb172c2e38669840619a410047e18af6470a3edc5bd1f791f662dc91f08f9f13c478f46bb8a1a1aea3e3c2071ff91e1610d8e308f0716fca3045a7814a169a272c4e51e551dfe2de878283e32a0c53c81f108162a4a1b9c8db0812235a06ec77f06e603743c247c18aea331c1e793d88f33041c72b47538812243a332c5bf23c61d4a311d3e31acd097e012833704bd147629086e30e2e4b042a34195829e114469880b7285903162e985c70aea4d4406241078cca031c0ca8107063222dc0638195074622f2283c10b09050ce620b87c6832b065418d8106832b13ac3a0810706720c6426d84eb0f9e199406380150aee1c1436687d902a20cd457d8799042a188c28e81950022008c2ee85c70d860ed43e08a2913b6290c504850714751f6627581070f9e463226ec1511aaa2bea19cc10709ba13ac3328a470b720c6c19c47cf86320da2332c4eb09ba041c26d87cf10f10ce62c1810706720c643324339867249ca3eac5cd0ba207ea3e7c41715f60cd469190cc846b07bc11a47cd819632cc21f47c7876a118492847c1880e0e8c51247bd917a101c45c4799866a4ec424890a702a11dc65328a6c8edf395472088331e611db611e8f328e8316f42dc8a0c8e670eac904472f8b724cac2038c608bbf311c2038c5e876f2d842038b5284bf0edc999424d855e250a0f4c5b70b722da20a8c5910ee1041e083825e8233032c901410783d213a408c801509b6041c24893b106463e3418a81790c96279ca03876c820f07a408381e913ce136c2488f8d02f2046418f84e9009e031c2bb872f248619742e1815109b607a42488f8d02f2279c921865320be13a42c1811906464ec400a851906fa0c7c0638597118a0a346ef82af0d36177c28e824c8e5f013c5a08ab3167a2c7c286878283d31ccc2748119018e1cbc226876f009e15dc1d681e90e824c7c3cc88ab0a422bb23a0c04f14ba0d1c597473389d21dbc027872f0bd21ef42c19273080615dc274876f009e1c1482f8119089a1ccc4558aed26464a72399c11909d2013c3b790648e5f13a408c831f0f7a1cbc60483a317f11cbe2748119063e1dbc399872f14ee2a043eb8a7c8e6713a40278119018e0c7c2bb876f0e0a457c3a087db170a2dfc3eb87328f7b13a43b64799809e15dc382931f20be2b547cf8aec8a2b145453b850d15011456287851517e90eee28d8cf0849b164499a824d1cda0eec049920a8ef30eb422384410f2a1dea3abc4110e6d0466248811909b6279c274804f1f1a05e4063857709d627d4511924d2485046608c84e909d6287a08cc757023213a43b780c7009e15dc3578677116a4ce446b8221265223d23b1c0431a610a6e3b1829a86df035c00041198eae10243b784db06de1db43bc89e722b204623bcc409009e15dc851476d818e4b9a08cd2490a1217342e98517053e102402784030aee170c2fb865d0ce21a9c8a080c925ae039c7d88a790b2e2ff49f6811886df1d5c06384db13ce10242bb876d02f20dbc3b7c50b0a262a021b7c04f06de170c89189628edb10240278577249214242e185f70cba1a9c17191408eaf1db40bc80c709d21d5c3b788ab15da143c6ba476f82f2031c86492e68edb136c924850909d2013c14d47638aae0f0a3abca5d2192))) (q (q (ReplayFast.packedGroup 6 0xf0c34089891f763ed40cf8ff08787160c2cc86fb0da21bd435283850786306c7478c1c8787160c99e42ad820e146403288131c9a347c1e186810ab61334156455b8b2e13e40a4898906b23eec70e81ab1f650f0e08385990dea1b5c352851900ca0a841e183850ab624bc60e8c211e76479c86e492f98b24cf2381c56900be3e341518d1f256e1a6c8b38b0f18fd08d6467851900ca0a844fc8583020e15dc22588bf0b361bd48c986550c6e24bc40993e3126a253411a918b0192361407387030bee142c4b142359702133411a84071369259628c84950d46020485246b3972e2e4c35983a5172a13345bf494d93f2041c03288cf08960a8445f8519102624d49f185830b361bd431b924f01923614073894d0e0639bca2989638a2230c24a6d3e3128f39bca2989438a222e5a49ac2a105ce080c0fd863d162e0b9c1728fb6925f019422585bf0a32207440948cf93f2160c7a088cf0b2e27e44228a8d0dfa4492467c0651026053c2f4829f0b2e0a34467483988061cda40bc2af27a52056065879d902a36442cc43638aae359a048c1071acd019603281070f3a024440b81e90fee204c0838839114a278c55a88ab020e22941b18a4f27ce2b0a1b1c29d0a3227dc55c8363125e394c55e492f8a3213341d08ab2914b032c163483983d21fdc083857712de25344b2892f1072250c2fb8e5702f6498a41cc813053a14644fb896906c620e4729896c9073146426683a112c502463ce87f700ca02445a883a316891fde28588a481231fdc3ce810710722aec58c80909073032c91982c70b722d8a3fbc79d12ca0e8c4b5479d80ca041c2bb85830b36464c3ce8681265617da3cec1070b06166c37a865513f24fc44a389f9020e160c2cd86f50caa4fc48c985770f3a49d449e479d93f2041c2c1859b0dea19549f88813107217a48c982390aee4a3c3fb894b053a14643ce8fcb13711fde08387f69073041c2c18065126a1a0441c4935820e160c2cd86f50caa27e49f88935128f142c28889a4926b27e408385830b361bd432a93f10df61b4411c8a17126a26844d2928f1d1e251c4d18519099a0e944cb4a1793f2041c2c1859b0dea19549f891930aee49d41d189c093f322ac28581070b062c6472b4817968a144440b474d8a22166c8c985771cae1d3450b49518b3e1bd43528a1b14452266146895080cb0c6c0324123824622aa444c3a31111102e055820280cb019408389f9081622641d185111e562d92205c9f908062874032840b1462041c2c1859b0dea19542bb920d0192444c514440b881614442c183a1009e39ba4fcc06513f229045a483a5167929064fc8a1d1482291c1d28a42948f0e942858bf49483160c4fc806528a630924fcc10700ca291c52089f8948f144450e83a11487013c8924a1d95ce2872520c511073e0b6250ec06515d1102e032810712ae013c50e8511081527e61d08b3e93eb160c87292868817359c73189f9081627d2515cfab1c0606ac805473f8a32080a032c31b0b2e0a3422688130bd2019414e912f27a21a6a032c065102617a420181070e7e037606e91128e7f2a3462c8a2b0e7d12be795887e80cb0c6c4098a3b053a146425789f72502017c1918d5f155a260c6a18c83283601941014a3b951a041c31140dd95460372518c50b0a222fd42058c24945f142c28888fe8e7f28bc2bb86af1cc61c5c39f8b4c945f398c5a54a2b98b215dc5158e630d5e1c5c1d0873f168528ae73183a116811cfe39f929c94534b6c3574a258aee1abc6d085b91861288e35285770d5e36842ab804f07860e8460b4a1b950e144428989471e5e294a50bc5bd12f10a6e4d5829a92a34f447db429b8536254250ac54f193528461e18a871b422842509c40712411bae8e4818f0dd50b362ca857507fa099402f41cba14a0b340e54a11982e0e845ff4381924e0e044954a0d89e62c02504c4170e6d28163598a62903713e440d89d90f8120be24d882f0d451d4e3a988f4940721ec43388791c4221aa28ac51508122a1a4fec323062a20a430f849b274a20ba4fbc5e90f3910ee2f4843a93e3142c94a49e988120e124f3ced11b06068476249e18a26144453349bd83523f1a449c50b112526ce87a89bc887310e431f426b936609aa4ebc9e11acd20be036808f012e0264417908913ad279603689d7802a01a44eb49e180a235821bec37d0ae9276e0368069011e025c8fd49d783120b54a00437d82ee0df24eac03d2116122a4e6c91706c62402039c93f145a01cc4ef49c5923a246c35988bc938711f46ee819f1be526ce11189b2935b144c4d649bd9c4a4b2a11acbb10d662eca020c041046926d65d08ba30d662c821dbcd67076e395a4d9c21f14e51ace82386b31d1d26c650483a3140526be1d18856935b087c7dd49ab8a2614444eb49a9a1ea4b5a4d3c51325bd267e285899b8a3e1f6247dc08f00c51b1601486c5016a0fea3b7c8fb0edd016e017805a933306dc75f499580a23cac49349939b423c243cfc581124d0ede2c08583076d0a96152879f1665263ea148d8a887b10f4617498993121484785498b8b7e3fea152cbb717ce0a945b24937818224da4c4ce151891261e2db8cb6930b144c54c4983a8ae07ea0f9c46103e51e9e3d39359054e0aa45904955a0a625524c0c5e50b5d1e762df879c92fb4e149f4497b8f66) (ReplayFast.packedGroup 6 0x275a172d3e3020e2a344eb4091863a0c3c2644051802e4f8c02884cd0a1208d40484051802e0c6c02842cf8b361bdc3cf42298a46147c495405180a20b3c397810704510b3e02881070c461a0459b83cd245226bc6d44267951a1aba08dc10727c608a2028c0170636014408d8017046b100c06e4051820e014428c829d13ee3164114ca2f132901469f18a8d020e08d402889268237005c18d811a83970d647c6411b94760a7428c89f7002e13340838c591ace1a0459b82c9102a16043a6885681bb1fa4506831d1a46422200bc11b080600642cb801701ba0a7c39b81cb16ce0c8c18a82cf00d2079432580230905072e08d8403002e03742cb87370032041c9cf92b108aa1d2c2ca90df06460c5406786270c961a8c39a881a81bb005c06e82290b2e350c14e8019059e046c00b821b020e4cdc3a9850b25c1037600b811b080600640e582670e964e7c06e82e486030eb418a87b505ad0b962ca83ad23a64bbc23480e30fa20b942488735066e0c8c01442e5862a0cea16bc323062a187a133c1cb002e11342f4811b080600648ea91d309161c6c16b82e104f24d948b58708802f046c201801905ca0c0414f8455002e14640fd820300da020418a864b0c4e125466b90df022e0df200bc4550236100c00c8597002e1d2c2ca90df06460c5406786270d46187c3bd928127a231e200bc01704cd0c0617280190b2e0c0428c829d03f6080c2cc806d0c5e12442c98323062a350c31380950ef60dd43a2430185ca046c20180190b2e0c043a58037075a1acc27c85d309520c5419187b5105d0c0600c82e5222243fc35b80d3003a00da172c11b020e165c17281cb0a320a74101811b020e165c5b393370ea617a4285907318f90b965b38403069e3e74151845924ba1d4a0e5c11b0a2a041c795875282370b9414f81cb0032041c2cb830108aa046c28c822900ce0c8c18a83b325020b3c03481e50c4e120c071849f090e200224fc4f913b233e4263448392ca00a47c6873509f10b3e28c822900ce089c10082cf09f205d21d9c315064616fc3f391ff075e2594354872482370b9418081cb0032474c3ab83750236029c8e2411ba3a61d8c08d90c107664eb451091f30b2a39e208dd1d508aa0a7c241942d02520b5c9df849f02351d8e22a829f05c250b409580cf21e91d5e8ea83150646132631384c8890f017c168869a860328ec17290bf06021dba1e6c6810f3a2cda180c519053e11440a7849721f24bb2172c1cb00320b9451d82291a86019c18082cf8a320a74100806d0922164c19183150c4e429458b877b250248fc8df83cd059d0c0651d8519020e1dbc14e89f718b2359c3408b37102a2152172c1cb0b2e28ec28c829d0452089c27c8d4302ea08020e5c019060212442c981cb053e28ec28c81fb040648440408cd703920c54313877b25020df4172869b10510b9617282d300be0c221bec82904bb25c463941c98b264b1c19282fd162e154426c4037a7a20c8c18a85930922189c3bd928118f218cc0e48734802f115414f85930922005c0a787a1069e097413190f70ef6156c01b84870b8e0df48f983b31c4d072e00c8301092228ec28c829d03f6080c908862f1a86010c04a81cb062a4a8c31387459a46176c63f90ef00bd072e96381ca890f17a42ec89f7250231e21ecc48707b2122a39ac23f1fbd18d631a80290ae60cdc20041c98b2643dc26b81c918da1cd40b98e6b07de50f2180c0190b2e0c043a2829f147614640fd8203010201b418a8627162e13e47c693b10ac625949c987c2893f171c18a8323093e1ec2133c29f08aa17a400b87a1069e0974133826321ee13e437e85c70646127c1be47458b2e28ec2ccc519053a16640fd472589f23e32381ca8d0c451bf625485690bb11ace1d690df1fd21aca378d28100bd1ade88890ff075a1044359caa30f890c06180876e8cc713e402193c08b3313e49d881ca898f131c254455b829e11440ca87248787038c22286628603006485f8301053e114400b814f069e4bb412e826726b643e43b18d0a86034b1c1e18519053a072c0fd42cf859e33e413d41e38602078a1e1c10712a10ab62ca92c5220d08d637b8f2b0dea2a1c52a89e1135619549ed937b1095006600c81070fee20620cfc50b128500669f180190b06041c1b48e5680cb0c8c3a24019833e08d400c8065063628c42c18c591cdd019600c8583020e1664379905f18b201941d18e6f18b2160c28589471862205c60e406580ca27e40cf8235020e0ab42c1831b07861464409831b053e165c0fd8b17113100660cf89f90b06041c2ad84030032444a2adc19f23fe019419187e70d460ebc2df823510260a7c4fc8583020e165c2cc86f3055a14641848f8d06360c5427c80290ab60e8c35986f1074a2fe22adc5830b2247040fd83c384360f0c6148b93104230921e1c5111f764a4c1d0852118090ab654689f50dfa3aa211ac06510261d5c0cfc2350b060ab40cf8407081208d40328813119e14644fc92811c9a160c6e586f30cbe1c0c24b86f50d6e041c2cb83c3099a2ff46088c0117e61484386813725910f0e0328813119e14644fc8235250239342c18dcb0de6197c3818497033e101c4e242ad8d024b0c737419f846a019440988cf0a3227e49408e4d020e160c2cc86f30cbe1c0c24b8c59055a49249d881490332)) (q (ReplayFast.packedGroup 6 0x41c97041dd82f60774343937a8ecf003447d41818cfe1974338889c82ff06040bf80288ec716dc4208cb283bf2134457888103be22820d4c66701c9069e0d487631c2e069c6ee4763836206947f341a9a03a37cc0d48fc2818715d485080c30d711d5e2c289868e9b37dc3a681b103523f023a6cdf1034e376a3a2c0b5198e1c823a1c5cd233d1cd61fe83ff076a42ca397c5d10b9a08b488682008e5b13c47c647259c0238142148da489870fac26145e3820e0df22dec2230e9d12d62bd85bd0a16148425a91c30e0a1c5c8af85e308524eaa20bc4171f39121615b805e879b17a433241bb912a06ec4694017880612144048403090a1c943de84630e36031c37b86f50caa165c00b884526f60f3200bc403090a1c943de84630e36031c9588519079a3c5c9a480c902f2005c2668d6109ca45348d2472588061214404872502f2160c921865d0dfe1cae083859a8e4b4ac4391c31900311c6e439840710ed1216230844509091c469a891768e1b087c11188848e13248448d91e911bd1c0e4f989fe8df319a467f81fa8dd7027c8dd46b78e86213a359c06701523dda352c1a71be91a06a0d8c0b03f119e631e840b00cd199628b90668cc7163c4c046519082148c715422190ce0884436464b8546017a31ac14919110f1618e830f078a17e2312c5190cd1177e2b78569092607c2263d3b10052060431041f18b2a189c0f88028878b038c26383c5032d14c60aa85df0c49131e2ca84c6896f161425b45078b1e141a045c8951202035c1b6808b0a62218a319c513239e4b8a312c1490af2262467d44338952012421945df8af215ec3f68ad88b33115c28b939c8b2715e42bd8aee8a2b0c4c19086268a0f179463a44c9a5a624720dbc58f0f1609e2000c001036e076476c44c784824f2224fc5cd0baa0bca241c4550c4911f629189868323165429481910c691196036806903fd111e04182a108ae4534223812688c7284c4874447816e4d6a220d1ab0c7d0f369ca88cc8767462c7d193ee870f34141c38124873f398c5ac439d9296205454a43858aee19dc33c8a150d5d0dce2db85f686c71d9c45142e58822141a16cc44708810b1e01286508537142c63e427b81f615f211ac23f0e21085e423812a8393102440a40f581260af417740c5842e0bba03dd3e30d5d00de14f898a8033165c00c8017018a00dc03d849106460c5428c89db0c4e13347c68801004220ac9ba407b818a124401b8519099a005c00c8021258e164c334804303920c944c181fb05fa01ec11980f503261362114c2a1117d00de114831b002e041c00c80c504522a3451d823518b208b401b874b2222032479582c70f9108d62df91ff075e41fc3194229818a08a427980170b2e041c11682911f5a403411a8597052213cc2cf90390dea0d6c3528e0703560a6a114c017020e2a3416c8a8d0b3e1bd435283631421072e2888a90818b072c11482a1002e0064062831d061e276c313859704f508c62ca80e307724bba114c0c5063608a417241f181c639e2062c2290396005c2cb85eb018a07c42cb8019039608a40628455020e28ec201874b21be16541918315019e0e720f8c4550a320a8427c86fc818b165c1148017020e072c2f580c5054222fc118859f0dea1a940f842318b2e30445188f2a83e331646b382c90b021a041c294530a223072062ca8d27c6359c2cb81f1178203142ef872284530dcc18d859700320dcc00b81070452276c18a8323075a444420887b5073d08a62cb801903960dcc00b81070b2a444487f841108c60c5494080cf04520e7c00f808f012e3c3c15c80630462371402f89fd04c209c44a08fb70f1d0e7e18a8595073b189c351881a8453165c083822886e7072c22880170032165c1b9839d05421cb4187831d0c4e09ee2ca851907020a4413d91b1210e07ea1cec107151a4f8c4ca43818dd60b021b9c10727c60dcc99b87530a160df62bf8e5686e700640e581070b2e1c0c28c83730542114485f935b0cc61c9a1b9c2a108a2118c68c88bf08fe3a34893812a85b34cdc1b98753246e4ce2114c4f9052240e20e5c37d0452072c00c831b08061d2c35985c9060108a60e5831b06fa041c114859f0dea289428592d9184908a61be81070a220b641c0822913250e062db899286fb072c18d81cb0d6e0062114c5b9073e31820e5c019020e28bc0e589d70a9e15642dc88ab234a40620e5c1cb0806118c62c8e570afe16044e48b15114a311a0e5cda11ace15642dc8b19265604644e540c59312102437440bb8e561192048c09f0571014623e89c31b99005e00c801700a2024424884f3063a13347c685d30b8e0c3c18d859309220a7c39686a90c4e02ec06292d70cca43d2048c0170636014400b810706fa024410d839d0a321cdc24b856903950246028837d0032024415982a30a320a7c00b8107040607ec31e81b9239205d41ac873707663584114870d07010ece083859f0cb61bd431b89b119ce22ac37c89ee812301441be85190766024410d8107073b0e742ef8d61045228bc7dd439d820e4f8c1ce43b3853e125c4fb86f0873b28bc6b34091802e01441be8519053e07ec90882030102472400c81490a3239342ca83b309520c3c048928106a6189c141805f086615d40e183ed07390ece2ca85710f8625921bec051002e041c54693e31412) (q (ReplayFast.packedGroup 6 0x376409b813b1e8a3c541f98fd1284a180c890832927fa0bd47e9881701860dec01940ff814a116a017c2111cce02947b1802f00b704c47e7402f8422399c021805b1faa03fc6ec80a51ec611cc0538fbf060e08f4689802f00ae182c29e85450d423f6c7ec83a719d60dec8db84b8805f084473380a51ec603fc6ec8307011e344c016802f1d9e3e140978f1507ea0fb43a2421184ee023c04a809304223d8c2d88fbf01fe376411e83bd23bd09de1bd84cf060d084607f8dd90056016c7ea8307047a11cc02b860b0d4204b47a2821106f60dfc25a4211847a0e9a07fc0ff1fa202ac7df8307012a344c17e8355098609da07fc0a31cce0c1c07f837b099d03fe0548f6300b63f54183823d19de1a7c34e91450d22454c67b80a31cce02a47b188271d9e01dc10880fb01fe109c6f48f4488b704c47b14357825a3d8a02dca9b08b6399c1ab8fd1060e0254049808f07ca3d8c2d88fbf09be09dc25280339f7e3e1402d85b50065137e1bd830708b6399c267c37f28163f4a263cf45096b50ac7e94211904e01dc1b2821088b70c1c0528f6307cb0f8c1e4c12f1e290d5e1ef8307812a344c7eb83c908e211b47b18fd5015a3efc02c8fd104ee0d5c1f283db060d09de2a28fd880b33f5c1d18093012a11c47b1845b1cce02b47df8059039a07640e88f851f72412c13b4059812602542388f6308b6399c0548dd9015a3efc11e91bd0c22458c02c84a500b50ef60e681d903a20ef47c243c99fae110473381331ec602a4056820f841e0f247e9420f8152376401580ad1f7e12d411e84c7074e335434e8fb722a646f40e681d1041d131e04a837b254112d67ed853d1f7e02b4171444188823f5a02dcdd91f6e016c7c2428b85163f6a220c0a505c50166865805888730f9c7ea43c99bb200ac7df823d01260dfc03c8cd5039a07447db83bd9cb63ee21b5c1331fad08f611e8fd506960cfc1a48dd91fa23f640558253062709dc7df42119d9e08447e942e382663d8a11ec227047a0b0e7eb828187ce04f478a42778a7a3f6a125c53d1f7d08f61ef8227867a4f4443a421181f603fc7a280b70f71083e8258fb8840b17746aa41e1920e051c42c41a384ee4dc4014417da76213dc963415d85c623aa00dc51927a24ec404d804b24920c7c00d8e2b234e16e401085d905820e2c10081b9029219442858af30f6e1b5412a86ee81df1edca0782d48037012c18f80d71f1a123428c924927a24ec404d801b053a1764160838b040206e4077825510f644d40f040ef92c213b47658d8b03423b5a00dc51901360c4c7c6924901de012c18f80d70ac615bc9e881a304a208142d58403041e146492493b11d96362c108801a81df0cec01086eb01dd006e7658d8b005e073477c82271dae05740be8631225a006c4ee8efd0aa23b7a113d3791dfa263c37442118356068477287c71dad083e10784ed09c226745fd8b8719422baa107c2550e82083c11382111466137c50f42279266137c49d421199420f246de88aa841f280426f8a0a840b276c1908f8d0ade146492483132762026c14881f08347035ca0182871026068c2d68a0f13da292451b893f047a142c3e641e18a161f620cac2a709690536247899e81df17641c582028173189c140409b8ad20c84025851901360c4c7c683190172452c66b8c7f0a8a276205cc5cb0172018c3c6809313a207fa05cc5bf0ad215844ec80b906c242e43238c91072a0d0426786e9191102e602f864f15521a6a04dc4a501362c5c02585cb0a320c64189882b284e02e4101923f02721b8205cc06d0b7e149c03f81e500be31fc29e8c89076204e4643409b8b9616fc28c84a50402183c2938d2106d5012e150808300961664025914d05421ce405b80b901360c7c8bb40b9809645341508739016e01ac05c804b229a0a8439c80b721ea18a410282a100961ce407785c508724f92077c5c5009645341508739016e01ac2b28567064203bc31085a106321b0c27c40ef809645341508739016e01ac05cc31302fd012e0258027004a004c3f7404b810614640ed804b08ae4abc05c839302ea1bac45340b9829a0a8428c8ced131611ec9a0817f28b5012e0ba8e93009617ac26992ab286d012e31f831308ae1d6c02581751d26191c32480b8809705d40bf804a817305d40418457054203bc1de81290172163474e8575094218a20bac175094a115c0418629063e111c150851905be1f948bc802326b604a20bac195010614649d8817521490656037863e82eb0c4c15084c702ea453405b873882eb115c28c863b02ea1eec11382df05ce0b8433e84410ac215a44ec8c89277e16b41c884cf0fd905d60418313098e065422b851903c205d404f820f04224e34125831f06322d9c212854a81bf037c064918b0ca619548af86770586339a06fc45701060a848a681290282037a40cc17b1e85205e21b8370800300044cc4809802233f23f6c107028901160228182847b08ec11e89e28f93004c3e4869b00261f243f6805f056e2006169825c8fdb004c01280270cdd1f2603180951abe50da3e2c31300311f0e2c592968f7b144c97147b58b86498472b459d8b1616723d8c1551d591e7e1d684150b1a4c843cec31512ea3a42282c50f0a091e3e270821f030e4bdc94341dd843a07723c5c21f03b91dee27589ac83ef088c0fb46878a16) (ReplayFast.packedGroup 6 0x50e487d407580063b3c02ec103000901667ea8fd300063b3c6ec802d0696015c30186090d62016435f912108da3f4c1c883951fa23f6c29c832d0966148c194840f0b36117c17c81391aa501667ea846d1bb20d2c0018ecf005a015c30586a1074e0dec09e8f150c121ac41ba8427222604e47a280bd007a4b1c35c81f2807b37647ea834b00063b3c01680570c061afc890846d007a3f441af84db06520cb422f82fb027e12da01ec02b025d00c66298056800b0014024803d1bb200c47df80590fbe06340e681d080b312940024031807a000c767805d01623c5417a803d00ee07346ec80031d9e01740598f45006233d41bd837f1fa60bfc40b8fd7041e3d8c68381fc807b001402480031d9e00c40178c931fb2018c845833d06b63d8c7ea84730a7215147ed8fbf194e082c7e98079045d0016038802f1f0a00140e6854303b2466c7df400580063b3c01880750c22451402c8fd9019a00f402e80b31e8a01ac002802f00c6422c19e83551ec63f441958131026612b47e783b11fad016602c80cd83ce01de6ec80031d9e01740588f1505ea210a02ec0031d9e00c41048fd5047a0bfc02e80771bb233d4a12884306f6181430b80cd077e092c0f38049064a12941af424b80063b3c01882091faa08f402e80771bb233d41bd911a83a307446518fb883cf0734038802f03ce466c2a14077805e370c1048fd5047a01740018ecf006201dc1bd824b019a186c339940b1fae11b4206424b847a0bfc03b837b007a0efc192835d1fb214e414540779fa208247ea823d00ba000c7678031005e01dc3088615228a1a841d3846d1fae0cb4385811706ba3f642a284ad04163efa02ec33f00ba3f4211ec2091faa000c7678031005e3f4c1bf823d1bb2092c19e80668497000c76780311faa3f4c1bf823d1bb200bc69b8dc31fa108f61a58cf48413000c7678031153637640de8fd306fe33d4108887483cf37647c28fbf1f6e4cc20d4c02f00860e2417f806f1a86079c2938fd7268204f435181a91e29079e1c4940a837b01bc01781e7067a0d441ad83591fa237647ec94250c06448419684ad037a0e5478a83e304123f5a0f3c1e704230f7c16141e783ce045c6ec41e7844e083c0f38f62841f000c7678103041d079e0de8f1507c63f5c037802f03ce0e54104c5f503f9079e7ed81e703fb04fc7e741e79a8a092a0dec06f005e04ec09e8fcf1fae1c2c1d882090625045e017806680bb0cf4017811700ba0a0208bcfd7067a00bc09e8f1500ce0bd205cc01912a901761ef834b1fa900ce1bd837f064a010c733402b802a00bc2a285391f7e07f47ed400380060f5401580b91019000e0018fd1022e3f54015802f067e00cc34f9163037a3f4c02e8e67284a110202ec3891bcd00ce0018fd100ba079c08b8fd5067e00cc23582b31bb208441d38e6706f650949ec860906be1ac425281f38032103a0f3c02b0eb106f608b8fd5067e06f202ecfd1022e3f5419f802b006611ac017805d05fe0c447e98d4304ee399a02ec3cf077e3f4408b8fd5067e00cc235840d0d5a1a3c890869f27fa3f4c6068461016e0dc2001c047005e09bc0018e6705fa045c015803300ba0dec1bf8fd300de0e4483c81e71fb614e47ec835303e5079e01782531fb215143af8fbe80bb045c7ea834b284a182c35082b50065000e08b8fd5005600bc93e8de707120dec7e9823d1bb20d2c108869f0d3a458c348943300ae01747c280032296079c1b387df04a6140211ec047005e08f2140c0671bb10846015802f1bce045c7ea803308d60d2c05b411780660a04015c02b1cce045c08980c31ec502de1bd83a6805703ec1598dd900563d8c1088f45016e083c1a5854d1fa9083e107836a84230d5c015c2b31bb200ac07d803302163d1409a8f15107e084417a8cf506f60dfc1bb8fd285eb37641a5843910e90ace17a802f0d9e0f22107c02b284a18148a9807718aa04b41bd84c6825f0d4c7ec40c3825a3d12019c033017302d405b83f71e2902863c388f080674d6c1e98fd50636028447683d31faa00cc78a847301710286017834b1bb2011c031403387a63f54017803306920d2c7ec8d1f1bb100ce1e98fd5063600cc7e883f3007f3f5c23688ec80670c6c1e98fd5005e0c9c19f83ad014202d422d847308da3d8c7eb8061007e26dc1fa8dd91cce1cec0a9802b060e03ec0618fd3041e00ca050c0a11e2a04bc7b18135215e3d12050c0a11e2a04bc05ccf63026a345c7a240a187a6011c8ff831b1faa00bc22d847308da3d8c7eb8061007e26dc2338e6702b2084405082b30171116e1e98fd5067e0c6c4764441995237621fbc1351e890ef609a8f14860f0d1417b868328490bd66358f628503104406b411d8c5e04748a3403f807e32e213bc37f20f909be6ec823d86aa018a108cdd90056011c17f82fd1fa63f4443a9447216d083e0238d450171030e17f82fd1fa634dc7e8403380de3f4468983f70e4200cc1bd940a80f3073403c40599a3e00be061802f00b23f447eb846d05023f52061c2111ec602b405480c31cce00bc1078fd6842300bc1b540c3888200be061802f047a084478a423d847a04bc7b1423d805e024c11e8f15026a3d143ca814b057108f6017821184de03fe05f80e4818700bc2b885670ae608f404a8093011e344c7e780ff1cce016c7b180a90b62))))) (q (q (q (ReplayFast.packedGroup 6 0x163420d800d005e1cd46d3402f88364f7c858831b0c0e173400680390ba2179ca09863d02c6004c0bc803b2112023c35180e50066098418c882518b2164c54685f7218e12c438681df0efe15f4127401389520c746d3808f0d450036002841b06bd001620d86070b9e1634009800503da41b40068d2c805737843528e1a801b004c30385cf000a163420d81ed20da02f43c190b104c200ac41240058026181c2e885cd0b1a179c20d90b1000a0a8c00683fb27d242441dc84a900660c74143916f0505003601a83ef0c0e17442e285cd0bce163420d90b104d2038c1308575092a00ac036800d011e025c41d90890456060c4f2402b892a17e2002c02f0c0e179c002802b27be055400983350836181c2f393df1eea1c22017c6070bce0014015841b0b9a0cd400993df0b1a0c6c85885d1056e099413192ab01ae0fec1dc803306320d5411687970c5626bc38440058836181c2e680130ba2173c2e2858d0636179c002802f056e114c01e871126c20c6401989b2805f001400986070ba2173c2e285e70b1a4f7c20d80350f1208d401e9361197a00ba01ec56f2122125435e90c11c4900d630385e708360a1c858402f800a00ac00986070ba217342f3858d08360d54017874d07f608b41dc8032805700ac00281790b1a0c6c12a86070bce106c62c85cd00264f7c2e885cf063200bc1fd83a9077200cc4d489ab019217dc86386a7049e0f1c5774033907a1c4a017c3310c0e17442e285cd0bce163420d90b107de00ba002c0130c0e17342f3841b21624f7c0028e5d063a15bc14387890d7900ae30385e718b20cd49ef831b0066163418d82550026106c85886070bce0adc132845307f60ee4389802a806705243cd815501ae3de43288eae8027004c1f583310b1a106c85886070ba217142e685e7005f0c74250857527320a1c016c83d0c4d004e1f583f308b20cd4199841b2162181c2e885cf0b9a163418d85e727be001472e831906aa0c742b8801308d2503407393e3050e14c40168381151a35ac13387050cee1b34501870d059650448cc87b30a421d5a016d3e305060a8c8d893930df20b54015401386a6181c2e285cd0bce0f7c85883f105fa1e240098319063600bc002802d005208c4143402f89421c42016c0050ce900ae433834710d9004e1a986070bce1e242e885cf0b8a17341ef83f107d60fcc17e92a908f24bbc0d190a1000b125472e4003800600147eb40038056004c7e9800306fe399c021837b00823d8c1e58f450062016c214803c800b01047b1800306f600140098fd306fe399c02183cb1e8a0fcc1de400380623764015833d00063b3c016800500ae182c35083531fb2016c7ea83a708da01647eb402b800a084401a80311bb23f541a5803f006237647ea834b005600d400282fd00823d8c0098fd3000600bc1f588e902a64c84019402b8062376400980050056094c7ed80031d9e00b4017837b00b63f541a580570c161a8429e83a71f7e11b47eb8397221a028202dc211000900d601a802b0026016c251909280b700d422780411ec6344c021838d00b606fc086847b00ba3d1202dc46b006237640208f631a26496c02d8021069644bc23f8fd4806b001401582531fb60bf40098fd3000644440eb8033094a006421e402b9fb200ac00240318166001611380131fa63f449fe868d0c1600c40208f6301f60014733803500063b3c7e482f11bb100c67e880411ec6004c7e980031d9e01d4846803080eb01047b18fd100263f4c0178d1308d601d403b8e6706fe41f419e811680ef18bc1c5811c80eb376443a805b80823d8c0098fd300063b3c01680570c161a841d3837b06fe41cc73340359fa2004c7e982f71e2a016c03c832f006a12ac0a440359fa2004c7e982f71e2a016c03c832f00ee18743488367091e0d949fe833d00ea000c76780b1005e343c6888fdb096613ec5dc8f85006a17bc0b0808908563d12044c0131fa61a441b28427067a00bc87a800f00c501de0098fd31fa23c5402d807927fa0cf417b807500063b3c058802f288a04f409a813b04a23f5c7a28fcf17723e1401a807706ce1a4c2f8815f1a9a3ee203bc02f00d60ec4009807680f3000c76780131fa60bdc01786850d121a448548367288a04f409a813b04a23f5c7a28fcf00d60ec403bcd4d0f0d01d67e880131fa6000c76780319bb200b443a803080b73c541bd80131fa601047b1837f1cce010c1e583f6808304cc02d80771faa3f5c0098fd300063b3c017807508e6399c03483b11fb601e46ec802d0696015c301860b0a7a010c32286a11f7e02dc04491a9008207347dc8f8502be4e4203cc02f1fae01d4733806907623f6c29c8fd906ba01d466b8e6680ef0f947eb4059802a00bc2a285391f7e0e6c7ed4013802606a40de8e66802701647a2801300bb04e47eb401380ba399c1c4807700264b3a03bc30b072601647a2805d1cce00bc689808700ee3d8c08f83750fce0c3409a81371e2a3f3c13a80e480ef030c02cc05d1cce01647eb8393086e3a1a02cc05d1cce016408682e280b30174733836100b20e24317405d80063b3c03b805d1ec501de0018ecf00ee3d14080800480ef0d8403b80591fae001407d93fb00f102ce0178dc280ef000c767800501f604047a2807700f33c5409e8fd7086e1ee4012909c80ef4fec84b908d017a) (ReplayFast.packedGroup 6 0x13c4477851f0a8e1b8c91c80a0807b057c46b82230a16068c0d688ef09c2147c2a386e30dca195436b86c90f7e3a3c1b088b50b1e028433d82a327a2017c01e80ef82f2327c462403d8a323e34077856f0f8e00f20d6c8d711ea02840d1813b02f2057c111874f118906a6287815f0346013c91680a1007622d20d1c8f3009e23d428585e28323088c343418d855e4afa0c4cfb702bd045e2db86af0e2e19dc1548117058905c698485cf1939059e22886ca82bf057c18d831f10de0e84438415f82be21f40838167095d057e439857902ce057c9ef84f110f2001443783a110e2113c216887f08b2161423e41678a1621ea0afc87702be00141d2886e82c30c6c097879e82bf21f40af831f0032041c0bc887f10fa02849a4886a82bf21f438d815f10e200640bc851110fa3d64050415f90ee0e9418c886e82b70a5490640d58bca035201cc587007100c60078030828b13041024143906e1a0209ec4990e9104ee248872c82730c141c886490e2904ce285851c825f0c6c180412d8b7e1f249d94121a612173c3d1411f8aee1ed208ec57b1f1e05ec7804117826634ba086c2230165040e2858ea8820303ac9eb8131097903de386822081c3087c0bd8143251d03562f382a4819b15ec05040c3863e0062058c92b0a3e249a050c0a106360c7c05840bd84461d82050c0bd000a21a405088a10a2222bc2db8d9d115902f605080b191420e8444f40a18162001405040b1814202c42018feb115e0a5c22793df0bca136c27888a910d21acc29180bd0c6a199205ec8af0b6e0084319888081630284058889f000b13dc00240b181423fac14488af1156148428b85b7089e10649ef84db09e205244348d5d0c6602f47ee40a186f6228c45785b7115a15fc050889f01623d8437a87ff115502f60108880816f0a4400b40b38b8619fc16581411eed02c618f836281430c64450408f939a24a2044c049095101e62c2929080ef37ac7f981ab1f2501d68078faf03563822039c9012846218a038cd4d03fd01b62bc857b156d01761b6836e80b7061c00140598a660ac202bc44f1fb9010e6ef86788083467c3e7804919c100fe1a887ce807715ec3fd4039843a0aa4948402f8a16144c55040178072003434d85950026005c0b5816921420fa41f7835e802f005c0a8802f078900e600b802f0b2a08d413f402f80da0054037802f0f4a1d42017c099012e005c0a8852e802f004c0b2801709ba00bc03580151eaa04d47908273026e40a2017c0170922004c0b284dd001a1a6c9b085f8802f004c41b91b9012e05941e24013800a0c6400c802f149200e4492851f091e16e400b89df145a004c18e831b061e28dc2bc803f008224fc64b8361007501061da801914921f9c22586a3281a199c07389fb0eda283a01fca2d1492147c24789df147e00fc49883ab01aa1aec03880730f7e116407386d90dbe1a9c33f83c7074603245228121101e050466c8a188073001418c8019005e29245168013001a16443f4831d099a12440a88215061e171c01c83b5147e29343eb87cb148900be0178319000a00640098591063a12440a887e9042a0c3c26685c700720ee400b8335001a3fe42968b0123a60f740c882bd00823314147877d205101061468cde80731aa4736402f863200640068005005e16fc1da814502921edc01c8c0b040e16546cd403d85aa05c401c402f863200640028145001a00bc0a48038805f0c6400c8005254e249400b8013001a474c83d87b71912302c8ec87c7040e165405685cd0ba6366c18d83d90b2613840174039807200f470f81ab1f6900f60d881ad1ba500e68118dfb035e3e9200bc00506320064009800d276200847c68519063a0c6c2fc848d09222494160803900e200f44c187e7002e00fe3e98a49145a24c428f86970a0500f603887d30372079416a8a49145a2bcc36e869907060d84498803b8746346452240398a324ec40108f8d09220b0400c848d0fa608040dc8017146e15e4524899b1249005e0a2895e801b001400b831900320034009c06d00d2004c01ac5190ee9004e00a806900da47540c487aa801b003418e908b06b60d5400b80051b4e02ac14682910b2a00c400985cd0ba617544ea82ef22061cd2006c00d0c7a005c18c8019000a0c741ad8da7015602a401984d7006a17342e9849f091609ac7cd8ff312e639d201ac4a9249217742ef81988067008439f400d802e0c6400c800502a2369c4928093012a14ac1aa800c805f2a3437786d5151e18cc52489310f7d005e01a803b2112023c3518713012a18ec2f6863d01820544002833d06aa0c6418d830f06b64d6c01c82e9086200bc4928107002e13f407b8e2b1d7204b4750402f951a4224174808f0c7a3ac4006828d0cce43d49f1802f0b021e62017c121028a0db40178ea3006500e6002803b2112023c01a829106364d6c2fc816702b60d5404a863b0bda18f4060815105d210c400689250072031c7b98ef11cfe1e947ff8613201900d60608151007600141aa835b006200d401e9089051e0ba4006403d80760d541ad80310073204c492403580760d541ad8031000a42242f6863b051a357c07c4017802e152a019c4e1127d00c600e802308dd00be217904d1dfa0384742400d8062183448440058836181c858858d0bce0014006915101c60a1a006c00527be)) (q (ReplayFast.packedGroup 6 0xa0a05ac015005a1284414409d802a00b44148493092a0eb484c8021013a0c8c0f8409d8a32128441a40698b7e4a02016c31b0646026c2df802d155a01a418a837680d31a6c02f8801052100b600a83ad082a0c7c18a831b005a17142b485bf193a3e64940805f059a0994387402d8a32105400a8021075a20a484c84a1106a04ba00ac2410ada005403482d6802b0c8c0168241002a44441728cc301a5005604e8241047e15b4010851905ae0c6c3348015094a04dc41e8e730e961d5204ec31f047e0904191866f0ae21654016802107a60f4409587790ada100c20a86250a3205e416b801506f211948f6877f04361fd43f98f3b0fe100b6191809d005a15b401080b50a320c2469f8464816b15b4010802d089a44ba016c021075a173405a84110bd211ec3e882fd005902d62e68021062a189c23282e71a12388a04ec2410ada0b5a04cccd70816018a043c0291a12034a03dd1fd002501b61f4910680af164412f4025a836302c0fd400f81ae45dc6a4809b09a500060af81ff0eee079c2f3858d0b56000425280c90bce16342d584db21c60094007821b014e015c71591a70a16147c2a386e30dca1b24747806d00f5015e1fc9308801f03242f3858d0b56438c05a800f01ca02fc0a1400f816a0264012809d21c638aca2585e70b1a16ac90c863d0042438c0c38c7b001e0bbc88183b90421003e01080a501ca054c0078085010e07ac02b40b5813a00842f3858d004a18f404c90e3016a38ac0509449030e08e42c48c7b01e61b4c2ff8257225e0a8c177838b20e503ce2c680b51c56438c05094491d1e469a04ec0250192438c04e8e2b105a02843c79448813b49143cb40258bce16342d584db21c6027410d80f3004a02d4715882d014203349bd86590c8206cc3c7815d0d6d009604e90e301e603fc90c82d10bce16342d590e323a6039401283b9271a0862079c51901e6429487180fd80460392079c58d016a3fac71585190eea06e40a691a6813b00cc2c690e301e606e407e80b5105a02840bd809d0cb24a1ca24415d819622e207ec0f321c650bc07240f38bce16342d590e301fa03fc06680e5019216340a1882d02ba03cc0504143877207ca07ec5e70b1a16ac05a882d02ba028406680f39cc2136c11d834b01c102d61d683fd07c20fea04cc0c92432179c8718c8b02de066441b819b1816004401180270126027c04280e50286332c4208e2b105a469c05080cd091e149428240018b1a079c87180991916066441b819b1816004401180271012024c04f80e506760ff41ff83a9076a1164042814300020284066884b129e2232042c085010e0084307409983ce02d404c822101e6438c2c681d127a2078407e933307520ed410483ff08b2028435b80cd129e07b207ec0a721c616340e88b890bce003ca2a80850a363452079d0e3243216340e893d11712080411082e10bce16ac079849b042903ce99983b501e603f435b42218b1a179c25285aa842b0ee49a34201a1c616349e885e70b56074425281e08133080404c4209a1c6039204cc1e7013107b64898187117502662f3858d0b5648648718d0105fa026404a839704122e2410a80e507f607b407984a503c20b6c17082d113ce033411080fd07f2459489e422192ba213a10ac3b907f6084605f82188413202402386c4816b16340f393d118f6082417e8211016a45ea108d3d11afa3b54107c34b007108269e8858d21c607446be8ed51da608161a2803883a3074406b420180ce2ab404a881083e7126c1eb41e783fe07cc3bb81e70e6e246c14c88ee83cf1ddc2f3829f03ce15ac08741ff8bce3e620fec7f90ba6010a0f9c777095607f40f981e7853e179c08784570b7e079a0fec7770bce0a7c2b5810f03e71cdc3b740b18a4602c20f3d21921c61f242b0829f12ce017c1698387271d02d605a824926a107962e487f91909078e8c588cc83c319844ad81ab034a3af20efc1ab1f5107660c38b4883a30eb474841bf83c2236a0decc9f119904de81c806b1eb606f47968265026e410a0dec06b026a3d6a082d3610b2a10cc0f18028819b03344668105035b0e9401c4105800a06a2066c1a9019a13dc9ef81a8819b06a42f281bd11a206fc28b8105006e230c06682291105033646a8521019904160df81050351033606688d50b6e06b44d341bf837a0c7c0df88511196234406688d50b6e232413d850b0bee1a9c9dd41bf837a234406688d50b6e06b402588830a4218cc0af41bd80720e8446341ad82be06a42768005007106a646a88d301de23420d1c555031b031c2cd4133a3261caa077c8070afe041c7944039807223c2027c17b0efd00ee289803a807b15ec6e3877f0b86086c0bc8671272e07ea01cc15f007a221c0c6804f116a03bc46b803911e903be07784db007a06a444340ef809e22d40c6815f007a221c3de86e30caa4a1c050404f831a013c0d1815f007a221c26d922d11ae02840ee88c4809f057c01e8887043e068c02780ef11de13c47a388d7045a34d44d340ef807a221c0af87bd0dc61b5c71088c4807b142c0d1803d0bce0a7405080ef050a48b47a384db118a23d447785850fc204ca077c0ef031b148447a40ef81de063447a40ef916a02840af81a30e2e1c6432a86c91d1e23bc077813a831b22d40c688c4807b00f426d815f11ae088c28581a3009e) (ReplayFast.packedGroup 6 0x45a0aec5e9045203cc0b34153853e043a091c107080e48cc091414d8142339c466414388122cd209ec5130a1629aa09dcb370d5d04e64498622826f05e43578135966e327c0cf412b92ae21ba047c747011e12ec73a4129805e101c3c9407399c201ca085c29f042e50b2082c1bd0141031610580c481d7144408440e1966e43244f840c98b2e1502035c06b0019013e289804e81370a8c1d9408da1a61574732402b811a00aa03dc6552316032422b8637053e0f34698814f0712192c1d94071889e026ca184013801a1bd406385770d5e3cac9d3400d801a0c7c0618179001a005406386f70026295c0e5810880270634459818d0a9e15dc0858f8e801b06342c080c70dee249c063859f0dee1d4c19a801300420034063859f080614643918031061e20f40bf4013818e1bdc9418013018e06342a785550b3e1bdc08481790aee17dc863872300e210241a58a9901c228e2038ca85251e21ba009c0c70dee4a0c2bb818d0a9e0e14006801315ca0d1c0988cd88027031c37b8a56801b0034063859f0dee118a006c0c70b3e100c0c685810dee04ac3a98927066a01c400684f30922004c18e807b027a27642538104801b13cc0064071818e1bdc0c685810b3e249c3a9833912320cd4201873702522194075840301ae21040388e96825704a406386f7031a16042cf8927053a17a420185530e6e1d4c19c8919080615dc49588650a161f6c3948459120641a492841298b2e06a2089d36f286d042e86391930346091a084c11f0a9e15648ae4101874a241a07fc6191199005e279801681f33d2c7f982932009009641b802481e7026c37840e38e86167206fc5a90d66175c02140d1989e26e49198c368173034418f80b881a3166c37a8655193e25e404e8b9c8173041c2cd86f50caa327c5d587eb1721029e2e9803c814713843de409d8196093c6b88e988133144c0a39300811f1d1c3c281d31f35023604681a503623fba046c9bd203d022e13080fe80e716447b5405d808e513c18f8047123e028c494850b00ba012ca26405d81420db47bd81a8808f02e402380d301be023c04c889500e603441b680d7011601740498095011a029c1ba80111dc63b240e281cf1db9026602380df011e02e404e88e501c6113414e8519063650c49408c8306460262071c0df122e034c43180a106da04040d440df888a16fc04e88e50bd2037c14e912e81bf3e0c069804700e6240443180a10af624a428685b90b8618b46c38109121a03241d781c1017d034e0238901013a23942f48451029e034c11487e7112a037c16c80a1112a24a407380cd03764fb4336864d103221f206fc0a1013a239414f89290a1a16e448692ed010e039c33893ed0199034e48b80d1121a011c047809d11ca2404494880f08b21ccc38e892c81a3011c48080cf863602fe1d08038808f24a404e88e5008e012c44a850f053e17a428b898b122e0c7c48688392101011e0d481f5008e2254494850f1ef60282023c1f5089e0274472829d0a36011c06b89f7013a2394431891701d650c488f8caa808f146c04e88e5053a07d443180b90bd20c5c1dd943b223e245c0758cab159e011c04c40b9817e431c05c40bf82f202d605a80a081730284494850b0af60dcc49640b5993e0332051c92901422254066878b10f9027649681a910fa0a9c050823b1776225404e890101be218c8ca86770caa0c7c9ed890c813b1444050857b0179021e2bc85c280e300c487a406b8dea15dc8e6406588320002030c415000100d6050918b019900b60f180a080530c6c00a8021075a11540168483006a00a499080d300c201940168455004200a4094808306360eb4990848301a60494888803500e21464248869b05be176c03580bf12aa006425281071eaa04d47904071806a038a032c035002a0a34032802d08aa0084014831b075a4c8424180d3024a00d400a851909f21a6c9d882df03321f7c0af4065875a00a4016845500420c6c990848301a600d400a8061851e1a6c04e402987a6008418d8455005a120c0308035002a00a41478813056e33146fe820f204d00a618a801507a601c422a83ad00ca033c01a831b00521c844589431017100a62c88021005a120c067801507a601c4014831b006a208a038c3ad23fe1e848ed87310b224bba035c01500420eb42c885db048605a43d4406180c2018c051812680cb00541d683d30b7e15844b3805f136e0adc49183fb0e6e11a201ac455063600541d684150b1a4c240008e91006a17142b682b70f4604e402f403588aa4c2400a83ad0b1a105474882fd019e000404385e50f121c8409d8160805b115400a83ad00d634b405a80d1019e044c0858035082a16341fe85e105fa021c01487210b9a00b201ac0b50226033c068806b063600541d680e300ca1644294807121061a6c2ed824302d246fc01a40718042005405a81130216038c032807110260adc0798cc51a7903ce03580b501a2033c2948591022600541d685db048605a40ea407181f2127c0384065816a0f4c035831b10460192071c0150519034e6468063014604aa05ac04b22220c6c3b7409d88aa4c2488887fc810f0084897401d803e0074043402da37e1dd200ac02d016a14640108835002a038c16b40158042146400a802d10520c6c05a809d092a0eb484c85950f5a0f4489782c1044a))) (q (q (ReplayFast.packedGroup 6 0x3cac9d4406980d2171c14f8083040618f403485c7053e020c10180810c521a6c12e85bf05a60f2c02f8acf25ca17ca041c5c700d2393414f80830cd2029c008905881070274041863d160e18f405c85610ad602f4637869b05a21e0420040bd98e6321c2df8007159e11c407688cc814f17242e3866922f2049a034c0690b9216fc31d863d021501a634d81790096029c034805f05a22aa463f90ef029213cc1cc40a7813a028407f8c9f0cba1bfc053812d050a00344aa40a78b7e001c2e2829f05460b4c168870718fe43bc062904523561b6a04ec4510bd250c4114809d0ab6057466b80a703de31fc8779045101d029e04e84510bd208a42ad8cd7286215a47c680a7000216a434d40a780960064069409d8bd208a4025845128621464053809d099a00644bb80f2813b0c6c2289431029e027431e81ef069e31fc8779045082d02e62df92e5090d029e2118000813b0a849d7409b8b2a4d0c2ba4099809a01842cb80391026057c2778ddf051a1a6c04d80990142029c0648425094e13bc0bc809c814f1294030409d902a125ca21884e81330284026803902be01840bc84ef0131026e01c806109d201340bc840906c60266a2188b8809b01846ef8597051a0c7c03084a5020e00e4703834b00c205e405081070b3e1bd432a90c9009a07a43fb8e5680c3030c00c80610096041c01c8099028604e204cc813053e006428b8107092e053c4fb85610ad2001c2f080990a4e203c39b805f08260f7c89b8d1d131213fc26c4099881217f44f44073807210244c2839e80c3006418f81070072018403985b90812167c3ff86f480e700e4083806100e6207c51c407380720064030881300e62d649f3810100e2297a039c039020e202c030c8130032041c455927f0b361bd432a806116aa28d49438a9500e20402030c10724fe166c37a865510260064204881512de24f4943839d00e20e944e040598892001a026c5550afe160c1238ac2808f163c2d6400f807201cc6708936800f016446e8007001e0dec04c876e801f01940264007809a000420c8099009a179c0008047053e018404d8457021e012c28b832127a21a6c2d486fd001e35240c1872722f201f4003895925d9026e04c8bf118310186030804c810f0a840fe405981422464043888d00b2026a043c047039a021c02588f8810f2234023837b122a00a447c89190a1a16e42bd80870282332415480a6810f16e4482850d010e19c432e8047013a0332053c0591175027615082a7014e059a01ec2a70079026e28981611175016602c888d0136013402380af08a2163c34a82a10ff2012c48c809d033e0a9c9ef8a7f09e21f7429182c8813b057c026809b0832011c02689190b6e11442bd810c8137016444680990072011c0258d470132011c0258bf08133001402640599232057c0bd85bd0199013602c804d1026003437f867f01322f7c51e92270262465204cc919009a0164409800d0de6417c2bf929d027e44ea02cc04d1232041c37b919300b215dc54e837280b3013448c8047009600640bc810701424d240268919020e14640238059053e17a40a784970536516202cc047009632645c8404d80b2307c2888bad147e2c249539071009a146402382a100b2307c38285f722be431c04c8be107463144228881d029e026c0794099817a2462026ca9f18ae01345d64059975a011c0258a9f18ae013608c8b08808f06c405c80a111ba016402680470af6057c04c8905089a107c62c810c81330284335885a809b033c00686f50aee013440189b8809b0264006804d0dea15dc4018c36809b031c0269229013a10240bc87230071033e05c8812809b24646b880b915b6033c55c82a9009a27aa067cb3700250266050831f003205e447c810701d5016605c88dd0142244442d8919028e15ec2db80cf00b203440c640598af616dc04c8bad14d201649198b23002a2e72068c5110a160a9c0ce80d1056206cc60f40d1820e315a067c147019e14242858bab04760a9c0b7865702f2467c48940cf8af616dc0a3818d0d5e19dc2718a0680b30aa42db814700b247e205cc0b902660174067800d0dea41c440140b9837202e4099805d123216dc067800d0dea2a740de81a881730344099805d123216dc067800d232641c403880b9221e2bc205cc13300ba0344038801902f224642bf80cf018e02e2068c0d1026641c4067805d001a1bd44018c4e837b04cc02e89190afe033c06380b9037705e406140d1837211ac0d6813300ba033c00686f520e2004c40185130a22033c06880151511034609980d100b906e6099805d123215fc2db80cf018e2cdc72b413382660284066890510b6316411d843f0363142c48a41339ce6033a08cc78b147d033e48c8119026606e460f8b09137606c406580cf187106e608c813313762c240d981b1123106ce065831f187106c62db811902662d74584860118ad04ce05089190afe16dc08c9071036206cc2758a270266443a0d8c1b90362246403881070afe16dc72b850b01a106e648c857f0b6e041c18f81b3803205e472b851115e2510c5a341b1820e24642db888d0a2604648388daa8233000420a84030142216c48288bb047204620d4cfe1186d06964838da90141068e0d08002831b0a9c6644181830e016c2d48ed682df4d140c0871e82cf0a9c1d941618af6) (ReplayFast.packedGroup 6 0x266061809d01da02643b740c38026179c14f82ed05e6026407691010012000485f8e8d0315026600987770026179c14f84570132043a01bc0130bce00da032c065002501a6270818080ab36040538eea809b004c022922d0012179c1368cf9227a0b74076815f009a512c03980c5108101360668013008a33e4916800901ae41240af804d04da03b403480130012000420182bf014201cc10f8d8b1dfa222c02a8537018503b63bb801280d31d74a0d8ee51afe3b8476c81af05263b0474a8d4901e101360a2875c808b004c3bb80130b9648b402680450171013600985e70f1a019c69980f4808b004c91685610ed2004c193804d0b96172400093d107be3244643836108521c0402f942722f22c3c1698069008a31e205cc0b913b102663fc869a807300e46ff8039013240ca075c0130b1616b42e6908f0922005c1a884d5028a3c4a070cdfd1f4e06ac80240dd807240ca069c05f07264e32068c29f00c21762067c22d01ee03e406640578e4a029c8188f51085240b201cc039014e381a00eceb91d7614ec75540159f56083c6e440098026002418d858d082a00541d6879d082a000400a828702e100262c68415000200547cc84f10922015c2e685c50ba21794090832309520074004409b883a083c6bb401580261054067831b0d1613c41638015000208b418f8595075a0c8c18a849b094a4e1c63c861f003e3c3c04d850723ae05c42e8801c819f004c20a80010b2a00541d693df0b5604842e685c50b9e17443d783151fd200748f9812e8193189c2ba40c780f64202061c08d0aae365a006c47701860032062c2ef053a20b410f9017055e0332006c0650019030e00984190e6d02f605e80a7007236fa05ecdb701323df205ccc8100730d0401c40b7867e00e2053c343007102661a680388103139c01c407b880a00e2039c4ed007101c621390f4800f110c003406b886a001a030c44b000d01761da8006809b16fc00340358b960792016c0d70ec500668098f4d08524052006c00d06d9004e02e800d8032004c00a8013001a030c0628012801b0034016801900f60c7c009400d98b2006400686f50caa004c083837d063e00d2016c019002a004a00cc01306360132009c0a1003200b4009806b0a3201840bc81070a160422035c51900c205e4083927f1156166c37a86550212510c1278b550fee032c025896e80c313340304013803200b4009806b00e201844558179020e029c084406b8b7200b400c8013020e142c077806b00e31c8c26e816502a101ae2cb8c111acd00b600c8013020e4f8c035802d05d60eda016c06b0236004c0838577009600b416786f51006271c0918c5c80d7046c9f180190026041c0af806b009600b416786f5106222ac03888cd16c641dc630406ba55a01cc0358aab14c241dc5354073a7c64ab4083889a80e3041c16786f30cbe4ab4919896f138e061c11c825a80d701ac2728a04805b041c16786fb0da205244c48019020e057c2cb80d7051a3bcc71591a7108220cca2540198032004c00686f50caa041c038808100e6100c0a1840700720414466802d01ba09149ed83c1137e3e244e04081801a1bd400c80710caa15dc4018ba3234e462a039c00d0dea006403881070aee205403993e320de1aba039c00d0dea00640388f5f01de469a038d3e30aee04ea00cd3e30032003437a857711261aba00cd3e3001a1bd432a8577009604dc00c4035803205e409a4029812a044a009c013063e00a401a92830026057c2bb80710dea195435785590b722aac9478b1880e3041c006859b0b3e0c642a78072806b004c0388813001a1bd40838081002601c4409800d0dea195405e8029009615dc8378b370106032c01a408390063122009c013013200640bc80290106230405f4099802611142df88132862006487e881308760262009c01902f200a40af8c59002602e428880b71d522b0a05bc511016d02e65a68103186102de083811e8107003437a865515f2327c5cd4013801a1bd401485770026200c61840138a22004a03dd29b002501ae28f877a805301ac01481070dee1bd432a815f1e5604f459b937b01723c5c285884880d701ac038801902f2041c37b86f50caa04d4795406b820e15fc2db8e570052041c37b86ff0cfe1bd431b8655166e142c041806b00f602e444e88da80f7067c18f8ba280d7041c37b86ff0cfe00a42858083166e1bd432a81c927b600e418c819e8053057c035807b016e00e404e801902f2041c06488ab018e4d2420480291745032600c817903220e8456b934916dd031e08380c707422f32063c6f70dfe19fc75b9226816f01ec04e881300d600642cb809d094a02da03dc06b02be2a346cf406b863200e40358513055501ae07d804b018e041c37b86f500d617a414f814f053629ac03d88aa80d7001c08386f70de6417c40980c9253a29c4035923b0279032622e8006818f16fc08386f70de6417c37a865502be145c0638813092e03242bf913b27ce09344a240c9929622ac9bd897e818f0c6422280c70f8a0c84064849b23c6199a064c517088a12a4924856f0ac64f3c1e18620818f0ed46a485bf0b2a346485086b8817b0c5c05e40c5809247fc2df831b009a352487e861e817b005402640b98376327a053c12901c1020e49e89cb12fe1f8c4c84037806e001a040c5770d5e)) (q (ReplayFast.packedGroup 6 0xfbc2ba40378252120422880ba8057015c0798037003a0044031804102be00ac05b81a6808300dc02b80f30022007403184a50081015e01b801d0022018c24a80270046007c0bf80570c4e05dc0e1810b008301040af4037803a004403192c70a2e009c2ee816502da013402b818f021600540968263006e145c39e844f09020564069870b0b4e424a01bd2c70a2e1774026801100ae0074031816502da063c085801504c601ac01b407583021e44066406b835a248446682a7020100560a4812302e203b40af80150faa01d45158077131201ac0e7807b008d0196032813280d7083c6f74057803a0044031810f029e00de01b820f016e382a01bce0d014e40fa00ec01d00222ab2019c8cd014224e44a4937d023d00a610780b71bfd00760138095006604fc9c68083067600a40498023003e0044004812100aa1bb40b2816b214205fc296805d01e601c403580db003a1d740398651006d00760a38805003900ce041807d012a00cc0088027003e189c09180230d4604fc9c6857501520cec39a805d04d20fb40388e9b00ad00ce2528011004e007c03e86270246008c3518095027e4e342ba8093001200a40bb80d900ba01c401980f3031a05f4223809b014203340818861032a2192019c093038e00cc03f817c80fb02a404180950046009c19d812100f902a6004812900521cf496340a5830605740a2807b0cb5020e02680950126020c296800a8107019409b407d81ca1cd2035c573025e17442e785c5024a049c03e87c0805302542448028808b1d3401580d500f60512014c027012a00a419d804d008901260d68920808b009c04a802921560cec011801f0022020c26885cd0bb900a605480a50052048409780090b9e173437692c70bba01241c7402980d6025400484a30022007c01186a3258e0294014802702421cd407e86270aea041c022805c80d7013404a80930152002425184a50022007c01186a3258e029401480ad004e04a4849844f09023a6c013801f002201ac0378123019101be0cd806503110106020865a80930bfc024806f094a128405c80090242015410a9127025e19bc0bf90a101e6017474d935b027a02f40b18147014200043ae81ad1b51000600081be819f00040674029800200a2023c00114dd004e02380128177000405d41a3800225ea071c0e300250246000809081bf037c009419f9f32004a0cec0010909035606a801281ef000407b40b38166004a0bec17d00250646000872e831b0004360418b80021baa0c3d0b10025060e00087028303000438641758f86004a0b8c6630025059e2ce801282c306dc009415d80020a920acc0010d8d055e0008bbc815f02bc00941558606004a0a9c0011c9105460008770829f000425f414b800229620a3c0010f35051600087a6828700043c441418002504209fc00126dd04f60008e928277475c00941398002333a09bd08f002504d620d8012826716cc009412f8b56004a096c5a5002504a62f280128247163c00941218b1a004a08fc0011319046e00088da823300045e5411380020ae2087c001056d0436000815682170004119410980020aea083c00102a9041600088d88207000442941018002237a07fc00111c503ee00088e681f3000447040f589ea004a079c001045903be2d4801281db16bc00940d18002274a063c001110902662d180128107426c009406989ee004a032c001050d0166000815880ab4f7c0094051804200041c08024809b13c400940459d36076a01fc511018d00160028012806f413482882051c3d006e009815f000a00dc278803f0035010605b8050807f000446d890f00770a9c066403780264f7c0d689068037004c00280730002236c8ca86770446262433d85c10a16020c8f48c44801b004c00081d70f610006004800d000223dc03283a3120d0006009800100aa16a402285e702a6004c28b8055050a003400488b902be02842bd803700b216ec01d888b003605e4921865d0b86142c48540378026000402a85a9009900369f180a10012010400680cb00d200dc4d781a4806f026428c8069006e03440098055050a22dc28c803f11fa1624050823907560004201855f091e23fa068c0130132146401b800108061444840409980d20104006815f01420264027c04f01990266444888e80d3004c02a804102be00042d480450bce01a40a980130012015414280a1289600ec4164069808201a4050801b02f21dfc066406980120284289850b00d205d48d240698026000402a85a9008a00242f38153105901060098055050a0104289850b00d229840098509000201542d480450142100c2f3815b01a22a3402c804d95360132034c01300aa002400085a9008a142482484030142142c288809902b6018406b8059050a4ec401f8199185601a41b440998026028400084030132016490386ab0cba093c0bc801b8026015400085a90bce0c6400d4099802601541428b4a8083004c0008403011a028201fc01300aa0a14004804100260154142803f0001015600987770026057c00480990002106402a80c3835a069202ac0130132002406b800101864f446c08cb50bce16342d6805507b63404252809f1d86366c0d140c583ae004a061c76b0025026600980c30132052c0a7829f0bce13dc033869b021e1dba061d2050025027603883b91ddd) (q (ReplayFast.packedGroup 6 0x3a008c009023601ec00e8100801b004400480a10002046c06580130016000c00284ab01ae003400a852301f50036004800d0236032c28c807b004204040218b890cca0414288866a8023040c000c01902be000c002801700020044025876e8023004412c885c8003146400280130002007400d8864803b12ac05781490162322200bc15f00060064050857b00120034009800b000a005c00d88651242243c02580350d96240c01f8060803700ec8f440178026002c26d8519000a000464280af0446005c43040198142057c2bd801309b6088c00b892b02de033200bc50b002d000e00c8897014200640af817b0a26000c0508659048e156489540038bf6000c495401982be148c00c8181007601e200cc01309b6148c2db80a10af618cc063400d801a004a00bc5b90a3e1b9a00ac1491df5004e02a80150026142c49540138012004c00a80171fd6057c11193a9250a05040258903000a02fa00bc0a1112e013c0af4015801200542db80a100263fac07b80171b8e04c494240179126005600980150012028448e8017145e012c06b8107234e054c29f8eb8802f008428c85b7007a033200ac0090b6e3fac290850b02be0014039933a8027004c05080cd00aa002400a81050096055c7bd850b01fd00561d1810080270024063851301f616dc7f580a10b8619740af817b01690046004801a801f06b405f81188003037c000400d825a0002005c0ef0001001e05081cd000e057c005821d01ae03cc658811c8017001c0af80a101f616dc08e4007801620148d380a103ba0332001c51f01450006062800f000600040918007009a00341f38f6a801f000c000800d04f2013400a400d8006000402680170022003c001803909960032008c011001e1a6c00180190026000400e8271092200040368006803b000409180070c720f9c26c40138006004400c804d0002048c13e93bd00264c4c2e68143066e022435a4019800601340088003003200040918773000d0066001800f000e132c09a80388023001c09a8010802b000408981390326044492b40118002003c34d8003000e005401c80111c960f9c92b81390221004600a800f002200e200ac04d000500461ed8006801f001c09a80030002048c00381670922013407185cd0b8a0224060885f001e1d9c28a400d800e100c00480d7005a06b40508907034a023429a8ef28007000c0068007026a052470481ad0991000e0af80e9000e04d400183e70022334a001c007026a029c0298039094612947d48019034203cc02880028023000404f809102c1003e004800e8003057c0628011014200040718179124204040fb88bc802300040d680f501d500060038135018a000400880032006302ca0480148003057c0008457001a1a6c003810f003a322c605819b106e06643dd809f01c2009c19d815102960204047838d01ba02642ec8115019d007602580f30fbe12947db4015835a05744a94011817e04ac0d681d91845003654d800680030024062801102aa030c0aa8073000e048406b8403001a32d47788001009a068c05081ad117a056c02d805d2805004606280d7020e20140a38eac8017055c0504007827617342e8800b0022001c0ba8024800f002c008941b030e031400480f302aa005400e807b094a001c00f808f008e02dc8034007898a001c0cc401f99ae00a200ec00b01e60044a0d801d1cfa445c9ae401d830e002c00884c1207603cc805801d003e03442908cbe803f03cc005900b030e0044260903b002a15e400e85370446045c4e74015801203144838155035900460aa81750022002c0048007032d00460088031001604ec2e885c50b9a048404b8207046e0834138801f002a32f40fd401f812605540334015802208dc09d800b041a09c410985c5024200542ba82ad00ba02740674015801608341038193030e0024034849d00290046005813b0b8a061c09084c5002209c41f78d9b0aea027c23a4011830e002c262813b0b8a00440b0809f1a0100461098112801705549e8800b030e12940c4400b82aa04ec008818b02ea002a008c18b002100760c38069018a012200cc1df200d00460558c8f19ae0642005c00b1c06029c669902e8017083c05b8cd31bfd001e013802b0082007c4be800701160312003c02b004e01049c28011003e4f8c0b981690ae6002c19d809f0212066c0909133033a062c00e8063004602940198019035a241c2bc8006803322c40be4007919a028401785c30efe19c40a693ef01ce001c00c81cf008d00ce03180db01e20434042809b1eea07e4019401f806e002c020802b004e0cec04f819b0316007400880630046007c022817f00dd011624a81c7094a05da01bc00b0056009c020833b013e04240cd818b003a0044031803700c90106005801d0022018c026819f2762173407985dd021e00de022815e8017004424a8027003e048c3138037025e17342e285dd0aea0104005876502720a0a020c037024604bc2e685dd0022009c00f8627005612548998057008100de0088027003e189c091802b003a125401184db009a0cec9c29133013e062c01b805700be01042ba81851dfe05b402e807101b201647f5806b00ea012c0be407582be4f8c07b88930032170c03a8643041e06d2035c063010a026c0d6885c80af00ac013809106750106091828300be) (ReplayFast.packedGroup 2 0x140068013009a02840af800101f2249c1118007017e23f402580cd00060022003c001124e16dc050815f01f2088c009800b0af62244289800708a202ca006c013009a00040d6891a8013152421040078012001a001c0091c550006009800b0006003402580050002021c0088035015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32988 : (runProg 6 (evenMask 217) (s32988,get4 s32988 0) p32988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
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
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h15 h28 h30 h40 h46 h56 h64 h76 h84 h90 h93 h98 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u34 := (R u98 Z1712 98)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s32988 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4456 u117 117),Z7659,(R u1 Z6 1)⟩,⟨Z1127,(R (R Z5103 u84 84) u93 93),Z1127,Z1127⟩,⟨(R u107 Z2241 107),Z5680,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3341,(R Z6842 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z290,(R (R (R Z4768 u12 12) u76 76) u90 90),Z290,Z290⟩,⟨Z1392,(R Z5254 u117 117),Z1392,Z1392⟩,⟨(R Z2501 u104 104),Z5980,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3620,Z7005,Z3620,Z3620⟩⟩,⟨⟨Z657,(R (R Z4857 u12 12) u76 76),Z657,Z657⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5378 u90 90) u117 117),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2735,Z6356,Z2735,Z2735⟩,⟨Z3866,(R Z7178 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u114 Z909 114),(R Z4977 u93 93),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1934,(R Z5522 u93 93),Z1934,Z1934⟩,⟨(R u57 Z3020 57),(R Z6738 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4124 u84 84),Z7489,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4564,Z7729,(R u65 Z30 65)⟩,⟨(R u56 Z1197 56),(R Z5133 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2282,(R Z5731 u127 127),Z2282,Z2282⟩,⟨Z3428,Z6884,Z3428,Z3428⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u126 Z1546 126),(R Z5294 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u114 (R u98 Z2596 98) 114),Z6056,(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩,⟨Z3696,Z7066,Z3696,Z3696⟩⟩,⟨⟨Z699,(R (R (R Z4888 u12 12) u76 76) u127 127),Z699,Z699⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z5421 u93 93),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨(R u56 Z2827 56),(R Z6456 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7255 u28 28),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨Z973,Z5005,Z973,Z973⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5546 u93 93),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3102,Z6762,Z3102,Z3102⟩,⟨(R Z4192 u90 90),Z7518,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4708 u127 127),Z7791,(R u65 Z67 65)⟩,⟨(R u121 Z1277 121),(R Z5173 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2346,Z5772,Z2346,Z2346⟩,⟨Z3512,Z6919,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1614,(R Z5325 u90 90),Z1614,Z1614⟩,⟨Z2646,Z6192,Z2646,Z2646⟩,⟨Z3756,Z7084,Z3756,Z3756⟩⟩,⟨⟨Z758,(R (R Z4920 u84 84) u127 127),Z758,Z758⟩,⟨(R u40 Z1824 40),(R Z5450 u117 117),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u56 Z2891 56),(R Z6548 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨(R (R Z4010 u12 12) u76 76),Z7308,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5038 u117 117),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2140,Z5588,Z2140,Z2140⟩,⟨(R u62 Z3188 62),Z6792,(R u62 Z3188 62),(R u62 Z3188 62)⟩,⟨(R (R Z4300 u90 90) u117 117),Z7579,(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1370,(R Z5218 u117 117),Z1370,Z1370⟩,⟨(R u107 Z2428 107),(R (R Z5849 u117 117) u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3574,Z6955,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),(R (R Z4833 u12 12) u76 76),(R (R (R Z517 u3 3) u12 12) u43 43),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨Z1649,(R (R Z5348 u90 90) u117 117),Z1649,Z1649⟩,⟨(R u56 Z2673 56),Z6260,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3823,Z7119,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z819 1),Z4953,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1871,Z5489,Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6713,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4060 u90 90),Z7412,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨Z1103,(R (R Z5072 u84 84) u127 127),Z1103,Z1103⟩,⟨(R u107 Z2221 107),Z5630,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3234 u64 64),Z6814,(R Z3234 u64 64),(R Z3234 u64 64)⟩,⟨(R Z4366 u127 127),Z7612,(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4468 u127 127),(R Z7691 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1163 71),(R (R Z5108 u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,(R Z5692 u127 127),Z2256,Z2256⟩,⟨Z3355,(R Z6847 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z296,(R (R Z4773 u12 12) u76 76),Z296,Z296⟩,⟨(R (R Z1442 u84 84) u90 90),Z5260,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2505 u104 104),Z5996,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3647,(R Z7043 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4863 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5395 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2772,Z6400,Z2772,Z2772⟩,⟨Z3875,Z7185,Z3875,Z3875⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z4981,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u98 Z1957 98),(R (R Z5528 u93 93) u117 117),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3033 57),Z6745,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4136 u84 84) u93 93),Z7494,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4584,(R Z7739 u28 28),(R u65 Z34 65)⟩,⟨Z1222,(R Z5141 u84 84),Z1222,Z1222⟩,⟨Z2310,(R Z5737 u127 127),Z2310,Z2310⟩,⟨Z3454,Z6888,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1560,(R Z5308 u117 117),Z1560,Z1560⟩,⟨(R (R u114 Z2608 114) u122 122),Z6104,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3713,Z7070,Z3713,Z3713⟩⟩,⟨⟨Z703,(R (R (R Z4899 u12 12) u76 76) u117 117),Z703,Z703⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R Z5427 u93 93) u117 117),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6492,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R (R Z3984 u12 12) u76 76),Z7274,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨Z980,(R Z5011 u127 127),Z980,Z980⟩,⟨Z2083,(R Z5559 u93 93),Z2083,Z2083⟩,⟨Z3117,Z6772,Z3117,Z3117⟩,⟨Z4246,(R Z7524 u28 28),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4733 u12 12) u76 76) u84 84),Z7827,(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5188 u84 84) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),(R (R Z5785 u117 117) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,Z6925,Z3521,Z3521⟩⟩,⟨⟨Z440,(R (R (R Z4816 u12 12) u76 76) u93 93),Z440,Z440⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5329 u90 90) u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2655,Z6220,Z2655,Z2655⟩,⟨Z3763,Z7089,Z3763,Z3763⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z4930,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u40 Z1835 40),Z5457,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u57 Z2933 57),Z6580,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7333 u28 28),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5050 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2162 u34 34) u46 46),Z5598,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R u126 Z3198 126),(R Z6796 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R (R Z4312 u90 90) u127 127),Z7585,(R (R Z4312 u90 90) u127 127),(R (R Z4312 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1375,(R Z5227 u93 93),Z1375,Z1375⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5871 u117 117) u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3591,Z6964,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4838 u12 12) u76 76),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1653,(R Z5356 u90 90),Z1653,Z1653⟩,⟨(R u56 Z2683 56),Z6284,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3830,(R Z7128 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z845 65),Z4958,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1895 u5 5) u39 39),(R (R Z5505 u117 117) u127 127),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u121 Z2958 121),Z6717,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4076,Z7437,Z4076,Z4076⟩⟩,⟨⟨Z1110,(R (R Z5078 u84 84) u90 90),Z1110,Z1110⟩,⟨(R u107 Z2225 107),(R Z5646 u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3306 126),Z6818,(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R Z4392 u93 93),Z7617,(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4508,Z7698,(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2269 107),(R Z5707 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3375,Z6855,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4779 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5267 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6020,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3663,Z7055,Z3663,Z3663⟩⟩,⟨⟨Z682,(R (R Z4876 u12 12) u76 76),Z682,Z682⟩,⟨(R u98 Z1743 98),(R Z5401 u90 90),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6411 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3879,Z7204,Z3879,Z3879⟩⟩,⟨⟨Z958,(R Z4987 u117 117),Z958,Z958⟩,⟨(R u71 Z2016 71),(R Z5534 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6749,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R Z4146 u84 84),Z7501,(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4656,(R Z7751 u28 28),(R u1 Z40 1)⟩,⟨(R Z1232 u120 120),(R Z5150 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2319 u46 46),(R (R Z5749 u117 117) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3488,Z6892,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u15 Z1569 15),(R Z5314 u90 90),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2623,Z6127,Z2623,Z2623⟩,⟨Z3729,Z7075,Z3729,Z3729⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R Z4907 u84 84) u93 93),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u107 Z1793 107),Z5433,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6512,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z3992 u12 12) u76 76),Z7294,(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨Z989,Z5019,Z989,Z989⟩,⟨(R u121 Z2117 121),(R Z5567 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3121 u122 122),Z6780,(R Z3121 u122 122),(R Z3121 u122 122)⟩,⟨(R Z4262 u90 90),Z7548,(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4737 u12 12) u76 76) u93 93),Z7851,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1341,(R Z5196 u90 90),Z1341,Z1341⟩,⟨(R u126 Z2390 126),Z5821,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,Z6933,Z3547,Z3547⟩⟩,⟨⟨Z484,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z484,Z484⟩,⟨Z1637,(R (R Z5338 u90 90) u93 93),Z1637,Z1637⟩,⟨Z2661,Z6236,Z2661,Z2661⟩,⟨Z3789,Z7098,Z3789,Z3789⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4940 u90 90),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u98 Z1846 98),Z5466,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u57 Z2939 57),Z6600,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7355 u28 28),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨Z1079,(R (R Z5059 u84 84) u93 93),Z1079,Z1079⟩,⟨(R u98 Z2173 98),Z5609,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u126 Z3203 126),Z6804,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨Z4332,(R Z7590 u28 28),Z4332,Z4332⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4757 u12 12) u76 76) u84 84),Z247,Z247⟩,⟨Z1381,(R Z5243 u117 117),Z1381,Z1381⟩,⟨(R u40 Z2463 40),Z5956,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3596,Z6978,Z3596,Z3596⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z4845 u12 12) u76 76) u117 117),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1657,(R Z5365 u90 90),Z1657,Z1657⟩,⟨(R u114 Z2694 114),Z6304,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3854,(R Z7135 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z853 65),Z4964,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R Z5511 u93 93),Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z6724,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4092,(R Z7449 u28 28),Z4092,Z4092⟩⟩,⟨⟨Z1116,(R (R Z5088 u84 84) u93 93),Z1116,Z1116⟩,⟨(R u107 Z2232 107),Z5655,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3321,Z6830,Z3321,Z3321⟩,⟨(R (R Z4408 u93 93) u117 117),Z7632,(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4536,Z7714,(R u65 Z26 65)⟩,⟨Z1177,(R Z5125 u84 84),Z1177,Z1177⟩,⟨(R u107 Z2274 107),Z5725,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3415,Z6868,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1471 u30 30),(R Z5276 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2548 121),Z6036,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,Z7059,Z3677,Z3677⟩⟩,⟨⟨Z690,(R (R (R Z4882 u12 12) u76 76) u127 127),Z690,Z690⟩,⟨(R u114 (R u98 Z1750 98) 114),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6440,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3883,(R Z7238 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R Z967 u84 84),Z4992,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5540 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3092 u64 64),(R Z6754 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R Z4182 u84 84),Z7510,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4672 u127 127),(R Z7764 u28 28),(R u65 Z63 65)⟩,⟨(R u57 Z1239 57),(R (R Z5156 u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,Z5766,Z2339,Z2339⟩,⟨Z3500,Z6898,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4803 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5319 u90 90),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2640,Z6168,Z2640,Z2640⟩,⟨Z3737,Z7080,Z3737,Z3737⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z4914 u84 84),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u107 Z1808 107),Z5441,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6533 u28 28),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,⟨(R (R Z4002 u12 12) u76 76),Z7300,(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨Z1023,(R Z5032 u117 117),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5577 u93 93) u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6787,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4286 u90 90),(R Z7568 u28 28),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R Z4741 u12 12) u76 76),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R Z1364 u28 28),(R Z5208 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R (R Z5834 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3568,Z6939,Z3568,Z3568⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4827 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1641,(R Z5342 u90 90),Z1641,Z1641⟩,⟨Z2665,Z6248,Z2665,Z2665⟩,⟨Z3805,Z7107,Z3805,Z3805⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4947 u90 90),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u98 Z1858 98),(R Z5472 u127 127),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u57 Z2944 57),Z6668,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R (R Z4048 u12 12) u76 76) u127 127),Z7367,(R (R (R Z4048 u12 12) u76 76) u127 127),(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩,⟨⟨Z1088,(R Z5065 u84 84),Z1088,Z1088⟩,⟨(R u107 Z2216 107),Z5615,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z6808 u28 28),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩,⟨Z4350,(R Z7595 u28 28),Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1388,Z5248,Z1388,Z1388⟩,⟨Z2487,Z5964,Z2487,Z2487⟩,⟨Z3616,Z6990,Z3616,Z3616⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4851 u12 12) u76 76),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u1 Z1674 1),(R (R Z5372 u90 90) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6340,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3861,Z7156,Z3861,Z3861⟩⟩,⟨⟨Z864,(R Z4971 u93 93),Z864,Z864⟩,⟨(R Z1923 u117 117),(R (R Z5517 u93 93) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6733,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4114,Z7460,Z4114,Z4114⟩⟩,⟨⟨Z1123,(R Z5095 u84 84),Z1123,Z1123⟩,⟨(R u107 Z2237 107),(R Z5662 u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3333,Z6837,Z3333,Z3333⟩,⟨Z4440,Z7641,Z4440,Z4440⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4462,Z7672,(R u1 Z7 1)⟩,⟨Z1128,(R (R Z5104 u84 84) u93 93),Z1128,Z1128⟩,⟨Z2242,(R Z5686 u127 127),Z2242,Z2242⟩,⟨Z3351,(R Z6844 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z293,(R (R (R Z4770 u12 12) u76 76) u93 93),Z293,Z293⟩,⟨Z1393,Z5256,Z1393,Z1393⟩,⟨(R Z2502 u104 104),Z5984,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3642,Z7018,Z3642,Z3642⟩⟩,⟨⟨Z663,(R (R (R Z4858 u12 12) u76 76) u127 127),Z663,Z663⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5380 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2740,Z6360,Z2740,Z2740⟩,⟨Z3868,Z7179,Z3868,Z3868⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4978 u93 93) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1949 u34 34) u46 46),(R Z5524 u93 93),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u57 Z3022 57),Z6739,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7490,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4570,Z7732,(R u65 Z31 65)⟩,⟨(R u56 Z1200 56),(R (R Z5134 u84 84) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2285,Z5733,Z2285,Z2285⟩,⟨Z3430,Z6885,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨(R u114 (R u98 Z2598 98) 114),Z6060,(R u114 (R u98 Z2598 98) 114),(R u114 (R u98 Z2598 98) 114)⟩,⟨Z3707,Z7067,Z3707,Z3707⟩⟩,⟨⟨Z700,(R (R (R Z4894 u12 12) u76 76) u117 117),Z700,Z700⟩,⟨(R u114 (R u98 Z1758 98) 114),(R Z5423 u93 93),(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u56 Z2830 56),Z6460,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R (R Z3976 u12 12) u76 76),Z7261,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨Z974,Z5007,Z974,Z974⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z5547 u93 93) u117 117),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3114,Z6764,Z3114,Z3114⟩,⟨(R Z4200 u93 93),Z7520,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4714 u117 117),Z7792,(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5174 u84 84) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2347,(R Z5773 u127 127),Z2347,Z2347⟩,⟨Z3515,Z6920,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5326 u90 90) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2647,(R Z6195 u28 28),Z2647,Z2647⟩,⟨Z3759,(R Z7085 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z761 15),Z4922,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1825 40),(R Z5453 u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u56 (R u40 Z2894 40) 56),(R Z6560 u28 28),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,⟨(R (R Z4012 u12 12) u76 76),Z7309,(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨Z1050,Z5040,Z1050,Z1050⟩,⟨(R (R Z2157 u34 34) u46 46),Z5591,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6793,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨(R Z4306 u90 90),Z7581,(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4749 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1372,(R Z5221 u127 127),Z1372,Z1372⟩,⟨Z2429,(R Z5852 u127 127),Z2429,Z2429⟩,⟨Z3575,Z6957,Z3575,Z3575⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1650,(R Z5350 u90 90),Z1650,Z1650⟩,⟨Z2674,Z6268,Z2674,Z2674⟩,⟨Z3827,Z7122,Z3827,Z3827⟩⟩,⟨⟨(R u1 Z823 1),Z4954,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R Z5490 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z6714,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4064,(R Z7413 u28 28),Z4064,Z4064⟩⟩,⟨⟨Z1104,(R (R Z5073 u84 84) u90 90),Z1104,Z1104⟩,⟨(R u107 Z2222 107),(R Z5631 u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3235 u64 64),Z6815,(R Z3235 u64 64),(R Z3235 u64 64)⟩,⟨(R Z4372 u93 93),Z7614,(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4494,(R Z7693 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z1165 71),(R (R Z5110 u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,(R Z5698 u117 117),Z2259,Z2259⟩,⟨Z3359,Z6849,Z3359,Z3359⟩⟩,⟨⟨Z297,(R (R Z4774 u12 12) u76 76),Z297,Z297⟩,⟨(R (R Z1443 u76 76) u90 90),Z5263,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2506 u104 104),Z6004,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3649,Z7049,Z3649,Z3649⟩⟩,⟨⟨Z679,(R (R (R Z4864 u12 12) u76 76) u117 117),Z679,Z679⟩,⟨(R u65 Z1703 65),(R (R Z5396 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6404,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3876,Z7195,Z3876,Z3876⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z4983,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u98 Z1968 98),(R Z5530 u93 93),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z3046 121),Z6746,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4138 u84 84),Z7497,(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4624,(R Z7740 u28 28),(R u1 Z36 1)⟩,⟨(R Z1229 u84 84),(R (R Z5144 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,(R Z5743 u117 117),Z2313,Z2313⟩,⟨Z3456,Z6889,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u15 Z1563 15),(R (R Z5309 u117 117) u127 127),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨Z2613,Z6108,Z2613,Z2613⟩,⟨Z3715,Z7071,Z3715,Z3715⟩⟩,⟨⟨Z704,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z704,Z704⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5429 u93 93),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6496 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R (R (R Z3986 u12 12) u76 76) u90 90),Z7276,(R (R (R Z3986 u12 12) u76 76) u90 90),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩,⟨⟨Z982,Z5013,Z982,Z982⟩,⟨(R u57 Z2089 57),(R (R Z5562 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3118 u122 122),Z6775,(R Z3118 u122 122),(R Z3118 u122 122)⟩,⟨Z4248,(R Z7527 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4734 u12 12) u76 76),Z7828,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2384 126),(R Z5788 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,Z6926,Z3524,Z3524⟩⟩,⟨⟨Z459,(R (R (R Z4818 u12 12) u76 76) u93 93),Z459,Z459⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5330 u90 90) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6224,Z2658,Z2658⟩,⟨Z3764,Z7093,Z3764,Z3764⟩⟩,⟨⟨Z798,(R Z4933 u117 117),Z798,Z798⟩,⟨(R u40 Z1836 40),(R Z5460 u117 117),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z2935 57),Z6588,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z4024 u12 12) u76 76),(R Z7343 u28 28),(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5053 u117 117) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u98 Z2164 98),Z5601,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u126 Z3199 126),Z6797,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4316 u93 93),Z7586,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1376,(R (R Z5231 u93 93) u117 117),Z1376,Z1376⟩,⟨Z2454,Z5890,Z2454,Z2454⟩,⟨Z3593,Z6969,Z3593,Z3593⟩⟩,⟨⟨Z609,(R (R Z4839 u12 12) u76 76),Z609,Z609⟩,⟨Z1654,(R Z5358 u90 90),Z1654,Z1654⟩,⟨(R u56 Z2684 56),Z6288,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3833,(R Z7130 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z847 65),Z4959,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5508 u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2959 121),Z6718,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4080,Z7442,Z4080,Z4080⟩⟩,⟨⟨Z1112,(R (R Z5080 u84 84) u90 90),Z1112,Z1112⟩,⟨(R u107 Z2226 107),(R Z5648 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6819 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,⟨(R Z4402 u93 93),Z7621,(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4510 u127 127),Z7699,(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),(R Z5117 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2270 107),(R Z5713 u117 117),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3378,Z6865,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1461,Z5270,Z1461,Z1461⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6024,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3665,Z7056,Z3665,Z3665⟩⟩,⟨⟨Z683,(R (R Z4878 u12 12) u76 76),Z683,Z683⟩,⟨(R u114 (R u98 Z1744 98) 114),(R (R Z5402 u90 90) u127 127),(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6412 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3880,Z7208,Z3880,Z3880⟩⟩,⟨⟨Z961,Z4989,Z961,Z961⟩,⟨(R u71 Z2018 71),(R Z5535 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),Z6750,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4162 u84 84),(R Z7502 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4660 u117 117),(R Z7752 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5152 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2320 u46 46),(R Z5752 u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3489,Z6894,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4800 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1584,(R Z5315 u90 90),Z1584,Z1584⟩,⟨Z2630,(R Z6131 u28 28),Z2630,Z2630⟩,⟨Z3732,Z7076,Z3732,Z3732⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R Z4909 u84 84),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u107 Z1796 107),Z5436,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2879 56),Z6524,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨(R (R (R Z3994 u12 12) u76 76) u93 93),Z7295,(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩,⟨⟨(R Z992 u28 28),(R Z5020 u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z5568 u93 93) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3123 u122 122),Z6782,(R Z3123 u122 122),(R Z3123 u122 122)⟩,⟨(R Z4266 u90 90),Z7563,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4738 u12 12) u76 76),Z141,Z141⟩,⟨Z1358,(R Z5197 u90 90),Z1358,Z1358⟩,⟨(R u126 Z2391 126),(R Z5828 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,Z6934,Z3563,Z3563⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4824 u12 12) u76 76) u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1638,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1638,Z1638⟩,⟨Z2662,Z6240,Z2662,Z2662⟩,⟨Z3792,Z7100,Z3792,Z3792⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4941 u90 90),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u98 Z1847 98),Z5468,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u57 Z2940 57),Z6632,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7358 u28 28),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨Z1082,(R Z5060 u84 84),Z1082,Z1082⟩,⟨(R u98 Z2177 98),Z5610,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u126 Z3207 126),Z6805,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4340,(R Z7591 u28 28),Z4340,Z4340⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4758 u12 12) u76 76) u84 84),Z267,Z267⟩,⟨Z1384,Z5245,Z1384,Z1384⟩,⟨(R u40 Z2472 40),Z5960,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3613,Z6980,Z3613,Z3613⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4847 u12 12) u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1658,(R Z5366 u90 90),Z1658,Z1658⟩,⟨(R u114 Z2695 114),(R Z6312 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3858,(R Z7136 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z854 65),(R Z4965 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),(R Z5513 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z6729,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4094,(R Z7451 u28 28),Z4094,Z4094⟩⟩,⟨⟨Z1118,(R Z5089 u84 84),Z1118,Z1118⟩,⟨(R u107 Z2233 107),Z5656,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3322,Z6832,Z3322,Z3322⟩,⟨(R Z4416 u93 93),(R Z7633 u28 28),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4540 u117 117),Z7715,(R u65 Z27 65)⟩,⟨Z1182,(R (R Z5126 u84 84) u127 127),Z1182,Z1182⟩,⟨(R u107 Z2276 107),Z5727,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3420,Z6879,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1472 u30 30),Z5287,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u114 (R u98 Z2589 98) 114),Z6040,(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩,⟨Z3689,Z7061,Z3689,Z3689⟩⟩,⟨⟨Z691,(R (R Z4884 u12 12) u76 76),Z691,Z691⟩,⟨(R u114 (R u98 Z1752 98) 114),(R (R Z5417 u90 90) u127 127),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u126 Z2818 126),Z6444,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3884,Z7241,Z3884,Z3884⟩⟩,⟨⟨(R Z968 u84 84),Z4995,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),(R (R Z5541 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6755,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R Z4184 u84 84),(R Z7512 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4694 u117 117),(R Z7765 u28 28),(R u65 Z64 65)⟩,⟨(R u57 Z1242 57),(R Z5165 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,(R Z5767 u127 127),Z2342,Z2342⟩,⟨Z3503,Z6899,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4805 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5320 u90 90),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2642,Z6172,Z2642,Z2642⟩,⟨Z3738,Z7081,Z3738,Z3738⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z4916 u84 84),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1814,(R Z5442 u127 127),Z1814,Z1814⟩,⟨(R u56 Z2885 56),(R Z6535 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R (R Z4004 u12 12) u76 76),Z7301,(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨Z1032,Z5034,Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R (R Z5580 u93 93) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6789,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R Z4288 u90 90),Z7571,(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z4743 u12 12) u76 76),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R Z1365 u28 28),Z5209,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R Z5837 u127 127),Z2404,Z2404⟩,⟨Z3569,Z6940,Z3569,Z3569⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4828 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1643,(R Z5344 u90 90),Z1643,Z1643⟩,⟨Z2666,Z6252,Z2666,Z2666⟩,⟨Z3806,(R Z7108 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z811,(R Z4950 u90 90),Z811,Z811⟩,⟨(R u98 Z1859 98),Z5481,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u57 Z2945 57),Z6672,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4052 u84 84),Z7393,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z1095,(R Z5066 u84 84),Z1095,Z1095⟩,⟨(R u107 Z2217 107),(R Z5616 u127 127),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3231,Z6809,Z3231,Z3231⟩,⟨Z4352,(R Z7596 u28 28),Z4352,Z4352⟩⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),Z287,Z287⟩,⟨Z1389,Z5250,Z1389,Z1389⟩,⟨Z2490,Z5968,Z2490,Z2490⟩,⟨Z3617,(R Z6992 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z652,(R (R Z4852 u12 12) u76 76),Z652,Z652⟩,⟨(R u1 Z1675 1),(R Z5374 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2722,Z6345,Z2722,Z2722⟩,⟨Z3862,Z7169,Z3862,Z3862⟩⟩,⟨⟨Z875,(R Z4972 u93 93),Z875,Z875⟩,⟨Z1924,(R Z5519 u93 93),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6734,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4116,Z7470,Z4116,Z4116⟩⟩,⟨⟨Z1124,(R Z5100 u84 84),Z1124,Z1124⟩,⟨(R u107 Z2238 107),Z5667,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3335,Z6838,Z3335,Z3335⟩,⟨Z4442,(R Z7646 u28 28),Z4442,Z4442⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4464,(R Z7688 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z1158 71),(R (R Z5105 u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R Z5689 u117 117),Z2253,Z2253⟩,⟨Z3352,(R Z6845 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z294,(R (R Z4771 u12 12) u76 76),Z294,Z294⟩,⟨Z1427,(R Z5257 u127 127),Z1427,Z1427⟩,⟨Z2503,Z5988,Z2503,Z2503⟩,⟨Z3644,Z7036,Z3644,Z3644⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4860 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5381 u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2741,(R Z6364 u28 28),Z2741,Z2741⟩,⟨Z3873,Z7181,Z3873,Z3873⟩⟩,⟨⟨Z917,Z4979,Z917,Z917⟩,⟨(R u98 Z1955 98),(R Z5525 u93 93),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u57 Z3029 57),Z6741,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4130 u84 84),(R Z7491 u28 28),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4576 u117 117),(R Z7734 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z1203 u8 8) u23 23),(R Z5138 u84 84),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨(R Z2294 u76 76),(R Z5734 u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3451,Z6886,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1554,(R Z5303 u117 117),Z1554,Z1554⟩,⟨(R u114 (R u98 Z2602 98) 114),Z6068,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,⟨Z3708,Z7068,Z3708,Z3708⟩⟩,⟨⟨Z701,(R (R Z4896 u12 12) u76 76),Z701,Z701⟩,⟨(R u98 Z1760 98),(R Z5424 u93 93),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2836,Z6468,Z2836,Z2836⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),Z7262,(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨Z976,(R Z5008 u117 117),Z976,Z976⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5549 u93 93),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3115,(R Z6769 u28 28),Z3115,Z3115⟩,⟨Z4226,Z7521,Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4716 u117 117),Z7821,(R u65 Z69 65)⟩,⟨Z1296,(R Z5176 u84 84),Z1296,Z1296⟩,⟨(R u126 Z2377 126),(R Z5779 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,(R Z6922 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5327 u90 90) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2649,Z6200,Z2649,Z2649⟩,⟨Z3760,Z7086,Z3760,Z3760⟩⟩,⟨⟨(R u15 Z768 15),(R Z4923 u93 93),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1827,Z5454,Z1827,Z1827⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6568 u28 28),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,⟨(R (R Z4018 u12 12) u76 76),(R Z7322 u28 28),(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨(R Z1072 u117 117),(R Z5041 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2159 u46 46),Z5596,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3195 126),Z6794,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R Z4308 u90 90),Z7582,(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4750 u12 12) u76 76) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1373,(R Z5222 u93 93),Z1373,Z1373⟩,⟨(R u107 Z2432 107),(R Z5864 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3579,Z6960,Z3579,Z3579⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4836 u12 12) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1651,(R (R Z5351 u90 90) u127 127),Z1651,Z1651⟩,⟨Z2675,Z6272,Z2675,Z2675⟩,⟨Z3828,Z7126,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z840 65),Z4955,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5493 u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2956 121),Z6715,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4072,Z7416,Z4072,Z4072⟩⟩,⟨⟨Z1105,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1105,Z1105⟩,⟨(R u107 Z2223 107),Z5636,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3302 126),Z6816,(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R Z4382 u93 93),Z7615,(R Z4382 u93 93),(R Z4382 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4496,(R Z7695 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5701 u127 127),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3372,Z6852,Z3372,Z3372⟩⟩,⟨⟨Z298,(R (R Z4776 u12 12) u76 76),Z298,Z298⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5264 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2507,Z6008,Z2507,Z2507⟩,⟨Z3651,Z7053,Z3651,Z3651⟩⟩,⟨⟨Z680,(R (R Z4866 u12 12) u76 76),Z680,Z680⟩,⟨(R u65 Z1704 65),(R Z5398 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2780 62),Z6408,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3877,Z7200,Z3877,Z3877⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z4984,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u98 Z1969 98),(R (R Z5531 u93 93) u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6747,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R Z4140 u84 84),Z7499,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4636 u117 117),(R Z7748 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5146 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2316 u46 46),(R Z5746 u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3458,Z6890,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u15 Z1565 15),(R Z5312 u127 127),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2619,Z6112,Z2619,Z2619⟩,⟨Z3725,(R Z7072 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R Z5430 u93 93) u127 127),(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6500,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R (R (R Z3988 u12 12) u76 76) u90 90),Z7288,(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩,⟨⟨Z983,Z5016,Z983,Z983⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5564 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3119 u122 122),Z6776,(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨(R Z4256 u90 90),(R Z7529 u28 28),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4735 u12 12) u76 76) u90 90),Z7832,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1313 u30 30),(R (R Z5192 u84 84) u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u126 Z2386 126),Z5818,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,Z6928,Z3531,Z3531⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4819 u12 12) u76 76) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1633,(R (R Z5333 u90 90) u93 93),Z1633,Z1633⟩,⟨Z2659,Z6228,Z2659,Z2659⟩,⟨Z3784,Z7096,Z3784,Z3784⟩⟩,⟨⟨Z799,(R Z4937 u90 90),Z799,Z799⟩,⟨(R u40 Z1837 40),(R Z5463 u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z2937 57),Z6592,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R (R Z4030 u12 12) u76 76),Z7344,(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨Z1076,(R Z5056 u127 127),Z1076,Z1076⟩,⟨(R u98 Z2167 98),(R Z5604 u117 117),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u126 Z3201 126),Z6799,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨Z4318,Z7587,Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1378,(R (R Z5234 u93 93) u127 127),Z1378,Z1378⟩,⟨(R u40 Z2459 40),Z5918,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3594,(R Z6972 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4842 u12 12) u76 76),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1655,(R (R Z5362 u90 90) u127 127),Z1655,Z1655⟩,⟨(R u56 Z2685 56),Z6292,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3835,(R Z7133 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z849 65),Z4961,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R Z5509 u93 93),Z1899,Z1899⟩,⟨(R u121 Z2960 121),Z6719,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4082,(R Z7444 u28 28),Z4082,Z4082⟩⟩,⟨⟨Z1113,(R (R Z5086 u84 84) u90 90),Z1113,Z1113⟩,⟨(R u107 Z2228 107),(R (R Z5649 u117 117) u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,Z6822,Z3318,Z3318⟩,⟨(R Z4404 u93 93),Z7622,(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4528,Z7702,(R u65 Z24 65)⟩,⟨(R u71 Z1174 71),(R Z5122 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2271 107),Z5715,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3380,Z6866,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4782 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1469 u30 30),(R Z5273 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6028,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3668,Z7057,Z3668,Z3668⟩⟩,⟨⟨Z686,(R (R (R Z4879 u12 12) u76 76) u117 117),Z686,Z686⟩,⟨(R u114 (R u98 Z1746 98) 114),(R (R Z5411 u90 90) u127 127),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨(R u62 Z2792 62),Z6416,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3881,(R Z7217 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R Z964 u84 84),(R Z4990 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5537 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6751,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R Z4172 u84 84),Z7503,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4666,(R Z7753 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5153 u84 84) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2332,Z5763,Z2332,Z2332⟩,⟨Z3491,Z6895,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4801 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5316 u90 90),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2632,(R Z6132 u28 28),Z2632,Z2632⟩,⟨Z3733,Z7078,Z3733,Z3733⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R Z4910 u84 84),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u107 Z1799 107),Z5438,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6525,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,⟨(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7297 u28 28),(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩,⟨⟨(R Z995 u28 28),Z5029,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5570 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3124,(R Z6783 u28 28),Z3124,Z3124⟩,⟨(R Z4272 u90 90),Z7566,(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R (R Z4739 u12 12) u76 76),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1360,(R (R Z5204 u90 90) u117 117),Z1360,Z1360⟩,⟨(R u126 Z2393 126),(R Z5831 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,(R Z6936 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1639,(R Z5340 u90 90),Z1639,Z1639⟩,⟨Z2663,Z6244,Z2663,Z2663⟩,⟨Z3801,Z7103,Z3801,Z3801⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4942 u90 90),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u98 Z1848 98),(R Z5469 u117 117),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2941 57),Z6644,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4044 u12 12) u76 76),(R Z7360 u28 28),(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨Z1083,(R Z5061 u84 84),Z1083,Z1083⟩,⟨(R u98 Z2180 98),Z5612,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3208 126),Z6806,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨Z4342,(R Z7593 u28 28),Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1386,(R Z5246 u127 127),Z1386,Z1386⟩,⟨(R (R Z2477 u46 46) u64 64),Z5961,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3614,(R Z6982 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R (R Z4848 u12 12) u76 76) u127 127),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1659,(R (R Z5369 u90 90) u117 117),Z1659,Z1659⟩,⟨Z2700,Z6316,Z2700,Z2700⟩,⟨Z3859,Z7141,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z856 65),(R Z4968 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),(R Z5514 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6731,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4096,Z7457,Z4096,Z4096⟩⟩,⟨⟨Z1119,(R Z5090 u84 84),Z1119,Z1119⟩,⟨(R u107 Z2234 107),(R Z5659 u117 117),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3326,Z6835,Z3326,Z3326⟩,⟨(R (R Z4420 u93 93) u127 127),Z7637,(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4548,Z7716,(R u65 Z28 65)⟩,⟨Z1193,(R Z5127 u84 84),Z1193,Z1193⟩,⟨Z2279,(R Z5728 u117 117),Z2279,Z2279⟩,⟨Z3424,Z6880,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1541 126),(R Z5288 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u114 Z2590 114),Z6044,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3690,Z7062,Z3690,Z3690⟩⟩,⟨⟨Z692,(R (R (R Z4885 u12 12) u76 76) u117 117),Z692,Z692⟩,⟨(R u114 (R u98 Z1754 98) 114),(R Z5418 u93 93),(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z2825,Z6448,Z2825,Z2825⟩,⟨Z3885,(R Z7248 u28 28),Z3885,Z3885⟩⟩,⟨⟨Z969,Z4997,Z969,Z969⟩,⟨(R Z2024 u104 104),(R Z5543 u93 93),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6757,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R (R Z4186 u84 84) u127 127),Z7513,(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4696 u117 117),(R Z7768 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u57 Z1248 57),(R (R Z5168 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,Z5769,Z2344,Z2344⟩,⟨Z3505,Z6900,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4806 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5322 u90 90),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2644,Z6176,Z2644,Z2644⟩,⟨Z3739,Z7082,Z3739,Z3739⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R (R Z4917 u84 84) u117 117),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1818,Z5443,Z1818,Z1818⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6536 u28 28),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,⟨(R (R Z4006 u12 12) u76 76),Z7303,(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5035 u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u121 Z2128 121),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6790,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4294 u90 90),Z7577,(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R (R Z4744 u12 12) u76 76),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨Z1368,Z5210,Z1368,Z1368⟩,⟨(R u15 Z2417 15),(R Z5843 u117 117),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3570,Z6942,Z3570,Z3570⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4830 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1644,(R Z5345 u90 90),Z1644,Z1644⟩,⟨(R u56 Z2671 56),(R Z6255 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3808,Z7112,Z3808,Z3808⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4951 u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1860 98),Z5486,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u57 Z2947 57),Z6700,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4056,Z7397,Z4056,Z4056⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5068 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 Z2219 107),Z5625,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z3232 u64 64),Z6811,(R Z3232 u64 64),(R Z3232 u64 64)⟩,⟨(R Z4356 u117 117),Z7598,(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨Z288,(R (R (R Z4766 u12 12) u76 76) u84 84),Z288,Z288⟩,⟨Z1390,Z5251,Z1390,Z1390⟩,⟨Z2493,Z5972,Z2493,Z2493⟩,⟨Z3618,(R Z6997 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z653,(R (R Z4854 u12 12) u76 76),Z653,Z653⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5375 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2723,Z6348,Z2723,Z2723⟩,⟨Z3863,Z7172,Z3863,Z3863⟩⟩,⟨⟨(R Z887 u50 50),(R Z4974 u93 93),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u40 Z1927 40),(R (R Z5520 u93 93) u127 127),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z3018,Z6735,Z3018,Z3018⟩,⟨(R Z4118 u127 127),Z7472,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩,⟨⟨Z1125,(R (R Z5101 u84 84) u127 127),Z1125,Z1125⟩,⟨(R u107 Z2239 107),(R Z5668 u117 117),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3337,(R Z6839 u28 28),Z3337,Z3337⟩,⟨Z4450,(R Z7648 u28 28),Z4450,Z4450⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4466 u127 127),(R Z7690 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z1161 71),(R (R Z5107 u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,Z5691,Z2254,Z2254⟩,⟨Z3353,(R Z6846 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z295,(R (R Z4772 u12 12) u76 76),Z295,Z295⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5258,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2504 u104 104),(R Z5992 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3645,Z7037,Z3645,Z3645⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4861 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5393 u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2743,Z6368,Z2743,Z2743⟩,⟨Z3874,Z7184,Z3874,Z3874⟩⟩,⟨⟨Z926,Z4980,Z926,Z926⟩,⟨(R u98 Z1956 98),(R Z5527 u93 93),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u57 Z3031 57),Z6744,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4132 u84 84),Z7492,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4582,(R Z7737 u28 28),(R u65 Z33 65)⟩,⟨Z1210,(R Z5140 u84 84),Z1210,Z1210⟩,⟨Z2295,Z5736,Z2295,Z2295⟩,⟨Z3452,Z6887,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1557,Z5305,Z1557,Z1557⟩,⟨(R u114 (R u98 Z2605 98) 114),Z6100,(R u114 (R u98 Z2605 98) 114),(R u114 (R u98 Z2605 98) 114)⟩,⟨Z3710,Z7069,Z3710,Z3710⟩⟩,⟨⟨Z702,(R (R (R Z4897 u12 12) u76 76) u127 127),Z702,Z702⟩,⟨Z1765,(R Z5426 u93 93),Z1765,Z1765⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6484,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),Z7263,(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨Z977,Z5010,Z977,Z977⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),(R (R Z5550 u93 93) u127 127),(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨Z3116,Z6770,Z3116,Z3116⟩,⟨Z4236,(R Z7522 u28 28),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4732 u127 127),Z7822,(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5183 u84 84) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),(R Z5782 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,Z6923,Z3519,Z3519⟩⟩,⟨⟨Z436,(R (R (R Z4815 u12 12) u76 76) u93 93),Z436,Z436⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5328 u90 90) u93 93),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2652,Z6212,Z2652,Z2652⟩,⟨Z3762,Z7088,Z3762,Z3762⟩⟩,⟨⟨Z774,Z4926,Z774,Z774⟩,⟨Z1828,Z5456,Z1828,Z1828⟩,⟨(R (R u56 Z2900 56) u64 64),Z6576,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨(R (R Z4020 u12 12) u76 76),Z7325,(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5047 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z5597 u127 127),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u126 Z3197 126),Z6795,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4310 u90 90) u127 127),Z7584,(R (R Z4310 u90 90) u127 127),(R (R Z4310 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1374,(R Z5224 u93 93),Z1374,Z1374⟩,⟨(R u107 Z2438 107),(R Z5868 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3589,(R Z6961 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z599,(R (R (R Z4837 u12 12) u76 76) u127 127),Z599,Z599⟩,⟨Z1652,(R Z5352 u90 90),Z1652,Z1652⟩,⟨Z2676,Z6280,Z2676,Z2676⟩,⟨Z3829,Z7127,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z843 65),Z4956,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5502 u127 127),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2957 121),Z6716,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4074,Z7421,Z4074,Z4074⟩⟩,⟨⟨Z1108,(R (R Z5076 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u107 Z2224 107),(R Z5637 u127 127),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3303 126),Z6817,(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨(R Z4384 u93 93),Z7616,(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4500 u117 117),(R Z7696 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),(R (R Z5113 u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R Z5704 u117 117) u127 127),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3373,Z6854,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4777 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5266,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2518 57),Z6016,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7054,Z3661,Z3661⟩⟩,⟨⟨Z681,(R (R (R Z4867 u12 12) u76 76) u127 127),Z681,Z681⟩,⟨(R u114 (R u98 Z1741 98) 114),(R (R Z5399 u90 90) u117 117),(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨(R u62 Z2781 62),(R Z6409 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3878,Z7203,Z3878,Z3878⟩⟩,⟨⟨Z954,Z4986,Z954,Z954⟩,⟨(R Z1974 u104 104),(R Z5532 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3048 121),Z6748,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4144 u84 84),Z7500,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4644,(R Z7750 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5149 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2318 u46 46),(R Z5748 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3472,(R Z6891 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z387,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z387,Z387⟩,⟨Z1566,(R (R Z5313 u90 90) u93 93),Z1566,Z1566⟩,⟨Z2620,Z6120,Z2620,Z2620⟩,⟨Z3727,Z7073,Z3727,Z3727⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z4906 u84 84),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z5431,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6508,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R (R Z3990 u12 12) u76 76),Z7293,(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨Z986,(R Z5017 u117 117),Z986,Z986⟩,⟨(R u121 Z2115 121),(R (R Z5565 u93 93) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3120 u122 122),Z6779,(R Z3120 u122 122),(R Z3120 u122 122)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7530 u28 28),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4736 u12 12) u76 76),Z7842,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5193 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),(R Z5819 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,Z6932,Z3545,Z3545⟩⟩,⟨⟨Z473,(R (R (R Z4821 u12 12) u76 76) u93 93),Z473,Z473⟩,⟨Z1634,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1634,Z1634⟩,⟨Z2660,Z6232,Z2660,Z2660⟩,⟨Z3787,(R Z7097 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z800,(R (R Z4938 u90 90) u93 93),Z800,Z800⟩,⟨Z1838,Z5465,Z1838,Z1838⟩,⟨(R u57 Z2938 57),Z6596,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R (R Z4034 u12 12) u76 76) u117 117),Z7349,(R (R (R Z4034 u12 12) u76 76) u117 117),(R (R (R Z4034 u12 12) u76 76) u117 117)⟩⟩,⟨⟨Z1077,(R Z5058 u84 84),Z1077,Z1077⟩,⟨(R u98 Z2171 98),Z5606,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 Z3202 126),Z6802,(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨Z4322,(R Z7588 u28 28),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1379,Z5240,Z1379,Z1379⟩,⟨Z2461,Z5950,Z2461,Z2461⟩,⟨Z3595,Z6976,Z3595,Z3595⟩⟩,⟨⟨Z632,(R (R Z4844 u12 12) u76 76),Z632,Z632⟩,⟨Z1656,(R Z5363 u90 90),Z1656,Z1656⟩,⟨Z2686,Z6300,Z2686,Z2686⟩,⟨Z3840,(R Z7134 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z851 65),(R Z4962 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5510 u93 93),Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z6720,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4084,(R Z7446 u28 28),Z4084,Z4084⟩⟩,⟨⟨Z1114,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1114,Z1114⟩,⟨(R u107 Z2230 107),(R Z5652 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,(R Z6829 u28 28),Z3319,Z3319⟩,⟨(R (R Z4406 u93 93) u117 117),Z7628,(R (R Z4406 u93 93) u117 117),(R (R Z4406 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4534,Z7703,(R u65 Z25 65)⟩,⟨(R u71 Z1175 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2273 107),(R Z5716 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3413,Z6867,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1470 u30 30),Z5275,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2547 121),Z6032,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,(R Z7058 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z689,(R (R Z4881 u12 12) u76 76),Z689,Z689⟩,⟨(R u98 Z1749 98),(R (R Z5413 u90 90) u117 117),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6428,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3882,Z7220,Z3882,Z3882⟩⟩,⟨⟨(R Z966 u84 84),Z4991,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R (R Z5538 u93 93) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z6753,Z3071,Z3071⟩,⟨(R (R Z4176 u84 84) u117 117),Z7508,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4670 u127 127),(R Z7757 u28 28),(R u65 Z62 65)⟩,⟨Z1235,(R Z5155 u84 84),Z1235,Z1235⟩,⟨Z2336,(R Z5764 u117 117),Z2336,Z2336⟩,⟨Z3498,Z6897,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4802 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5317 u90 90),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2635,Z6136,Z2635,Z2635⟩,⟨Z3735,Z7079,Z3735,Z3735⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z4911 u84 84),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u107 Z1805 107),(R Z5439 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2882 56),Z6532,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨(R (R Z4000 u12 12) u76 76),Z7298,(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨(R Z996 u28 28),Z5031,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5571 u93 93) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6786,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R Z4284 u90 90),Z7567,(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z4740 u12 12) u76 76),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R Z1363 u28 28),(R (R Z5207 u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2394 126),(R Z5833 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,Z6937,Z3566,Z3566⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4826 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1640,(R Z5341 u90 90),Z1640,Z1640⟩,⟨Z2664,Z6245,Z2664,Z2664⟩,⟨Z3803,Z7105,Z3803,Z3803⟩⟩,⟨⟨(R Z808 u79 79),(R Z4944 u90 90),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1852,Z5471,Z1852,Z1852⟩,⟨(R u57 Z2943 57),Z6652,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R (R Z4046 u12 12) u76 76) u127 127),Z7366,(R (R (R Z4046 u12 12) u76 76) u127 127),(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩,⟨⟨Z1086,(R Z5062 u84 84),Z1086,Z1086⟩,⟨(R Z2185 u122 122),(R Z5613 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3209 126),Z6807,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨Z4344,(R Z7594 u28 28),Z4344,Z4344⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R (R Z4761 u12 12) u76 76) u84 84),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1387,Z5247,Z1387,Z1387⟩,⟨Z2486,Z5963,Z2486,Z2486⟩,⟨Z3615,Z6988,Z3615,Z3615⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4849 u12 12) u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1672 1),(R Z5371 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2706 114),Z6328,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3860,Z7154,Z3860,Z3860⟩⟩,⟨⟨Z859,(R Z4969 u93 93),Z859,Z859⟩,⟨(R Z1922 u117 117),(R Z5516 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6732,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4108 u117 117),Z7458,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z1121,(R Z5092 u84 84),Z1121,Z1121⟩,⟨(R u107 Z2236 107),Z5661,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3327,Z6836,Z3327,Z3327⟩,⟨Z4422,Z7639,Z4422,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4562,Z7728,(R u65 Z29 65)⟩,⟨(R u56 Z1195 56),(R Z5128 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2280,Z5730,Z2280,Z2280⟩,⟨Z3427,Z6883,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1542 126),Z5290,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u114 (R u98 Z2592 98) 114),Z6048,(R u114 (R u98 Z2592 98) 114),(R u114 (R u98 Z2592 98) 114)⟩,⟨Z3691,Z7064,Z3691,Z3691⟩⟩,⟨⟨Z693,(R (R Z4887 u12 12) u76 76),Z693,Z693⟩,⟨(R u114 (R u98 Z1755 98) 114),(R Z5419 u93 93),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u56 Z2826 56),Z6452,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3886,(R Z7250 u28 28),Z3886,Z3886⟩⟩,⟨⟨Z971,Z5002,Z971,Z971⟩,⟨(R u40 Z2041 40),(R Z5544 u93 93),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6760,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨(R (R Z4188 u84 84) u127 127),Z7515,(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4704,Z7778,(R u65 Z66 65)⟩,⟨(R u121 Z1276 121),(R Z5170 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2345,(R Z5770 u117 117),Z2345,Z2345⟩,⟨Z3506,Z6918,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1606,(R (R Z5323 u90 90) u117 117),Z1606,Z1606⟩,⟨Z2645,Z6188,Z2645,Z2645⟩,⟨Z3750,Z7083,Z3750,Z3750⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z4919 u84 84),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R u40 Z1823 40),Z5447,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z6544 u28 28),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,⟨(R (R Z4008 u12 12) u76 76),Z7305,(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z5037,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2136,(R (R Z5586 u93 93) u127 127),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6791,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4296 u90 90),(R Z7578 u28 28),(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4746 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1369,Z5212,Z1369,Z1369⟩,⟨(R (R Z2422 u39 39) u43 43),(R Z5846 u127 127),(R (R Z2422 u39 39) u43 43),(R (R Z2422 u39 39) u43 43)⟩,⟨Z3572,(R Z6949 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z493,(R (R Z4831 u12 12) u76 76),Z493,Z493⟩,⟨Z1646,(R Z5347 u90 90),Z1646,Z1646⟩,⟨(R u56 Z2672 56),(R Z6256 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3809,Z7116,Z3809,Z3809⟩⟩,⟨⟨(R u1 Z817 1),(R Z4952 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u104 104),(R Z5487 u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2948 57),Z6712,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4058 u90 90),Z7404,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨(R Z1102 u30 30),(R Z5071 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 Z2220 107),(R Z5628 u117 117),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3233 u64 64),Z6812,(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨Z4364,Z7603,Z4364,Z4364⟩⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z289,Z289⟩,⟨Z1391,Z5253,Z1391,Z1391⟩,⟨Z2499,Z5976,Z2499,Z2499⟩,⟨Z3619,(R Z6999 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z654,(R (R (R Z4855 u12 12) u76 76) u117 117),Z654,Z654⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5377 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2729,Z6352,Z2729,Z2729⟩,⟨Z3864,Z7176,Z3864,Z3864⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4975 u93 93) u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u40 Z1928 40),(R Z5521 u93 93),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3019 57),Z6737,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4120 u127 127),Z7488,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨Z1126,(R (R Z5102 u84 84) u93 93),Z1126,Z1126⟩,⟨(R u107 Z2240 107),(R Z5671 u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3339,(R Z6841 u28 28),Z3339,Z3339⟩,⟨Z4452,(R Z7650 u28 28),Z4452,Z4452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32988 ok32988)
