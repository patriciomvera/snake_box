import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s29152 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112158642372619) (lf 90117) (lf 90117)) (node (lf 10994736874783114616842) (lf 1116998268757737512) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1008921229322190992) (lf 126450683002952) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3482023) (lf 7969687076654419230742) (lf 3482023) (lf 3482023))) (node (node (lf 95118293049477) (lf 981870486713761816) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944592) (lf 9150449846254446313516) (lf 105564995944592) (lf 105564995944592)) (node (lf 123160269373646) (lf 8456585302) (lf 123160269373646) (lf 123160269373646)) (node (lf 3539287) (lf 891813892429758502) (lf 3539287) (lf 3539287))) (node (node (lf 86871553228934) (lf 125351037157400) (lf 86871553228934) (lf 86871553228934)) (node (lf 864796144030826654) (lf 126450682888244) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 991335) (lf 792716006916489238) (lf 991335) (lf 991335)) (lf 112155286503435)) (node (node (lf 53330676293649) (lf 1035913683047874588) (lf 53330676293649) (lf 53330676293649)) (node (lf 58829979623499) (lf 9150566945342316298294) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 1071965572093034566) (lf 811091) (lf 811091)) (lf 119852807651339))) (node (node (node (lf 1597579) (lf 1026940570868416602) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 1117004865827602472) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564237461) (lf 1117018059967332424) (lf 14564237461) (lf 14564237461)) (node (lf 3375389) (lf 7674755344256643710998) (lf 3375389) (lf 3375389))) (node (node (lf 1433739) (lf 94561490010136) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 918828890439909420) (lf 34638307581975) (lf 34638307581975)) (node (lf 141302345490641) (lf 1117012562812010586) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457381) (lf 855785096081817648) (lf 3457381) (lf 3457381))) (node (node (lf 10537361555) (lf 126452293746712) (lf 10537361555) (lf 10537361555)) (node (lf 141300197695665) (lf 1008926169741606964) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030076604459) (lf 891800696276959264) (lf 61030076604459) (lf 61030076604459)) (lf 864776894657298443)) (node (node (lf 2617548835) (lf 8412724189696705167388) (lf 2617548835) (lf 2617548835)) (node (lf 51132458688581) (lf 981890277923422272) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147495) (lf 828747003226963980) (lf 8121147495) (lf 8121147495)) (lf 981884783385329718))) (node (node (node (lf 13221666949) (lf 1035951068658057312) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 123153758814248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106505241) (lf 8486484170782192386124) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522861) (lf 8781442900588476366880) (lf 3522861) (lf 3522861))) (node (node (lf 10805715081) (lf 7113965592) (lf 10805715081) (lf 10805715081)) (node (lf 12886417590) (lf 1008900881645305900) (lf 12886417590) (lf 12886417590)) (node (lf 7181459491) (lf 1117019159881777254) (lf 7181459491) (lf 7181459491)) (node (lf 3424627) (lf 891820490707484740) (lf 3424627) (lf 3424627))) (node (node (lf 10478164982626875817996) (lf 7084324429206577840156) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161600707) (lf 136347898544180) (lf 14161600707) (lf 14161600707)) (node (lf 7315497005) (lf 101166210940966) (lf 7315497005) (lf 7315497005)) (lf 9060286504)) (node (node (lf 29140078370853) (lf 981879282806915112) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323589) (lf 105560230510656) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303956299961) (lf 882806691430170636) (lf 141303956299961) (lf 141303956299961)) (lf 1008911876090232843))) (node (node (node (lf 106507) (lf 1117019160485757030) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 1116987273641361452) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066955) (lf 1008926169741606998) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440961) (lf 999895885305741348) (lf 3440961) (lf 3440961))) (node (node (lf 14161240211) (lf 112155286896664) (lf 14161240211) (lf 14161240211)) (node (lf 1548461) (lf 1026920777309929524) (lf 1548461) (lf 1548461)) (node (lf 6913024039) (lf 738667313829806092) (lf 6913024039) (lf 6913024039)) (node (lf 3473789) (lf 999907982081310788) (lf 3473789) (lf 3473789))) (node (node (lf 4228112411) (lf 8264961085922410414108) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 8043699250522946633782) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407076245678) (lf 1071953477465129008) (lf 131407076245678) (lf 131407076245678)) (lf 864785690750451723)) (node (node (lf 88859811084653856798556166) (lf 136347495333928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730831) (lf 1026926276613275712) (lf 16040730831) (lf 16040730831)) (node (lf 1941693) (lf 6051225691885624573972) (lf 1941693) (lf 1941693)) (lf 125353654517832)))) (node (node (node (node (lf 548875) (lf 125351037157387) (lf 548875) (lf 548875)) (node (lf 783720904639398026) (lf 119852807815208) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123159329734800) (lf 1008926169741606984) (lf 123159329734800) (lf 123159329734800)) (node (lf 3178765) (lf 7969732112650693017622) (lf 3178765) (lf 3178765))) (node (node (lf 6346382602072256233604) (lf 85770362912792) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499315) (lf 981879282807144492) (lf 1499315) (lf 1499315)) (node (lf 123160269275294) (lf 1008926170412744794) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473755) (lf 122058140074022) (lf 3473755) (lf 3473755))) (node (node (lf 18143619768341) (lf 1008926169741606936) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028256) (lf 981896874993221684) (lf 175926223028256) (lf 175926223028256)) (node (lf 6912811049) (lf 936831194992607254) (lf 6912811049) (lf 6912811049)) (lf 123154362794008)) (node (node (lf 123708011454623) (lf 8043699236229295472668) (lf 123708011454623) (lf 123708011454623)) (node (lf 113813212455107) (lf 1008906379203444790) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 122060287311960) (lf 2023651) (lf 2023651)) (lf 7113965579))) (node (node (node (lf 7158066364012550996100) (lf 1035947767908483083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 125351037157416) (lf 130304007577771) (lf 130304007577771)) (node (lf 14094467220) (lf 126452293746760) (lf 14094467220) (lf 14094467220)) (node (lf 3490077) (lf 999917874599100438) (lf 3490077) (lf 3490077))) (node (node (lf 1695879) (lf 981879282806915096) (lf 1695879) (lf 1695879)) (node (lf 101717107957927) (lf 1035922479141011500) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622460577) (lf 1026943868799320160) (lf 123709622460577) (lf 123709622460577)) (node (lf 3441003) (lf 122058140155952) (lf 3441003) (lf 3441003))) (node (node (lf 14698111123) (lf 774704900767809564) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595545776) (lf 119855223881780) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 109412288176133265261412394) (lf 1071944681372106784) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 1008892084880637963)) (node (node (lf 11208532131) (lf 1008892086894460956) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114947140) (lf 105560230395968) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523800663) (lf 8781343810401557757964) (lf 8523800663) (lf 8523800663)) (lf 1035927979182309430))) (node (node (node (lf 319495) (lf 123152416636939) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 125352782102568) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 8412724216084984234060) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391797) (lf 7305793446681575456800) (lf 3391797) (lf 3391797))) (node (node (lf 14027071633) (lf 981884780365135896) (lf 14027071633) (lf 14027071633)) (node (lf 16644571321) (lf 9150611975841031946284) (lf 16644571321) (lf 16644571321)) (node (lf 15504007363) (lf 693631316683603980) (lf 15504007363) (lf 15504007363)) (node (lf 3375481) (lf 936857586492899398) (lf 3375481) (lf 3375481))) (node (node (lf 88521223397517) (lf 8412490002516081475612) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 8486367065097252634678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307430383788) (lf 972868788104658982) (lf 130307430383788) (lf 130307430383788)) (lf 119852807553035)) (node (node (lf 55528357404677) (lf 1116987273641295912) (lf 55528357404677) (lf 55528357404677)) (node (lf 1062963875027697860) (lf 8412697187890150195264) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140754200477880) (lf 122058139861004) (lf 140754200477880) (lf 140754200477880)) (lf 105560230330379))) (node (node (node (lf 1155211) (lf 126452293746699) (lf 1155211) (lf 1155211)) (node (lf 3288703017) (lf 8043600165833586163756) (lf 3288703017) (lf 3288703017)) (node (lf 122060489244874) (lf 119855223881814) (lf 122060489244874) (lf 122060489244874)) (node (lf 3547567) (lf 972878685588357156) (lf 3547567) (lf 3547567))) (node (node (lf 29139004465171) (lf 125351037042712) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992669) (lf 105557948629044) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 693635715602530324) (lf 61029808136231) (lf 61029808136231)) (node (lf 3383707) (lf 999913479773749318) (lf 3383707) (lf 3383707))) (node (node (lf 14966595743) (lf 8043645193033766928412) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177349128326) (lf 9150503894947532996662) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449747505) (lf 118759604944984) (lf 7449747505) (lf 7449747505)) (lf 1008900880973791243)) (node (node (lf 819750800901554310) (lf 981884780365135912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972615) (lf 1116998269160849472) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884832141374) (lf 828750302298767380) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 136348502523976)))) (node (node (node (node (lf 1204357) (lf 136348502523990) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 7114129448) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794259) (lf 1117012562409111624) (lf 1794259) (lf 1794259)) (node (lf 3326229) (lf 828759098526138390) (lf 3326229) (lf 3326229))) (node (node (lf 7527046286980775231620) (lf 4832165912) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466515) (lf 94565114118188) (lf 1466515) (lf 1466515)) (node (lf 1585320401323098192) (lf 1026940568922259546) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375457) (lf 8781541983078813581350) (lf 3375457) (lf 3375457))) (node (node (lf 10330573015638421454868) (lf 119855223881752) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691389105) (lf 1117004865827602484) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121000009) (lf 720660611901685786) (lf 8121000009) (lf 8121000009)) (lf 126450682494987)) (node (node (lf 123708011454609) (lf 9150503880653881835548) (lf 123708011454609) (lf 123708011454609)) (node (lf 927853687049044106) (lf 9150611981338590085174) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 828743704692031500) (lf 1859763) (lf 1859763)) (lf 136348770959412))) (node (node (node (lf 9463472261) (lf 1117012563415990362) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 1008926169741606952) (lf 130304007577765) (lf 130304007577765)) (node (lf 65426780905495) (lf 981896874993303628) (lf 65426780905495) (lf 65426780905495)) (node (lf 3309863) (lf 7969714100451206758426) (lf 3309863) (lf 3309863))) (node (node (lf 7600842271574581133446) (lf 1116987273641295896) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841255) (lf 8265123224305089069100) (lf 105015642841255) (lf 105015642841255)) (node (lf 1013431976446263456) (lf 1117015860944126048) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3285391) (lf 7969930285327948841008) (lf 3285391) (lf 3285391))) (node (node (lf 18143888236557) (lf 85766739132444) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602263833815416992) (lf 123153758814260) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7315742821) (lf 101166076723236) (lf 7315742821) (lf 7315742821)) (lf 85769020735499)) (node (node (lf 11476983971) (lf 85770363551772) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939107644646129676) (lf 8043699256020504772672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986667575) (lf 7969714092754625363980) (lf 7986667575) (lf 7986667575)) (lf 1116992771199516683))) (node (node (node (lf 1630343) (lf 1035953267681312868) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 8456585256) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 1008918475173527628) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 999913477223612448) (lf 3522869) (lf 3522869))) (node (node (lf 10134659219) (lf 105557948629016) (lf 10134659219) (lf 10134659219)) (node (lf 12819194011) (lf 1035922480751755308) (lf 12819194011) (lf 12819194011)) (node (lf 107598678076771388835266596) (lf 765696607303057434) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506553) (lf 972888582535184458) (lf 3506553) (lf 3506553))) (node (node (lf 103914654638221) (lf 85766739230748) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940559313576148996) (lf 100061330079798) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8523735143) (lf 891806193835098154) (lf 8523735143) (lf 8523735143)) (lf 126450682626059)) (node (node (lf 125355869642914) (lf 4832264232) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062963875027648652) (lf 981890280339488832) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1040507) (lf 999910177346502668) (lf 1040507) (lf 1040507)) (lf 105561572507659))) (node (node (node (lf 1155085) (lf 136348770959466) (lf 1155085) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 9150404810258172526636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510321755) (lf 1117015860944044118) (lf 6510321755) (lf 6510321755)) (node (lf 3293515) (lf 999913477492047908) (lf 3293515) (lf 3293515))) (node (node (lf 10182836929063844724740) (lf 8456306712) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823350956063) (lf 105560230330420) (lf 69823350956063) (lf 69823350956063)) (node (lf 1108016365720846534) (lf 101165002981396) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506559) (lf 1071978770393317446) (lf 3506559) (lf 3506559))) (node (node (lf 12819095703) (lf 864776897476165660) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 1026920777310191670) (lf 48933703852103) (lf 48933703852103)) (node (lf 958563) (lf 891820487486259268) (lf 958563) (lf 958563)) (lf 94567328989228)) (node (node (lf 8486322024707295297670) (lf 100062672109608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 1026932871938015304) (lf 1712209) (lf 1712209)) (node (lf 17249018049) (lf 7969732111551181389844) (lf 17249018049) (lf 17249018049)) (lf 981896878013235276)))) (node (node (node (node (lf 1204359) (lf 9329164374) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 981896874993221672) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569875) (lf 123152416637000) (lf 14698569875) (lf 14698569875)) (node (lf 3522841) (lf 972878684648833046) (lf 3522841) (lf 3522841))) (node (node (lf 1302673) (lf 125351036780568) (lf 1302673) (lf 1302673)) (node (lf 11363716796102272647188) (lf 8265060173910305767468) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12986944727638820388896) (lf 9150621008329054142554) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3514795) (lf 972878685991010346) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 123153758814232) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 125351037157428) (lf 106115557171377) (lf 106115557171377)) (node (lf 991273) (lf 747685508200841248) (lf 991273) (lf 991273)) (lf 8455913483)) (node (node (lf 8265006124671624773776) (lf 8265123215508996046876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1679437) (lf 100064014712886) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 7674521151578461880332) (lf 958565) (lf 958565)) (lf 100064618414134))) (node (node (node (lf 10000375941) (lf 119855223881739) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 119855223881768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348809) (lf 1117004865827684428) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391789) (lf 999889287967440928) (lf 3391789) (lf 3391789))) (node (node (lf 9731940489) (lf 5771788312) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 9150566939844758159404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 1117018059967381604) (lf 1859683) (lf 1859683)) (node (lf 3482023) (lf 891817192172601406) (lf 3482023) (lf 3482023))) (node (node (lf 51129505521677) (lf 1035913683047612444) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 1117019159478976564) (lf 13624713411) (lf 13624713411)) (node (lf 893005) (lf 122056797650980) (lf 893005) (lf 893005)) (lf 94560953106443)) (node (node (lf 15235113123) (lf 864785690750451752) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 918839885556187200) (lf 114912724082829) (lf 114912724082829)) (node (lf 136356019617974) (lf 7453250294686092181516) (lf 136356019617974) (lf 136356019617974)) (lf 105562444988480))) (node (node (node (lf 9195012228) (lf 1117018059967332363) (lf 9195012228) (lf 9195012228)) (node (lf 11745452199) (lf 94562832252972) (lf 11745452199) (lf 11745452199)) (node (lf 12765696388745191374874) (lf 9150621000632472748108) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3309887) (lf 828755800930730020) (lf 3309887) (lf 3309887))) (node (node (lf 10403111059) (lf 1026926274868150296) (lf 10403111059) (lf 10403111059)) (node (lf 104466222497946) (lf 100060390408244) (lf 104466222497946) (lf 104466222497946)) (node (lf 129757741858980) (lf 130856782831726) (lf 129757741858980) (lf 129757741858980)) (node (lf 3375485) (lf 1071971072872398928) (lf 3375485) (lf 3375485))) (node (node (lf 846763051944411276) (lf 1035913683047710748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15369609413) (lf 1035927976699035702) (lf 15369609413) (lf 15369609413)) (node (lf 16040902830) (lf 891809492369981488) (lf 16040902830) (lf 16040902830)) (lf 136347495235595)) (node (node (lf 125355869642884) (lf 123151745187880) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 1071978766501003276) (lf 893021) (lf 893021)) (lf 119852807815179))) (node (node (node (lf 81000834017446539126980612) (lf 85764591550488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995961004) (lf 8043645201829859950636) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321693) (lf 125352782102614) (lf 6510321693) (lf 6510321693)) (node (lf 3359063) (lf 8781415882289246978086) (lf 3359063) (lf 3359063))) (node (node (lf 1237015) (lf 112157300195352) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 5771952180) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720617126) (lf 122055723909140) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 94560952975371) (lf 1071978771064406096) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 35736342732825) (lf 85767678918684) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436416069) (lf 8265123229802647207990) (lf 5436416069) (lf 5436416069)) (node (lf 974931) (lf 909835985507401798) (lf 974931) (lf 974931)) (lf 100064618266676)) (node (node (lf 3288670245) (lf 981890277923356712) (lf 3288670245) (lf 3288670245)) (node (lf 6510223433) (lf 112158642372680) (lf 6510223433) (lf 6510223433)) (node (lf 3260675) (lf 7674737328758622568468) (lf 3260675) (lf 3260675)) (lf 1035940071326973963))))) (node (node (node (node (node (lf 286725) (lf 119852807929867) (lf 286725) (lf 286725)) (node (lf 11745468587) (lf 105561572507688) (lf 11745468587) (lf 11745468587)) (node (lf 114912791199888) (lf 7114244168) (lf 114912791199888) (lf 114912791199888)) (node (lf 3514795) (lf 7969714098252183502870) (lf 3514795) (lf 3514795))) (node (node (lf 112710479093893) (lf 1026906483658555416) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 864785694911365164) (lf 1466419) (lf 1466419)) (node (lf 1008928926708908190) (lf 136347898544214) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359067) (lf 909828290939273254) (lf 3359067) (lf 3359067))) (node (node (lf 100065692762246) (lf 7114244120) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 7114129460) (lf 1581121) (lf 1581121)) (node (lf 843849) (lf 101165137199126) (lf 843849) (lf 843849)) (lf 9060401176)) (node (node (lf 87046201075363972919820304) (lf 85769021095964) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979607107) (lf 981884782781349942) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 122059347787850) (lf 811059) (lf 811059)) (lf 125351036878859))) (node (node (node (lf 1335443) (lf 1026940568519524363) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 112158642372648) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14497235140) (lf 125352782102600) (lf 14497235140) (lf 14497235140)) (node (lf 3391773) (lf 7969903249436533407766) (lf 3391773) (lf 3391773))) (node (node (lf 1695883) (lf 864785690750451736) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 981879282807259180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025113761) (lf 8486529217773582450784) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506533) (lf 909828291610361904) (lf 3506533) (lf 3506533))) (node (node (lf 120407060603027) (lf 136347495776280) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695649) (lf 1026940568519524404) (lf 141300197695649) (lf 141300197695649)) (node (lf 58830516477995) (lf 936836692550746144) (lf 58830516477995) (lf 58830516477995)) (lf 918820090991050763)) (node (node (lf 2886000675) (lf 8486511165991677591580) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 1008911876090298432) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 7453178237092054122508) (lf 8121147479) (lf 8121147479)) (lf 981884780365135883))) (node (node (node (lf 13221798021) (lf 1035951066443415563) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 1035953265466703912) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882073) (lf 981896876067078220) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260721) (lf 936849888300892192) (lf 3260721) (lf 3260721))) (node (node (lf 11879456905) (lf 136347495333912) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 9150593961442522431532) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 136347898544234) (lf 15504023779) (lf 15504023779)) (node (lf 3473779) (lf 909834889216999492) (lf 3473779) (lf 3473779))) (node (node (lf 10478164980977407000588) (lf 774704902646890524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235342531) (lf 864791188845625398) (lf 15235342531) (lf 15235342531)) (node (lf 15906676941) (lf 891803994811842598) (lf 15906676941) (lf 15906676941)) (lf 9328721960)) (node (node (lf 55528357437477) (lf 1008900880973791272) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724033677) (lf 1116998268757917760) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905775325369) (lf 909828289194442764) (lf 136905775325369) (lf 136905775325369)) (lf 1026926274868150283))) (node (node (node (lf 221195) (lf 1117019159478976523) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 94566456131628) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 1026940568519524438) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473729) (lf 882806693040783396) (lf 3473729) (lf 3473729))) (node (node (lf 7748434236364146507923) (lf 5771952152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548445) (lf 100062672109620) (lf 1548445) (lf 1548445)) (node (lf 7449927751) (lf 765688911594078220) (lf 7449927751) (lf 7449927751)) (node (lf 3506557) (lf 999913479639531588) (lf 3506557) (lf 3506557))) (node (node (lf 10805829787) (lf 9150404801462079504412) (lf 10805829787) (lf 10805829787)) (node (lf 113263053914246) (lf 8265060179407863906358) (lf 113263053914246) (lf 113263053914246)) (node (lf 909421) (lf 107764488667204) (lf 909421) (lf 909421)) (lf 94567328710700)) (node (node (lf 88859811120685952352403462) (lf 8456142888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 1035933474525855808) (lf 13893198023) (lf 13893198023)) (node (lf 17181802684) (lf 828747003763834900) (lf 17181802684) (lf 17181802684)) (lf 126452897726536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 123151745351720) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1026940568519524424) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 999889287296352278) (lf 3293453) (lf 3293453))) (node (node (lf 7526974222789667537028) (lf 94560953106456) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 1008900880974020652) (lf 12282388643) (lf 12282388643)) (node (lf 122610177917086) (lf 9150593986731289870426) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490139) (lf 1071957877524906022) (lf 3490139) (lf 3490139))) (node (node (lf 48929945346069) (lf 1026940568519524376) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047604256) (lf 1008918473160097844) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 991333) (lf 972859992011636758) (lf 991333) (lf 991333)) (lf 123151744958475)) (node (node (lf 106113677893777) (lf 8265060165114212745244) (lf 106113677893777) (lf 106113677893777)) (node (lf 120410416455883) (lf 9150593966940080570422) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 1071975467697684568) (lf 2023635) (lf 2023635)) (lf 136347495333895))) (node (node (node (lf 1409392645) (lf 119855827992666) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 126450683002920) (lf 95119232770189) (lf 95119232770189)) (node (lf 14497120404) (lf 136347495776328) (lf 14497120404) (lf 14497120404)) (node (lf 3522845) (lf 1071978767172091926) (lf 3522845) (lf 3522845))) (node (node (lf 1433759) (lf 1008900880973791256) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 94565114232876) (lf 105015777091751) (lf 105015777091751)) (node (lf 141302345441441) (lf 1035951066711900256) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457387) (lf 1071957878195994672) (lf 3457387) (lf 3457387))) (node (node (lf 8043492070650799079562) (lf 85765396955164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445602264933595545760) (lf 1026943867054456884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 109412288167125515646877738) (lf 747687707224096804) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1026906483658555403)) (node (node (lf 11476967587) (lf 1026906484061798428) (lf 11476967587) (lf 11476967587)) (node (lf 100344237589254090412032012) (lf 1116998268757803072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523800631) (lf 6051252709085342334988) (lf 8523800631) (lf 8523800631)) (lf 100064618692662))) (node (node (node (lf 1122439) (lf 1117015860944044043) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 1117019159478976552) (lf 4228243499) (lf 4228243499)) (node (lf 66526426767385) (lf 8486511192379956658252) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424565) (lf 7674728328156437577760) (lf 3424565) (lf 3424565))) (node (node (lf 14027202705) (lf 1026920777309929496) (lf 14027202705) (lf 14027202705)) (node (lf 12684976283) (lf 1026915281496997932) (lf 12684976283) (lf 12684976283)) (node (lf 15504007331) (lf 792710508083281932) (lf 15504007331) (lf 15504007331)) (node (lf 3408249) (lf 122059079745606) (lf 3408249) (lf 3408249))) (node (node (lf 103914654638235) (lf 774704904928591900) (lf 103914654638235) (lf 103914654638235)) (node (lf 1613893) (lf 864791191127326774) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 122056931868710) (lf 1957999) (lf 1957999)) (lf 123154362794024)) (node (node (lf 125905692565667) (lf 94566456066088) (lf 125905692565667) (lf 125905692565667)) (node (lf 936861435992506508) (lf 8486484164185122619456) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153058410315055288) (lf 7453340366678639755276) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1116998269764829248))) (node (node (node (lf 1269899) (lf 126453166358630) (lf 1269899) (lf 1269899)) (node (lf 4362477613) (lf 8264961094718503436332) (lf 4362477613) (lf 4362477613)) (node (lf 122060489244826) (lf 1026943867054456918) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227973) (lf 122058140057636) (lf 3227973) (lf 3227973))) (node (node (lf 29139004497941) (lf 126450682888216) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 981890277923356724) (lf 1564735) (lf 1564735)) (node (lf 127008828350631) (lf 720657313366802452) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408255) (lf 8781587036667273412678) (lf 3408255) (lf 3408255))) (node (node (lf 10671579287) (lf 8265006121918684200988) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 918834387998048310) (lf 44535120453701) (lf 44535120453701)) (node (lf 892977) (lf 14899675272) (lf 892977) (lf 892977)) (lf 1026915279751708683)) (node (node (lf 1035923583015338118) (lf 1008906378532012072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 112155958018120) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884832075838) (lf 7969714097152671875092) (lf 1720444884832075838) (lf 1720444884832075838)) (lf 136348770959432)))) (node (node (node (node (lf 1335429) (lf 136347495612427) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 136347495497768) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 119855223881800) (lf 1728707) (lf 1728707)) (node (lf 3408153) (lf 7969786155846221561878) (lf 3408153) (lf 3408153))) (node (node (lf 81605370723245044590002182) (lf 112155286634520) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 29140480991253) (lf 1116987273641525292) (lf 29140480991253) (lf 29140480991253)) (node (lf 1585320401323098144) (lf 9150612001129799385178) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3408225) (lf 8781559997477323096102) (lf 3408225) (lf 3408225))) (node (node (lf 1261056275853262868) (lf 1026943867054456856) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691389089) (lf 112158642372660) (lf 106115691389089) (lf 106115691389089)) (node (lf 8120999977) (lf 765696608175472666) (lf 8120999977) (lf 8120999977)) (lf 136348502523928)) (node (node (lf 864779649745649808) (lf 981870486714236956) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 981897982156300426) (lf 1026920779055136822) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 7969660049559096819724) (lf 1728691) (lf 1728691)) (lf 9060728884))) (node (node (node (lf 10000343173) (lf 1117012562409111563) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 1026940568519524392) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104419557713788998) (lf 1008918473160179788) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162411) (lf 7453250302382673575962) (lf 3162411) (lf 3162411))) (node (node (lf 3288473613) (lf 94566456066072) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 8412697176895033917484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153045214564909216) (lf 123153758896224) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375473) (lf 999917876343930928) (lf 3375473) (lf 3375473))) (node (node (lf 15944730714125) (lf 981870486713860124) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 125351439925300) (lf 5033730115) (lf 5033730115)) (node (lf 7315742797) (lf 891802895300214820) (lf 7315742797) (lf 7315742797)) (lf 1116978477548142603)) (node (node (lf 12013854883) (lf 1116978477951549468) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114897932) (lf 8265060184905422045248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712130791) (lf 828752500785184780) (lf 16712130791) (lf 16712130791)) (lf 1116992772475125814))) (node (node (node (lf 79174032212100) (lf 1035953265466703883) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702695) (lf 136347898544168) (lf 11879702695) (lf 11879702695)) (node (lf 51133398212635) (lf 1026932872340865100) (lf 51133398212635) (lf 51133398212635)) (node (lf 3359031) (lf 8781587015776552484896) (lf 3359031) (lf 3359031))) (node (node (lf 10403094675) (lf 105558888153112) (lf 10403094675) (lf 10403094675)) (node (lf 12013887643) (lf 1116987273641803820) (lf 12013887643) (lf 12013887643)) (node (lf 125909316706469) (lf 122056529059872) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539321) (lf 122059348181066) (lf 3539321) (lf 3539321))) (node (node (lf 720662262378037388) (lf 981870486713958428) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13758931139) (lf 981884780365283382) (lf 13758931139) (lf 13758931139)) (node (lf 8523735119) (lf 122057200304170) (lf 8523735119) (lf 8523735119)) (lf 126453166161960)) (node (node (lf 1026915284114751620) (lf 112155286732840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 8412724209487914467392) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 8781559983183671934988) (lf 1007723) (lf 1007723)) (lf 112155286896651))) (node (node (node (lf 42334217707533) (lf 8456585227) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751783085) (lf 819749698637578284) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869901) (lf 123153758814294) (lf 6241869901) (lf 6241869901)) (node (lf 3375437) (lf 999917875538624548) (lf 3375437) (lf 3375437))) (node (node (lf 10537312403) (lf 981896874993221656) (lf 10537312403) (lf 10537312403)) (node (lf 11732417495893667069982) (lf 1116998268757737524) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1108016365720846502) (lf 891794099207192596) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539327) (lf 999913480042184778) (lf 3539327) (lf 3539327))) (node (node (lf 14966579351) (lf 9150449837458353291292) (lf 14966579351) (lf 14966579351)) (node (lf 5436416071) (lf 100062672371766) (lf 5436416071) (lf 5436416071)) (node (lf 958547) (lf 936856483760046148) (lf 958547) (lf 958547)) (lf 1116987273641295883)) (node (node (lf 26940786663461) (lf 1116992771199516712) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 1035940071326974024) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248821441) (lf 972878684514615316) (lf 17248821441) (lf 17248821441)) (lf 981896874993221643)))) (node (node (node (node (lf 1335431) (lf 1008926172358901850) (lf 1335431) (lf 1335431)) (node (lf 11068262641749675245580) (lf 1008918473160097832) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14564352197) (lf 1117015860944044104) (lf 14564352197) (lf 14564352197)) (node (lf 3195163) (lf 122058139942934) (lf 3195163) (lf 3195163))) (node (node (lf 1433745) (lf 126450682626072) (lf 1433745) (lf 1433745)) (node (lf 1387172460461588500) (lf 8412634126500250615852) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025179345) (lf 1035947769519194202) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539297) (lf 8781541985277836836906) (lf 3539297) (lf 3539297))) (node (node (lf 10404098780955983101962) (lf 1035953265466703896) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115557171361) (lf 7114244148) (lf 106115557171361) (lf 106115557171361)) (node (lf 598057) (lf 792721504474628128) (lf 598057) (lf 598057)) (lf 85764591550471)) (node (node (lf 1008911880453079184) (lf 8412697168098940895260) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388921925) (lf 1116992771602710582) (lf 44535388921925) (lf 44535388921925)) (node (lf 958517) (lf 7969669056758351577100) (lf 958517) (lf 958517)) (lf 100064886849590))) (node (node (node (lf 11074117765) (lf 119856096591962) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 1026943867054456872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769431) (lf 112158642454604) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440941) (lf 999890387479085088) (lf 3440941) (lf 3440941))) (node (node (lf 10805715085) (lf 123151745187864) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 981879285223211052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 125352782151780) (lf 7181475939) (lf 7181475939)) (node (lf 3506545) (lf 909831590682116158) (lf 3506545) (lf 3506545))) (node (node (lf 51129237020685) (lf 1116978477548240924) (lf 51129237020685) (lf 51129237020685)) (node (lf 14161584323) (lf 126452293746740) (lf 14161584323) (lf 14161584323)) (node (lf 892973) (lf 1071946880395362340) (lf 892973) (lf 892973)) (lf 3489988619)) (node (node (lf 8338730055520019054755) (lf 94562832187432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871749) (lf 981890277923536960) (lf 130305886871749) (lf 130305886871749)) (node (lf 2039929) (lf 999892585160196108) (lf 2039929) (lf 2039929)) (lf 918839882200645643))) (node (node (node (lf 9664798854) (lf 125352782102539) (lf 9664798854) (lf 9664798854)) (node (lf 12819226795) (lf 1008900880973856812) (lf 12819226795) (lf 12819226795)) (node (lf 12765696388745191309338) (lf 1117004865827848268) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3350935) (lf 828759099465662500) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 1035933474257109016) (lf 12013723795) (lf 12013723795)) (node (lf 103366039781530) (lf 100061329932340) (lf 103366039781530) (lf 103366039781530)) (node (lf 125909249589412) (lf 666609719791747084) (lf 125909249589412) (lf 125909249589412)) (node (lf 3391869) (lf 122060287705176) (lf 3391869) (lf 3391869))) (node (node (lf 846764701413179532) (lf 1116978477548339228) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13758931077) (lf 100062672257078) (lf 13758931077) (lf 13758931077)) (node (lf 131407076245678) (lf 936845488643768368) (lf 131407076245678) (lf 131407076245678)) (lf 136348770959400)) (node (node (lf 1368103) (lf 125351036878888) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 1008911878103760960) (lf 14027448523) (lf 14027448523)) (node (lf 1711434936395595868) (lf 6051207677487115059220) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 123154362794056))) (node (node (node (lf 95118293082253) (lf 774704900767711256) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318457409680) (lf 8265006130714777223212) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241755165) (lf 126450951569494) (lf 6241755165) (lf 6241755165)) (node (lf 3408215) (lf 828759099599880230) (lf 3408215) (lf 3408215))) (node (node (lf 47830433718291) (lf 112158642372632) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575583) (lf 119852807815220) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 720658412878430230) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 105557411430411) (lf 1071978771601277016) (lf 105557411430411) (lf 105557411430411))) (node (node (lf 53328528777241) (lf 981870486714122268) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973286981) (lf 8412697182392592056374) (lf 5973286981) (lf 5973286981)) (node (lf 974899) (lf 936857583271673926) (lf 974899) (lf 974899)) (lf 105557411659787)) (node (node (lf 1400875) (lf 1008911876090232872) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 119852807929928) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293443) (lf 7969885233938512265236) (lf 3293443) (lf 3293443)) (lf 1035940073810214988))))) (node (node (node (node (node (lf 548869) (lf 123154362794070) (lf 548869) (lf 548869)) (node (lf 11611234467) (lf 112155286896680) (lf 11611234467) (lf 11611234467)) (node (lf 1008921229322190992) (lf 136347495612488) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567))) (node (node (lf 112711552835717) (lf 1035913683047514136) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 918828887084433452) (lf 3691421747) (lf 3691421747)) (node (lf 123160269373598) (lf 8412724223781565628506) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391835) (lf 936849888703545382) (lf 3391835) (lf 3391835))) (node (node (lf 100066162565254) (lf 136347495612440) (lf 100066162565254) (lf 100066162565254)) (node (lf 35738356162593) (lf 136347495497780) (lf 35738356162593) (lf 35738356162593)) (node (lf 843817) (lf 882787999464062998) (lf 843817) (lf 843817)) (lf 119855827861528)) (node (node (lf 106113677910173) (lf 1116978477548503068) (lf 106113677910173) (lf 106113677910173)) (node (lf 99739700883462732043010058) (lf 8412724203990356328502) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 972891877848842320) (lf 679987) (lf 679987)) (lf 126452897726516))) (node (node (node (lf 1597587) (lf 1026940571136852058) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 119852807929896) (lf 97318390292645) (lf 97318390292645)) (node (lf 14497235092) (lf 126450951569480) (lf 14497235092) (lf 14497235092)) (node (lf 3440925) (lf 7969930271034297679894) (lf 3440925) (lf 3440925))) (node (node (lf 1302663) (lf 94562832187416) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 1008900880974135340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490593) (lf 1026943867457142880) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359083) (lf 936849889374634032) (lf 3359083) (lf 3359083))) (node (node (lf 14698127515) (lf 8456585240) (lf 14698127515) (lf 14698127515)) (node (lf 141300197630113) (lf 119853881704500) (lf 141300197630113) (lf 141300197630113)) (node (lf 109412288176133265261609034) (lf 972865489569775648) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 85767678558219)) (node (node (lf 3422871587) (lf 1008892085552283676) (lf 3422871587) (lf 3422871587)) (node (lf 44535388872717) (lf 1026926274868215872) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 7969687071156861091852) (lf 8121147447) (lf 8121147447)) (lf 1008906378532012043))) (node (node (node (lf 7231862348606289805445) (lf 1035951068926492768) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 125351439925288) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769417) (lf 9150566957436944203852) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277107) (lf 972878685319921696) (lf 3277107) (lf 3277107))) (node (node (lf 14026940553) (lf 8456142872) (lf 14026940553) (lf 14026940553)) (node (lf 136352328261814) (lf 1008900882987483180) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 91268592869414) (lf 15369789635) (lf 15369789635)) (node (lf 3506547) (lf 936856486981271620) (lf 3506547) (lf 3506547))) (node (node (lf 10478164982626875768844) (lf 8043555121041219354652) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161633475) (lf 8043645207327418089526) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 909818393321357350) (lf 15906676909) (lf 15906676909)) (lf 112155286634507)) (node (node (lf 55528894308389) (lf 1026915279751708712) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323533) (lf 105561572687936) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303956054201) (lf 936849886958714892) (lf 141303956054201) (lf 141303956054201)) (lf 1035933474257109003))) (node (node (node (lf 352267) (lf 1117019160754192486) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 819749695013699628) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 119853881704534) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506497) (lf 909828290805055524) (lf 3506497) (lf 3506497))) (node (node (lf 1220629) (lf 119852807815192) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 1116992771199516724) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 792710509358350348) (lf 7449927719) (lf 7449927719)) (node (lf 3539325) (lf 1071978770259099716) (lf 3539325) (lf 3539325))) (node (node (lf 10805829783) (lf 864776895194464284) (lf 10805829783) (lf 10805829783)) (node (lf 126457193447558) (lf 8412634131997808754742) (lf 126457193447558) (lf 126457193447558)) (node (lf 909393) (lf 108864000294982) (lf 909393) (lf 909393)) (lf 918828887084204043)) (node (node (lf 127005875298467) (lf 100060390408232) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 1116998268758081600) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884832141422) (lf 7969687075554907602964) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 126450682888203)))) (node (node (node (node (lf 1106053) (lf 126450683002891) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 125351037042728) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 1035947767908483144) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 7969741119849947774998) (lf 3211535) (lf 3211535))) (node (node (lf 7527046280383705464964) (lf 3489988632) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1026915279751938092) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 1008926171754922074) (lf 1843297) (lf 1843297)) (node (lf 3539291) (lf 7453376409769309945894) (lf 3539291) (lf 3539291))) (node (node (lf 48930482233367) (lf 1035947767908483096) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926222913568) (lf 1026932871938015284) (lf 175926222913568) (lf 175926222913568)) (node (lf 827465) (lf 122055858126870) (lf 827465) (lf 827465)) (lf 125353386082328)) (node (node (lf 123705863938193) (lf 8412634117704157593628) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410282221763) (lf 1008906380545622070) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 130856782987374) (lf 2023603) (lf 2023603)) (lf 136348502523956))) (node (node (node (lf 2483134469) (lf 119853881704459) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 136347495612456) (lf 130303739125925) (lf 130303739125925)) (node (lf 48934106488855) (lf 8456585288) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277089) (lf 6051252716781923729434) (lf 3277089) (lf 3277089))) (node (node (lf 1695903) (lf 1026915279751708696) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 1116987273641639980) (lf 135802505339063) (lf 135802505339063)) (node (lf 141302345375905) (lf 9150621011627589025888) (lf 141302345375905) (lf 141302345375905)) (node (lf 3506539) (lf 999907980739133488) (lf 3506539) (lf 3506539))) (node (node (lf 1286173) (lf 819740897712603164) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595480224) (lf 123152416636980) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1941613) (lf 765702105733611556) (lf 1941613) (lf 1941613)) (lf 1035913683047514123)) (node (node (lf 12013838499) (lf 1035913683316555804) (lf 12013838499) (lf 12013838499)) (node (lf 100344827885064449117683724) (lf 105561572573248) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798679) (lf 828750301761896460) (lf 7986798679) (lf 7986798679)) (lf 100062672109579))) (node (node (node (lf 1237127) (lf 123153758814219) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 126452293746728) (lf 4228243495) (lf 4228243495)) (node (lf 16711950553) (lf 1008918473831350348) (lf 16711950553) (lf 16711950553)) (node (lf 3473717) (lf 7674737335355692335136) (lf 3473717) (lf 3473717))) (node (node (lf 1812111379) (lf 100062672109592) (lf 1812111379) (lf 1812111379)) (node (lf 12819259563) (lf 1035922479409578028) (lf 12819259563) (lf 12819259563)) (node (lf 1876069) (lf 936825696159399948) (lf 1876069) (lf 1876069)) (node (lf 3424633) (lf 1071965575314260038) (lf 3424633) (lf 3424633))) (node (node (lf 86322065875085) (lf 9150359765465805717532) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 9150449851752004452406) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960551) (lf 1071947979906990118) (lf 7449960551) (lf 7449960551)) (lf 123151745089547)) (node (node (lf 125905692565637) (lf 100059182432296) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062963875027697804) (lf 981890278997311552) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905708208312) (lf 7969885229540465754124) (lf 136905708208312) (lf 136905708208312)) (lf 1116998268757737483))) (node (node (node (lf 1400971) (lf 136347495776263) (lf 1400971) (lf 1400971)) (node (lf 4362477609) (lf 8412535047308448284716) (lf 4362477609) (lf 4362477609)) (node (lf 122060489179290) (lf 1035951066443415638) (lf 122060489179290) (lf 122060489179290)) (node (lf 3342661) (lf 1071957877390688292) (lf 3342661) (lf 3342661))) (node (node (lf 29138736029701) (lf 7114129432) (lf 29138736029701) (lf 29138736029701)) (node (lf 69823350956087) (lf 1008911876090232884) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143297191) (lf 738671711876317204) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441023) (lf 999917877820325958) (lf 3441023) (lf 3441023))) (node (node (lf 12819095707) (lf 8412580074508629049372) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 981884780365398070) (lf 48933166964805) (lf 48933166964805)) (node (lf 663601) (lf 130854232850542) (lf 663601) (lf 663601)) (lf 1035922479140667403)) (node (node (lf 1035927981061849222) (lf 1026920777309929512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 981896874993221704) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902529086) (lf 999887088138846228) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 9060728904)))) (node (node (node (node (lf 1597573) (lf 9060728918) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 8456306728) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728659) (lf 1026943867054456904) (lf 1728659) (lf 1728659)) (node (lf 3424537) (lf 8781442895090918227990) (lf 3424537) (lf 3424537))) (node (node (lf 1187979) (lf 5771690008) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703204) (lf 94566456295468) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1585320401323032608) (lf 1026940570264436826) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3440993) (lf 999917875672842278) (lf 3440993) (lf 3440993))) (node (node (lf 1261056276323049494) (lf 1035951066443415576) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 141300197744817) (lf 119852807929908) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778593321) (lf 792718205939744794) (lf 6778593321) (lf 6778593321)) (lf 136347495104523)) (node (node (lf 1008894837821505680) (lf 1008892084881113116) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 981896882577490058) (lf 1035927978309894198) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 135255098540210) (lf 5682272791614206427148) (lf 135255098540210) (lf 135255098540210)) (lf 8456142859))) (node (node (node (lf 11074084997) (lf 1117012563684425818) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 119853881704488) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104419557713788950) (lf 1026932871938097228) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3309867) (lf 972878684917268506) (lf 3309867) (lf 3309867))) (node (node (lf 3288604689) (lf 4832264216) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 8486484153190006341676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564843680) (lf 1117015861346893920) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408241) (lf 8781623053369664536624) (lf 3408241) (lf 3408241))) (node (node (lf 18143888187405) (lf 1008892084880736284) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644392003) (lf 1117018059967332404) (lf 6644392003) (lf 6644392003)) (node (lf 7315742765) (lf 936838891574001700) (lf 7315742765) (lf 7315742765)) (lf 1116978478823964700)) (node (node (lf 15235080355) (lf 94561490010152) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 8412634137495366893632) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130743) (lf 7453223273088327909388) (lf 16712130743) (lf 16712130743)) (lf 100064618856502))) (node (node (node (lf 79174032212100) (lf 125351439925259) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243183) (lf 819749693805723692) (lf 12819243183) (lf 12819243183)) (node (lf 50033349713947) (lf 1026932873683042380) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424567) (lf 999917875270189088) (lf 3424567) (lf 3424567))) (node (node (lf 12013707411) (lf 981890277923356696) (lf 12013707411) (lf 12013707411)) (node (lf 104466222563498) (lf 94566456573996) (lf 104466222563498) (lf 104466222563498)) (node (lf 130307497435301) (lf 14899675259) (lf 130307497435301) (lf 130307497435301)) (node (lf 3187075) (lf 972891881070067792) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228692) (lf 1008892084880834588) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 125907840311491) (lf 1008906378532159542) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324327) (lf 101166882029616) (lf 69826438324327) (lf 69826438324327)) (lf 9329000488)) (node (node (lf 125355399856260) (lf 5771788328) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 8486511185782886891584) (lf 5436465227) (lf 5436465227)) (node (lf 1007707) (lf 999913475881435148) (lf 1007707) (lf 1007707)) (lf 9060401224))) (node (node (node (lf 42334217805837) (lf 136348502573176) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751766673) (lf 864785691287486508) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241869853) (lf 125351439925334) (lf 6241869853) (lf 6241869853)) (node (lf 3457357) (lf 1071978768111616036) (lf 3457357) (lf 3457357))) (node (node (lf 10537312389) (lf 1008918473160097816) (lf 10537312389) (lf 10537312389)) (node (lf 11732696719070564040734) (lf 105561572507700) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1071983720075411622) (lf 936830095480979476) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 100064618266635) (lf 999917878088761418) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 14966841503) (lf 864776898818342940) (lf 14966841503) (lf 14966841503)) (node (lf 5973286983) (lf 1116992771199778870) (lf 5973286983) (lf 5973286983)) (node (lf 1007735) (lf 972885280779075652) (lf 1007735) (lf 1007735)) (lf 1116987274916986924)) (node (node (lf 2751782949) (lf 105557948629032) (lf 2751782949) (lf 2751782949)) (node (lf 5436448841) (lf 112157300195400) (lf 5436448841) (lf 5436448841)) (node (lf 141303889002688) (lf 122058139926548) (lf 141303889002688) (lf 141303889002688)) (lf 981896878281670732)))) (node (node (node (node (lf 1597575) (lf 1008926169741606923) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292772) (lf 1026932871938015272) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14564352149) (lf 123153758814280) (lf 14564352149) (lf 14564352149)) (node (lf 3244315) (lf 7674728322658879438870) (lf 3244315) (lf 3244315))) (node (node (lf 1695889) (lf 136347495235608) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 918828889097732140) (lf 1499191) (lf 1499191)) (node (lf 141302345490649) (lf 1117012562409242714) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391845) (lf 8781559999676346351658) (lf 3391845) (lf 3391845))) (node (node (lf 87421711769747) (lf 125351439925272) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557105825) (lf 136347495612468) (lf 106115557105825) (lf 106115557105825)) (node (lf 8120770601) (lf 101165808287776) (lf 8120770601) (lf 8120770601)) (lf 85764591550475)) (node (node (lf 1008911880453062800) (lf 981870487788011548) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 51132727140427) (lf 918839882200711232) (lf 51132727140427) (lf 51132727140427)) (node (lf 2023543) (lf 6051225687487578062860) (lf 2023543) (lf 2023543)) (lf 918834384642424843))) (node (node (node (lf 13221601413) (lf 1026943869403299936) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 1035951066443415592) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287348761) (lf 8265123241897275113548) (lf 53332287348761) (lf 53332287348761)) (node (lf 3457325) (lf 7674638256163890004000) (lf 3457325) (lf 3457325))) (node (node (lf 11879456909) (lf 125351036878872) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 8412724198492798189612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 1117018060370149476) (lf 7181492323) (lf 7181492323)) (node (lf 3359091) (lf 972881985465417790) (lf 3359091) (lf 3359091))) (node (node (lf 10477894764999764770828) (lf 85770363011100) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235326147) (lf 136347495776308) (lf 15235326147) (lf 15235326147)) (node (lf 7315693645) (lf 765703205245239334) (lf 7315693645) (lf 7315693645)) (lf 100064618266664)) (node (node (lf 1351717) (lf 918828887084204072) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 1008911876090413120) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583256) (lf 7453277316283856453644) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 105558888153099))) (node (node (node (lf 9664798852) (lf 126450951569419) (lf 9664798852) (lf 9664798852)) (node (lf 16040452267) (lf 1026915279751774252) (lf 16040452267) (lf 16040452267)) (node (lf 104576584816600607743361050) (lf 112158642618444) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375425) (lf 7305703376888051138596) (lf 3375425) (lf 3375425))) (node (node (lf 14161207443) (lf 105560230330392) (lf 14161207443) (lf 14161207443)) (node (lf 104465551409306) (lf 981884780365135924) (lf 104465551409306) (lf 104465551409306)) (node (lf 1062975421309026468) (lf 693631317556019212) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3416479) (lf 1071975470918910040) (lf 3416479) (lf 3416479))) (node (node (lf 4228128799) (lf 819740898920677404) (lf 4228128799) (lf 4228128799)) (node (lf 15369543813) (lf 1116992771199664182) (lf 15369543813) (lf 15369543813)) (node (lf 16040706222) (lf 972874285662797872) (lf 16040706222) (lf 16040706222)) (lf 8456044555)) (node (node (lf 56628540153895) (lf 126450682724392) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448519) (lf 8486529200181396406336) (lf 14027448519) (lf 14027448519)) (node (lf 2105581) (lf 828744804740546580) (lf 2105581) (lf 2105581)) (lf 123154631229512))) (node (node (node (lf 112710479126669) (lf 85766739034136) (lf 112710479126669) (lf 112710479126669)) (node (lf 864788446912544912) (lf 8412580083304722071596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025195727) (lf 126452293746774) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424599) (lf 7305703377987562766374) (lf 3424599) (lf 3424599))) (node (node (lf 47832447000599) (lf 119852807929880) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 123151745351732) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 738672811387944982) (lf 843877) (lf 843877)) (lf 9060286488)) (node (node (lf 53330676293661) (lf 1008892084880998428) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973352521) (lf 8486484158687564480566) (lf 5973352521) (lf 5973352521)) (node (lf 1007715) (lf 972886380290703430) (lf 1007715) (lf 1007715)) (lf 9060286516)) (node (node (lf 10994466657705893576714) (lf 1026926274868150312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085556881) (lf 123151745466440) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 999917874464882708) (lf 3318163) (lf 3318163)) (lf 112157300195339))))) (node (node (node (node (node (lf 155659) (lf 123151745466379) (lf 155659) (lf 155659)) (node (lf 11745452195) (lf 5771952168) (lf 11745452195) (lf 11745452195)) (node (lf 123159329751184) (lf 8456421448) (lf 123159329751184) (lf 123159329751184)) (node (lf 3383707) (lf 828752501456273430) (lf 3383707) (lf 3383707))) (node (node (lf 112711552966797) (lf 85769020735512) (lf 112711552966797) (lf 112711552966797)) (node (lf 11289650596080848748562) (lf 94563771940908) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1008928926708908190) (lf 8486511200076538052698) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440987) (lf 972878685722574886) (lf 3440987) (lf 3440987))) (node (node (lf 819742003734659206) (lf 8456421400) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028272) (lf 8456306740) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121016393) (lf 891795198718820374) (lf 8121016393) (lf 8121016393)) (lf 119852807421963)) (node (node (lf 123705863954589) (lf 85770363273244) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291179273090748661770) (lf 8486511180285328752694) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 111830139851395718072385586) (lf 122059750441040) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 126450682724363))) (node (node (node (lf 1597603) (lf 1035947770123173978) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 123151745466408) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761350267028) (lf 1117019159478976584) (lf 118761350267028) (lf 118761350267028)) (node (lf 3473693) (lf 999913476552523798) (lf 3473693) (lf 3473693))) (node (node (lf 1433735) (lf 94563771711512) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 1026915279752052780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 141302345441489) (lf 9150612004428334268512) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391851) (lf 972878686393663536) (lf 3391851) (lf 3391851))) (node (node (lf 14698143899) (lf 136347898544152) (lf 14698143899) (lf 14698143899)) (node (lf 7121298999747529801888) (lf 1117012562409111604) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 109412288176133265261609002) (lf 122056529215520) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 981870486713761803)) (node (node (lf 6644097059) (lf 9150593952646429409308) (lf 6644097059) (lf 6644097059)) (node (lf 51132727140365) (lf 1035933474257174592) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523800679) (lf 999883789067042828) (lf 8523800679) (lf 8523800679)) (lf 1035927976698888203))) (node (node (node (lf 1105927) (lf 123154362876000) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 1117018059967332392) (lf 4228259887) (lf 4228259887)) (node (lf 53332287234073) (lf 981896877409255500) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375413) (lf 122058140024864) (lf 3375413) (lf 3375413))) (node (node (lf 11879587985) (lf 100060390408216) (lf 11879587985) (lf 11879587985)) (node (lf 16644513974) (lf 1026915280154820652) (lf 16644513974) (lf 16644513974)) (node (lf 15369789603) (lf 108860778913862) (lf 15369789603) (lf 15369789603)) (node (lf 3252619) (lf 122058945527876) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397525) (lf 8264916049926136627228) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 8265006136212335362102) (lf 15235375299) (lf 15235375299)) (node (lf 15906480301) (lf 936839991085629478) (lf 15906480301) (lf 15906480301)) (lf 9060401192)) (node (node (lf 55528894341157) (lf 1035922479140667432) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886822541) (lf 8265123235300205346880) (lf 130305886822541) (lf 130305886822541)) (node (lf 140754200477912) (lf 972878683977744396) (lf 140754200477912) (lf 140754200477912)) (lf 1035933476740448320))) (node (node (node (lf 614411) (lf 126452897923174) (lf 614411) (lf 614411)) (node (lf 35737416605737) (lf 819749695953223724) (lf 35737416605737) (lf 35737416605737)) (node (lf 120410684874907) (lf 1117012562409111638) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522881) (lf 936849888569327652) (lf 3522881) (lf 3522881))) (node (node (lf 29138736029715) (lf 123151745351704) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953559197) (lf 100064014286900) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 675621317093015572) (lf 6912794663) (lf 6912794663)) (node (lf 3359103) (lf 8781560015069509140550) (lf 3359103) (lf 3359103))) (node (node (lf 12819112095) (lf 864776896133988380) (lf 12819112095) (lf 12819112095)) (node (lf 126457663250566) (lf 918834386655871030) (lf 126457663250566) (lf 126457663250566)) (node (lf 909361) (lf 114361558433872) (lf 909361) (lf 909361)) (lf 981879282806915083)) (node (node (lf 127005875364007) (lf 918834384642424872) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714443) (lf 105561572851776) (lf 16040714443) (lf 16040714443)) (node (lf 14093884496544902529086) (lf 6051252713483388846100) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 7114129419)))) (node (node (node (node (lf 1138821) (lf 7114244107) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 126450682888232) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 119853881704520) (lf 6107586579) (lf 6107586579)) (node (lf 3293455) (lf 7674611229068567592982) (lf 3293455) (lf 3293455))) (node (node (lf 7527046286980976582794) (lf 105557411561496) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466531) (lf 1035922479140896812) (lf 1466531) (lf 1466531)) (node (lf 53332555735073) (lf 8486529214475047567450) (lf 53332555735073) (lf 53332555735073)) (node (lf 3318163) (lf 7674737338654227218470) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233365) (lf 119853881704472) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691421873) (lf 112157300195380) (lf 106115691421873) (lf 106115691421873)) (node (lf 827433) (lf 1071939183813967894) (lf 827433) (lf 827433)) (lf 126452897726488)) (node (node (lf 123708011454621) (lf 918820093004709916) (lf 123708011454621) (lf 123708011454621)) (node (lf 8043708269824413548682) (lf 1026920777712959542) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 6051198665889813790732) (lf 1859795) (lf 1859795)) (lf 136347495333899))) (node (node (node (lf 4630618117) (lf 1117012562409111559) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 8456421416) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834326425623) (lf 136347898544200) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227943) (lf 828750302701420570) (lf 3227943) (lf 3227943))) (node (node (lf 1695919) (lf 94565113888792) (lf 1695919) (lf 1695919)) (node (lf 135802102669463) (lf 94566456410156) (lf 135802102669463) (lf 135802102669463)) (node (lf 1153045214564909264) (lf 1035951068054077536) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3539307) (lf 8781541988576371720240) (lf 3539307) (lf 3539307))) (node (node (lf 18143888236565) (lf 864776894657396764) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933327044768) (lf 1117015860944044084) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 893035) (lf 792723703497883684) (lf 893035) (lf 893035)) (lf 1035913685531148316)) (node (node (lf 15235063971) (lf 1116978477548781596) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114947084) (lf 918839882871832640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798647) (lf 7453205258689818394636) (lf 7986798647) (lf 7986798647)) (lf 1116992772206690358))) (node (node (node (lf 1368199) (lf 123154631475296) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 136347495776296) (lf 7449600047) (lf 7449600047)) (node (lf 16644833497) (lf 9150593979034708475980) (lf 16644833497) (lf 16644833497)) (node (lf 3506485) (lf 999907979665391648) (lf 3506485) (lf 3506485))) (node (node (lf 1812127763) (lf 100064014286872) (lf 1812127763) (lf 1812127763)) (node (lf 12819259547) (lf 9150620983040286703660) (lf 12819259547) (lf 12819259547)) (node (lf 6778560549) (lf 936825696562053132) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 936859785516154954) (lf 3449251) (lf 3449251))) (node (node (lf 88521223348365) (lf 819740897712701468) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953832472922519257092) (lf 918834384642572342) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523735147) (lf 792727002032767018) (lf 8523735147) (lf 8523735147)) (lf 126452897726504)) (node (node (lf 94569074278532) (lf 105557411659816) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062962225558880396) (lf 9150566950839874437184) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140754200232120) (lf 7674755338759085572108) (lf 140754200232120) (lf 140754200232120)) (lf 105562176995392))) (node (node (node (lf 1663115) (lf 136347495776267) (lf 1663115) (lf 1663115)) (node (lf 4362477585) (lf 819749697295401004) (lf 4362477585) (lf 4362477585)) (node (lf 120410617757850) (lf 123152416637014) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244363) (lf 8781541981979301953572) (lf 3244363) (lf 3244363))) (node (node (lf 29139004465157) (lf 136347495497752) (lf 29139004465157) (lf 29139004465157)) (node (lf 69823350956079) (lf 1026926274868150324) (lf 69823350956079) (lf 69823350956079)) (node (lf 135805189808295) (lf 747678911131074580) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473791) (lf 8781623065464292442182) (lf 3473791) (lf 3473791))) (node (node (lf 14966579355) (lf 8486367050803601473564) (lf 14966579355) (lf 14966579355)) (node (lf 4899528773) (lf 1008906378532274230) (lf 4899528773) (lf 4899528773)) (node (lf 1657385143260282928) (lf 1071961174046523454) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 94565113888779)) (node (node (lf 1035927981531652230) (lf 1035927976698888232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125297862) (lf 1008918473160097864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17249018081) (lf 7305649324896429572116) (lf 17249018081) (lf 17249018081)) (lf 112155958018059)))) (node (node (node (node (lf 1138823) (lf 8456421387) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 112155958018088) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569923) (lf 1035951066443415624) (lf 14698569923) (lf 14698569923)) (node (lf 3490073) (lf 909828289865531414) (lf 3490073) (lf 3490073))) (node (node (lf 1187975) (lf 123151745089560) (lf 1187975) (lf 1187975)) (node (lf 1387172460461703188) (lf 8043699245025388494892) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1585320401054597152) (lf 1035947768177016922) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490145) (lf 909828291207708714) (lf 3490145) (lf 3490145))) (node (node (lf 1261056276323049492) (lf 123152416636952) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 141300197744801) (lf 123151745466420) (lf 141300197744801) (lf 141300197744801)) (node (lf 991305) (lf 738678308946083872) (lf 991305) (lf 991305)) (lf 9060728856)) (node (node (lf 1008911880453079196) (lf 1116978477548617756) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 981897982089117834) (lf 1116992771199942710) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 991349) (lf 828744804203675660) (lf 991349) (lf 991349)) (lf 864791193073483830))) (node (node (node (lf 13221568645) (lf 119855828156506) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 1117012562409111592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777753) (lf 112157300277324) (lf 1777753) (lf 1777753)) (node (lf 3375405) (lf 7969732118148251156512) (lf 3375405) (lf 3375405))) (node (node (lf 5436219409) (lf 112155286732824) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 981879283881033772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214162190496) (lf 9150621013826612281444) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3457393) (lf 1071978768916922416) (lf 3457393) (lf 3457393))) (node (node (lf 51129505521685) (lf 1026906483658653724) (lf 51129505521685) (lf 51129505521685)) (node (lf 13356277955) (lf 125352782102580) (lf 13356277955) (lf 13356277955)) (node (lf 893029) (lf 972867688593031204) (lf 893029) (lf 893029)) (lf 85770362912779)) (node (node (lf 12013887651) (lf 819749693805658152) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323595) (lf 9150503900445091135552) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781943) (lf 7305658327697637818380) (lf 16577781943) (lf 16577781943)) (lf 105562176553024))) (node (node (node (lf 79174032212100) (lf 125353654567012) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040468655) (lf 864785690750517292) (lf 16040468655) (lf 16040468655)) (node (lf 12765696388745191374922) (lf 1035940071595622476) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3522871) (lf 828753601907441700) (lf 3522871) (lf 3522871))) (node (node (lf 14161191059) (lf 1008911876090232856) (lf 14161191059) (lf 14161191059)) (node (lf 104466222563482) (lf 1116987274044571692) (lf 104466222563482) (lf 104466222563482)) (node (lf 129757741859012) (lf 122059750285392) (lf 129757741859012) (lf 129757741859012)) (node (lf 3219847) (lf 122059750834256) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228684) (lf 1026906483658752028) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15369543875) (lf 1026920777310076982) (lf 15369543875) (lf 15369543875)) (node (lf 16040902862) (lf 882802293115224112) (lf 16040902862) (lf 16040902862)) (lf 136348502523944)) (node (node (lf 1026915284114751620) (lf 119852807651368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1008911876761583680) (lf 7449731147) (lf 7449731147)) (node (lf 1007725) (lf 999917873928011788) (lf 1007725) (lf 1007725)) (lf 9328836680))) (node (node (node (lf 80999653353768227677749252) (lf 136347898544139) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 864788446912544912) (lf 864785692227010604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321741) (lf 1117018059967332438) (lf 6510321741) (lf 6510321741)) (node (lf 3490125) (lf 7305676356389798494246) (lf 3490125) (lf 3490125))) (node (node (lf 85771907383428) (lf 1026932871938015256) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575607) (lf 112155286896692) (lf 12953575607) (lf 12953575607)) (node (lf 1108012517094375590) (lf 972858892500008980) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 2684551179) (lf 999917878491414608) (lf 2684551179) (lf 2684551179))) (node (node (lf 1318945) (lf 918820090991411228) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 100064014549046) (lf 48933703852101) (lf 48933703852101)) (node (lf 974947) (lf 122058945134660) (lf 974947) (lf 974947)) (lf 94566456066059)) (node (node (lf 3288670247) (lf 105558888153128) (lf 3288670247) (lf 3288670247)) (node (lf 6510223437) (lf 1117004865827602504) (lf 6510223437) (lf 6510223437)) (node (lf 3195139) (lf 7674728321559367811092) (lf 3195139) (lf 3195139)) (lf 1008918473160097803)))) (node (node (node (node (lf 1335435) (lf 1008926172627337306) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292748) (lf 1035940071326973992) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14161584277) (lf 125351439925320) (lf 14161584277) (lf 14161584277)) (node (lf 3293467) (lf 7969885235038023893014) (lf 3293467) (lf 3293467))) (node (node (lf 1302667) (lf 8456044568) (lf 1302667) (lf 1302667)) (node (lf 34638307680279) (lf 9150503889449974857772) (lf 34638307680279) (lf 34638307680279)) (node (lf 123710025179297) (lf 119855224012890) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424613) (lf 999913477894701098) (lf 3424613) (lf 3424613))) (node (node (lf 10671595675) (lf 125352782102552) (lf 10671595675) (lf 10671595675)) (node (lf 106115288670369) (lf 8456421428) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076801099) (lf 882793497022201888) (lf 61030076801099) (lf 61030076801099)) (lf 774704900767711243)) (node (node (lf 1335331) (lf 9150566931048665137180) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 105558888218688) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 6272586616372495335436) (lf 8523817079) (lf 8523817079)) (lf 100064618528822))) (node (node (node (lf 11074183301) (lf 1026943869671735392) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 123152416636968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426882121) (lf 8412697194487219961932) (lf 66526426882121) (lf 66526426882121)) (node (lf 3506477) (lf 7969786161343779700768) (lf 3506477) (lf 3506477))) (node (node (lf 14026940557) (lf 126450682724376) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184567) (lf 8486511174787770613804) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181459523) (lf 1117019159479009382) (lf 7181459523) (lf 7181459523)) (node (lf 3391859) (lf 122058542874686) (lf 3391859) (lf 3391859))) (node (node (lf 10478164982626875818004) (lf 774704901304713244) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13624729795) (lf 8456585268) (lf 13624729795) (lf 13624729795)) (node (lf 7315693613) (lf 792724803009511462) (lf 7315693613) (lf 7315693613)) (lf 105557411561483)) (node (node (lf 55528357404707) (lf 94563771711528) (lf 55528357404707) (lf 55528357404707)) (node (lf 130305886871693) (lf 1026926274868330560) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303956299993) (lf 8781442889593360089100) (lf 141303956299993) (lf 141303956299993)) (lf 981890277923356683))) (node (node (node (lf 1138699) (lf 126453166194790) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 94565113954348) (lf 12819226791) (lf 12819226791)) (node (lf 12765696388194831515674) (lf 1117004866230616140) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3408193) (lf 7969786163542802956324) (lf 3408193) (lf 3408193))) (node (node (lf 12013756563) (lf 105561572507672) (lf 12013756563) (lf 12013756563)) (node (lf 1581245) (lf 1008906378532012084) (lf 1581245) (lf 1581245)) (node (lf 129757741613220) (lf 720652915320291340) (lf 129757741613220) (lf 129757741613220)) (node (lf 3441021) (lf 130856783380590) (lf 3441021) (lf 3441021))) (node (node (lf 2080595991) (lf 8043600157037493141532) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878448541828) (lf 100064014434358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407076245678) (lf 122057602957360) (lf 131407076245678) (lf 131407076245678)) (lf 94561490010123)) (node (node (lf 88858040197222780681601030) (lf 7113965608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966989007) (lf 1026926275271098432) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 7969669061156398088212) (lf 2105533) (lf 2105533)) (lf 125353386082376))) (node (node (node (lf 112711552868493) (lf 85767678558232) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995960976) (lf 8486367059599694495788) (lf 105564995960976) (lf 105564995960976)) (node (lf 123710025195679) (lf 136347495776342) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490135) (lf 855785095410728998) (lf 3490135) (lf 3490135))) (node (node (lf 819742003734659206) (lf 123151745466392) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 125351037042740) (lf 12819292319) (lf 12819292319)) (node (lf 6913040457) (lf 747680010642702358) (lf 6913040457) (lf 6913040457)) (lf 9328721944)) (node (node (lf 53330676293657) (lf 1026906483658915868) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 981884781439172662) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 122059079352390) (lf 1007667) (lf 1007667)) (lf 9328721972)) (node (node (lf 90068884478223274941366282) (lf 1035933474257109032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329751244) (lf 125351037157448) (lf 123159329751244) (lf 123159329751244)) (node (lf 3449251) (lf 6272586621870053474326) (lf 3449251) (lf 3449251)) (lf 1117004865827602443))))))
set_option maxRecDepth 524288 in
private def p29152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7436246398dba18e2311c6dd0c45199e33486668ca319a432846418cd21902315c6690c55186633486188d2f1a6434b468b8d321a2a33fc6990cfd19de34c86768c531a6431446a58d721aaa33ac6b90ce91a8635c86a08bf71ba42fd466d8dd21a9232dc65b0cd90a1e35882868c5b1ac431645db8dca176a36dc6e30bb51b1636d85da8d871b842ed46bd8dbe176a2c3c6c50b0d191636185868bf71af42c342878c8a0a1a005c5fb001517e62fc800a9faf17547eb45e98ba217a27b7c06d1edd3da60368f689e6301447984f37818a3cda7a2c0c91e890e3e037838e812301a4048408d80d202320f4c04f03d10e460378390872b01bc1ca41f1809e07c20f6c04f03d907ae02781ea83df013c0f7420980da0822083c04d020d016e025805a811701a4045408980d20222047c069011d040602681009e1b01ac786412b80d604aa1b2c05106c90d9e02883669e8f0cfc7a35013806e0672783c04f1e0d40462a185e2a01f13141a440ff809a03fa806c2212017193431ec6b90c7908d605d8069011602240c982350a8e0b9411c427182ca041211ac0bb00d2022c04481950326151c11a8f32848f091c05a830504e140262f9900785ca3c62802c5470791400e0b4849f03290da60288368a00305a42454fff893e385e0b48488865f3d442444327865e177c19341e39d060a8470b41d983b2078a7fec23f1ff702f413f4ff981323fde04e848a88a700d479f4057809600d402b405388aa114c79140318062012c0294ff5806a06727f9c40d1e513fc61ef80b080bb00dc02e4fef870228227f6c6690cce0c321c9c06f07250e5e03783969fd70274057827a9fd30fb47f3c2610ab93f961ef848a9fc7027413f4fe187ce15727efc25d0ab91afe04c80ab04f51a3e36e86bf0b0d183601f80f68bef02b4055855c8127002c049860d0bed18d634786349fbb03443634103809a040a7edc0af080d1b1e026817302010bce0b0806305e519ae363866a8cb306ac11e42f385e6046c30fc6590d1e187a30dc0930c36046a7eccfcb06191b5e0d486d68dab00fc36a4fd788e2103422c4fd181563f420fec06503f93f5612a82389fa7099c1864fcd847208fc05e8fcc9fa3026413f4fcf818e09fa1b1c05107ba0cdc1b1460b8c6a1a3c3054fcd84a609fa7e5c6cd0cc13f262ed86cb0dba1b6a7e3c35909b93f1602680d102053f0e37586858dba1a127e0c26d060d1b3636786cc9f7f19fc34c86f08bd316a42f44fa581763e92373c6e90dce3e6a7dec3ed0ab93ebe1f080b0817302e47d74fbb84c6157236ac1a9039d18ce36a86328c5f1b1c3174105809a04127dcc0c90952066a7dbc03303393c8e2c385db1e461af27dac6070bd13ece2cb86071f353ec60c783309f5f01a401880889f5b053c0c94fab80de3ea61ed80b09f4b01a40a78fa48daf097c02782ab03d118c61f2848a8c37186c306c6d70c19014e05c805281ff034407f45fd8bfa18c27d3c6eb0d4f1b74353460f817a09ea0ecc631012617f430741d183a2004c0ec4fa58072022202cc04b00b11ade027825f035207aa300c6010d6d3e8e028833706c93e8600a8027039d3cd601b8f348bcf179c303c6e70c0e1b6636c85da8caf0fa424546058c0a195a0dac1b3036a1652706c1dd1c193e7e23c817b09253e7603e83d09f37167c32546498dba19227ccc661060d16b62d6836108653e5e20884249f0b176c24a8f850db53e562da85f1057e172a7c9cf4900513e4621b842483a700ec0e94f8f8b5617a27c6c65d1f1705fc18446538dd2194a7c4c47104da3cba7c3c0af09113e1636e86928c9717442f445ff8c960c242ff86609f071b9c37486469f030a5c7a5c5db1e96192a2dec5970b793bae2a883611dd53bbe21c83611ddd1b0607e82a48d071b042c346178d061ba431046038c06185a7bfc4411a153df637486829ef7063c25b4f798bfe195415246798dd219e27bbc2d705b20a3c1044f758c4a3dce367864a9ee301f40c681569edf06e412e82089edb16c421e8f6b81fa10d27b4c25904113d9e2a1835907913d9622684098bde171a1ffc3ff013a10220d6c1ad03560b6a7b1c2d705b601b40d5825b04113d8606a80f69ebf01bc1f1833f072d3d7606880f69eb33d646c283731af93d6e2f785ce9eb30df41ba8d7a9eaf03dc01181d49eab0b8416d4f5385ca178a7a8c09d015a06527a7c05106c53d3605180a900513d2e36786de9e9306b40d785949e8f01441f183628b9b16cc2e6419d818201560258054832f067404c81969e8b128c7a1c3df080d3d0605581989e7f012c06180569e7b095c2af44ad895a178a250c4a10bc53cee1ef84070132121a79cc16903260654799c5f30bc5121603783391e65120624280ad09013cde1ee84069e6b012c06280549e670ed41ed838e9e630f741b14f2f8bb60c1c36d86dd0cbd3cb617485e29e570b9c2f14f2988e617541c085331e4f115c792c5db0d063c8e37486d89e43175429983810a511a7636e869c9e3f175423985411e3b087478dc5db0c7a1ae43704f198a8e178a78bc5d508e60e0422e4f1588e21162789c6c91e231ba43734f0f8b2e168c22185bc9e1b03840954f0b8b2e16942de4f09882610540144f07836209640f84f0588e23c0e2ea840d08ad3c0629c847707513bfe135853b04393bf61fa83f9189d) (ReplayFast.packedGroup 6 0x504429884302f61c42434c2eb0bd1218e311869290bb0eac396906d10c611e46eb482990d2019c03290ba901b0b8c2f143ab87560d323fcc5370db11f1621187a78b1e135a1d5c3ab105241b4431886900c6019c21b87f90f8a0b9c2f88853108611c422d86870d161a1433e86f10d26124c0bb880d0e2210342f48f6d05d61e9c15f832a90a741b422688628ff341b443187f9089a210a3fcc43700c6019c238845b0d0a1a4c249817f0e210eae836886305c60eac2f185ef108617c43e2834d024a1714031841108d611bc38883e5091205fc0b48e2e8f0f1a9484a476d84b60c021d5c06100ca14b41d588530a8a425c3b686af0c8241e21d5c52d20da218c434806700ca0eac2a3885d0ff2425435686770f0e415c6ebc843089a0d323f2c47d07211e1e0338061075e0fd43f2463f8822108a1d5c76d0b3214b443482e30756039483688630ba218fc32085db20ae210c226841108461e1c1a590b88c7f1db4296905487570eac83b8843215242f21d5c63f0bc60eac844463f8a5a18fc83b88432146414442987f90b32375a83bd06d10c641962268f968c7f19cc3369096875741b4431886900ce01942f7884307561db404387f90a7242821d5d06d10c617c43e285ef108621a42e8806100ca14ec135821f0c6e18fc3208f7d0cee176c2cc83ab10a51d461f6855e88130cfc1b4434d8fca41b4431834d0bde210c1fc9065084610448588829101a1a14238843921190d361a687510ed90d36204834d10a60eb62a285e2869b1f94204806700c2178c29685470ff221741a683ac8ea321a4033806100ca1d4429d8269043e18dc33690ba88131024072806100ca1d443c390770c9a18f4170876d0a76070411050778536070483b5065a0ca0d6485ec8530a1a1f9285dd09510b942e629f806100ca071c110863b1ee61a6414c858303bd41961a587e520da218c03080650ff214e485c847708f6210c39685ef0f0e42ec3b690bd0c6e419285ed06d10c617bc33682e3212e178a85dc06700c20ba42f1854510a621741d6c3f520b2423c1d6505580c2019482a50b98696018403387f90a720ec433a88690ba21e1c85bc59b0d85102620487e4a16b1abc3208efea0b702fc0464ef5850a194414a4dd78a5a21a42e8906920b510267cb882900ce01842158425216220343428693216a1024421848108e2124477a8dd707e60ef43fc44098b1641b42048862a16b110438850b38a624162858c06300ce102c208845f105142562979094a15f104421450ad80c20194838509790d2019c032852d212d42ae0439089824a05621d5c06700c242a4844842906960d643f287f907e60eaa854c47108ee20a43fc90a7882242961ac84288a5314d436c866d0a51428e434806700ca14b42a187f921432174828908f2129427e2f984aea13b0a1417682a4a1371b0c3528526a13319b431b509790ba42562a78528a127063c195509185d60b5a847c66d0ce542363498490a1170494235508980c6019c205841108ba20a2843c3f7210b14e41d7508381ea10a2840c4c7098a00a2827c479209d41fe2088468a0fb049483dc41108d541e610f82690ea141de170876ca0eb3f2c1845073831a061c058507184d6087a837c2e10bc541b628c8750a0d7190411050698d4a1b0a833c5db0aea16f2832c22103821d42831c2df0bc5418615d9050a0bf19d4344505d8356082282dc54310ba4164429505180ce0184828505980ce019482550578a5a019c030806508ee1fe42a385430eda217442984bb0a4e1abc32090558442070c3a850539f9216f2828c3f7075d413e031806102fa0502826cfd70d0e1b342de504b8976149a824c6750c4d411e03480bb0161411600881ce811700f40455043807e07527f8c16901923fc2820c3e10ab540fe2a383cea07b118c786503b813a026c2ae503984aa09ea81bc5951e9200a426281d6a06b09ec7d6c0af08053aee0638ebb1f5940ce0b88100a063032c13d502f88a2120a816c3df091140ae228848aa05310442374ebb9f4a08cc18e434386860d042ca461b80ca092c30d4325807a10aa0f1c1e31d750c76192831d0bc518be1ee8368809318bc0245027819609fa812c02301ed0c6618c85e2a0470c04171901ca04302ac0c9501f82c2046a80ec28905b5406e17d80b0a0330fa41b35017866e40561f48f4e9f6b0a54324865f060d3ece19b8f4e9f1f009c1af4f57835a073a78ac2630abd3c062f1854303a11ba67a481d6847717ec32342378476178411b467f8a6e19a22c3c67f0b0d1b9605f83c301190cf62ed866706110cee19e833b0b291b8e13183008dc300cc02a46df8db61b7634b8490857719dc36d40d181a2040211ac039029e08d2159c2b30b1a0aea367c5d11f691b162e88fb28d7300fc7ab46b1807e073a295c5d11f1d14a62e985288a4f174c29545258ba6149a268c5d30a49117e2ea845e88b7175422d44578baa115a0efc59909a1046e031811a809301240ef407980c201e20ffc06503fd01de0308076870f019c1c341e1809207821c2c06707091aae1fb8f008533166c14c42978b360a5a14dc59b05350a562cd82948bcb17442f2445d8baa117222cc5d508b11a7e2ea8f148bdb17442f645eb8ba217aa100c06504011a0e36786828cfb1b3c33e46558d9e195230ac6cf0c291a66367869e8cd3)) (q (ReplayFast.packedGroup 6 0x464402584a31ad54646025804d1a061c3468e91911ad2126c6b551a5876a100a3edc26b061905460528097230a064c25581510bc51c36250804b00a21c346bf80e50152029467c470d809601443ed84a1009a341c38681091a42127c6bf470d809601446b285170e26170c281850d0e19468e2e391a18b1610928cfc4d71d77163c21447db809601443ed91891af908d675d8fa5045e08d28c5c37323150c86254914086330c8418c519d8ca20a6a8cdc5a30b79465e1ba837b1ae1464e2f985e3063612ca8b5c0a9012e465a250d19300a2012c7ac80a9012e100c8c9919b094202a405285fb8846104424544a18bf645ac8c9919b0782128400c800d05c603da8cdc051009636241ba8d7ea32f0f042015193a2d617ec028804b2326126c6bf836f084235da8c9c5fb232e464a8ccc12505120b5a8cbc04b06e60dbc8cac4211ae5464e2fd8051009635ec1bc84211ae146362bd8296a2a71b2c32490f68bf717ec028804b19e533e67cb848a8bf7012c67c85fb0e1e1f6c2278cf68bf7012c0268ce7231a33ac8c88cf70936454c67a41a5834e06942fd5191821a463e2168702a31b127c2518cf706e233d23a7c8610a3a1d3a8c5c36f1ae5214626184d88a0f141c2888850a3131c3c22744f98c920a6a27ac4f90b1213d28c2c0a5012e066a688c59f0bc933a62a3808707a1337e3658cdd8c920a5266dccdd19d6336c0988ce899bb337466f81331a21337609a812f19b945be0528097033645ba8a9c05100960dcc679470f814a1c3c04b819b0152012c8a984891a4d454e8b5870f22a545ae052916b015212248c2518180a2013402583731a0d455e17191568e1f1c3c8b591810df945be025916ea30f14dc6f1470f8e1e1cf62da82bf220d1c3e8b5870f06e6146c0258051009a1cf4683518580a2012c1b98d7e8e1f1e64026804b0e1e013c67f877d009a012c006801b0e8207743f185b3228e1f7c0ea81c519f945d63ed91752307012c6c4518187f21c227dac2851f6945fe136830ca2fb08ec14a517b83e635728bcd0fd0529201617582bc8fb745e43ed8805088e1f523edc43d08821f6a8bcc7090dfa10e438151778b66171a8bac0a9014a12228b9cd69021a340a8b5c0a9014a12248b5516fa2de33c4026804b22e30424681516f809634728b6cd09021233d28b5c04b2282361a8b4c04d00963434693810919f1459e4218690a2cb02a40538051009e16cc8b1c55d09f1458614482b8a2bf15442f2515d85da14ac8adc30722b3199c379485d85d221728abc12502a945563248296a2a71f6c37e817f0f6d1c3e07e87d48e1b1c3c8a3870ca2a307dc697514f9a3207dc68d514d85be0cb28a5c051009635923a3c70f0dfa0d84381473d8e8e03f439e51498a8a137a8a3c051009e451626184f6a287003400d81d4a28302a404b8406a27f004c0f4513d851219be17082d68cd705ac08043d5806e01621c2c015003a00840138f09084d0d3e1ea839b070a0d3c335866ea27702b404e819aa27306d40f44243901a022203bc24300ed44de1a38594a26b025c04a8339008200a2899c35d007e1372898d073096944be36186a509a144b63528688a257040415e4def85be0b5a6ebc2df1bad376e6f78df1085a376a30bc61702810ea62a083a89ea717cc7a9512980660162893c5b50b8d44960b390b8a23f14bc88f85810af2448e26891219f4e179288fc52f20da445288ec5e102ae055401c808ca237130c26b46a38cee1a8a88cc54100ea0ece36186750765445e2ee83d1094e108a88ac47108ad444e23b82bb0d5544462a684bd09a1443e1748547010e08f2886c2ed0611442e01e80908eb72194282875aa21316cc883c5f10b91441635e8ea19ee60a52708ce111cf60a8475045cb889a172a881c06f00d611b2880c0fd1c3537a600f81e89bc742ec2494d919bd2378c0988d90a1ff0a5c32886d30b7943f6350864ca1f70a1487cc0eb052d43de1428296a1eb01a40358158a1e30b9c034806b21e1363e6f381311b1d43ce051809f00de01ac244846ca1e3063c0ab50ef87021342876c38108ad43ae07281588d8316c436050e980de01ac81450e780d201ac0ab50e58d4a1492871c0a1012a09fa870d0690a49437e36186010add1dc6297853b0ee10a962d282a49ef33de437642a5854a43762de86050da5436e20383cca1b3153c76f50d78d061bb286ac2650add434e050809504f536c60998db0a1a309640d881eaa19f00f404642198b3619243348219053506de0db81b90b2943362ef828f219716540dc82daa1931a143498492a18f06a40f550c58b4e17b2861c0c702ce02c2860c3bb0bc542fe0b480b08dcf1b9c36450bd8976077a7e4d0b9016201ac16d4fc39f923c2a305c26b1e5d07f67e1845882bf17bc08dc2c10b9501de10780770c1607f2067c15f019e046a85dc6970db542e6036825b016142c60218028a1531324851c5b70b2942860b580d9020d10261f18408a12f11ec03a83b32092050a844c52520f30bac83bc1fb05a941b634586f10d121a942a784d120af15dc2f24281859e408a13cc281013609e282acf730cc1375e17b828905a92176043815a90a7214c4f0850f1669214e28c850b13b5210e78885e49053124c396c6970de11c462f885e28757153c2f6434d90521ab41a6885d0c5201841d5872d00c6) (ReplayFast.packedGroup 6 0x420e1ad9082a46f0b943885235885248ce06980f6a463165c2cc8b34a45f052c3f447b782961eda916c5a32399469e8d3830ca11b1a14846520d8aa24832915c0e5052d48a628789f8a43f0a1414c401d803a487a913c5ef0bc53f667ec85bca09714c482552258b0a0a5290bd217165d488e2d582ed0bd9488608f8156a43f02a41cb51b9868e0e5a0b5c16b0ae215cc293909ba25a11720b5c6d921363df48dc40d982d60364095521d85da2b8a90dc0c9080d17fe2ff90f6a433142c6485217964e447c5a052158986483a909c17d0289457e2d3915ea4231cf40f484f4a41f16cc278520d86c23bc2905c5511ad948267b9829aa40f15546b6520595d20bb456c4f7f81fa3dfa27cc4f90d95480e82a830ca4033c448e251ff802a07528fec0ab03351b9e37385bc886719f421951fb835613728fcc3f9185947de1b08dfaa3eb010c1e85153a2a63c2a8f9cb3f0bd22c6a8f8d0950a9e47be35286ef0bd941d683a8f0aa3db073426e51eb8ba241a28f4cf73052d479e2a890c4a3cb06f414d51e3935e14044d6509b8ba6426a8f0c5370bb51df60a5877ca0d342542979068a3bf094413f48d982f623628eec59923ad476e0be813e90c705f424c8863027d3bbe2aa8eeea3af174c29891d6a3b3161414b51d78976426a8eac5d123a7167c82951d18a6e32e28e7c5d10ba62cfa8e6c43b20a5446629b852f1665425e0be91aa8c3711ec88c434f82c2186a199c0c100b502ce199834e80ef02cc03b42f58a82425a125c24b05e93dbe2c88f6ea30b031c8c2511f8a9e447a836c52f20d9430e12a90c2a397103422f51c988e2116a828c53920a142ae17190aaa38f11c424a518983664622283c16f0a0d42f629890bc8cd7036433551118a5e44428e2c2ed0a5540f60b7903ca37f11c423b87f2877f0efc1178cd08f13018403287310e3e1e243954cd199a246fc04651c387260e4420891c1867210a28dfc013002a08240578390a373160422e50ad824a11b282cc12508d6164c16d4f759eea0234048809d20fa0e4a7bac015007242bc1ca4cd181360274104802707211dde1f6825d01611dbe7ba82968a531cec8dc85288e8b0fdc24845298a52018c033876f0e8a166c2ee852d00c241441d7884907e21ddc25b887302ee063c2e887310bb618ac0a04cc981ca10a23b7c76f237e14a439890590a521d142cd85dd0a5a018c03380610bb61b0c31586750282413c1d7817710920fc43bb84b68edf14a43a2859b0a5a018c03380610ede332436186d90cea3df482883b108b621241a591c110593326031806100ca1754416812519a208bc664476fa37e14a42cd852d0ede42b432090590bb547063bb863ea37f14a43e451bd8ba2175441c51bb80ce203c782882ca37319d4294859b0a5a1b0c82cc5d110e51f9e0e382208eef14a422687e70a2e21ba294c52d0e8a14a403380652372416484a877690b706a40f447778eee151442d51b98a5a174c8dbc59b20d114a62e9859b00ce0194294806700c2019478d821f0ad21b0c33a83ae8e8b166c296806700ca1d142a187fd0ba641a484a8800a0d73c6c10f47458e8a166c29688550ba641a40338065212a216a3c4d059038e41ac3574745a36e1e242a3850f0e8946de296806500c2071c110863b1ee619042cd82950afe176a3c4c50f0e711e0e14482b48e771cec3c482690f061d7a8dac5a90bc946c621191ad8b16171a3c4c7890e761e0c3af852d00ce0184032821f0c6e19b484a87948f0715142878782a323094c0f7518b804600440ea4f6f85ae0b741708f6ea3130aa40f65185863e06628c0c1a903d9451e2c884f69c63164c15c4db1817e023a6d2cda51b6238c249fc50d127d45068a08c290a9a30b28a0c5510a9e30927b4c5b7098613c267cccf91a8f140428c8a0e99f3284c2828c26844b0b6c1128f6292af24fc6108519141924fe28d8517148d1d3e27e850d0a16309a386c59506761c2626580288ab30c0416f82da8aaf06c47b4450787ca119424344a18942141c49f81c51291141e0e081c312ad12864948937038e24aa218c557015e1562191c03d01110c8602d8059013a00547a7414b8642052c386804d00960dd468543218096052c02683210e1a45041b98d0886430c8424d804d0096052c68643218296013402591811a11054605480a70ab9052e67c9189029633e4386804b2316126c1b78d768297461467c91910e1a128407280a9012e013c025870908621d1c0a583211a32348c27388610a0e0d640a884008643013c02583211a8e139c3a7414b8e8e012c191814b22d6348c227849f1b0d0c8e0548097009646c419191ac82971d1c00e800d0bc6052c1af91470b6e0b7c162414b8bc61d1c20d80e50096113c0a58d2302a3126c8b4414b8152029404b801d0642127c18d819302a2052c1e691b388d60e5a8d8c4a70956348a218ccf908621d1e226870e886333e4218844e8e1333e4384848d089e1c24246870e8e1312840848709086333e421b870d00a2013c22687030e8e1c4c21884f50a961c5c8d7c5e51e2616f28c2c3730e190c8e1919184a35b101c69151aba17612628c7c4a70bc5369609a812f1b49460e387871299f3128467c870d0216463a67cc4a101ca02a40528cf9230546a61868499234f1a5c332519180961c348c883731acd46460548097080e))) (q (q (ReplayFast.packedGroup 6 0x2b1c63a853b2637168c92f52ef979a2adc6488b7f23d309ac5c4c1c71f69090e213824323d22e2296bc517152147a62a1835905be414e82984d7219b0d642148543003a1644263834704b60e5c06980ad07b64bbc09550538a860d643d34243884e090c5c4c395263215d61a28347067213e6214842301ca10dc26b852d071347a42ba857f21fd090e2a18359263a0d642a183db07a20e2404e801d00de2e24214842301ca00e421b84f904860224079814d219a00a25c4c3590a860f6c1e8809d0b76163c98d84dc884f109c2d0c50b1949109e560853b191217542cd85a125ae0e4c1ca8c4d015e009c1a2833908e6082435e8dd71ee62e2414285a5052e414c0728437084d4b5e2a192d7072e009c00a8347039e3f1a96bc5431966167c1ac80af013a0f6c8fd83d12642163c21492d7264700e4044532186b24c7e2a184d68b432b0429d8c890baa16841ca8c4d068a0ce4239918c8b4316841ac854307b64c761cb834709ad16861ac8543158214ec64485d50b760f442d08397068a0d1c8c684dd08ea4c6c7ce89a48b430d642a185bb158214ec2ea80af013a47ec98d8fc70b1e130c8c68cab08ea168496b89a4a63700ec2fa8242a63311dc2388c42a62f11e4238899c90d33c4443452bd8bd231926f6cc5d08f637b271cc17b027d37b62be8c5c910f25c44d28197110e05fc6f68e39256e03da8edc4790b364c5c2e886db0c524c6c8ed92bd26314c6e98d80eb11b94c6e23c813f02f6237298cc4790b3617440be8de2a62f11e42cd8be715aa32ec0e386a3262e476a351c0eb124915f62cd8ad5197601d40e3931901ca10a41a583b10d4619d42be86c2a633166c0a193178c4a18ac7b985db0afe0a6298ac59b0c4a18ac7b985db0afe0a5a961ccb3189a269456085d12585476e23c91daa62710ec2228c02a62326ac29f894a90c711e4431530f96be301c47880fd1c1530fe23b8471187d4c360e381c5138517fe07581790bfd4c2e985847308e2313a985cc8b08ee3112984cb81179e0bb465053078aae44aa64ccc9908e232d49588cac993332649588ca0a60b16dc2658594a607324c2388ca6a603071c0e289c8a5ff00e405e8088a5fb4bf46458475134d4bf62388479133d4bee585847316414be62ab82d4a5b3163c2c592d8a5ef165c59b8aef15c2167c17686cea5eb2ca42388b30a5e7020c978c35b07a14bbe037908300520ce41e8814d0851096e16d82d704b60822976cb2308e22caa4aad2ed12aa11d459052ed88e211e44a951e98b2e47a2975c5971f862e4a972d2e508e211dc62352e9970a11c45bd4e0781fa071c70352e78b2e414a972cc5108e632325d9cbb1176611cc5e34bb188e211dc5d852e38b3e4b7a970c1c713814b7e2d18c68a5bb161466452db88e224ca4b5c96908e225aa925c5d9084610a421b80e50b7a492c36552d983ca13ea922c2e3248a49228aac5bd08521b2c0729154a5af0b8c2118429086e03940a685bd05b61b2c1419154a5ab0464969c2eb05b146362cb86bd1ee6108c214843701ca463492f52d1887611145ff52c388f64b0a967c6bd19933dcc34c82991992077a3b7c28501d61dbc0a152cd8822108c7cb833900820d7a965c0e521ed4b2656281c1148147a692f86bd0af647a227cc5890b3a3f1c2de81bd09f14b1e0e08a3aa1fb43f485e49498a6214d44a4528f8a624a3a961c6db00ea18a433b92c2a58b01d4961c3b1028633261a58cc8a5830a2417e82d4a57b10dc95e52bf996a49ac65652bb85da3c2c3648f110a55263695d847708f2263295ec0e51f2d4aee624847b13414ae62db870ca56f104495ac043007e10a27cdcf9b2123046484852b38b363bd2958c55524d63e9c86252af851216d42ca52ad9ee649c28fdd1fb04114aae2c684f6a55313447d38d10a54f0bb47da529ba4d63e9c94d52a5838a3ed24dcc1c7038a26e28fdc4c723f54a8e0f484f6a54314d436d529f823207ec16d529d8de24a6e2aa85a70bc94a660579297804e082294aca73155e03f4459529382320b62948c0bb01114a3e29a8a7ca20b166c882528d8512375c17b85b5057e155c15a528b838a272a925c6490d4e492c14b50fda1fa0a6a944d15b24454a1e0bf91aaa50b16447b1528385124a062db82b8a4ff199c7e9527d8cc249ee30a8116a4f30bac3675277838e337e66f8f0aa43b155c3c14af1a43a2bc293acb410aaa2ce2351c3b10d46077a939c1c724e30a1414a505985c6416289bc345226d49be0e385d1233b46742ed526d85be1c4254dc531153549ae25e855509a149a606582769deb3bd42ed521f838e487a629c2df05120bdc16b453d98a614fc29e8a9c98a72b1c2a08c52953714d42998a9aa4cf05f419e526587b612ba2ffc2ed0bfd498e0de8294a4c31064094846aa4bf166c829525d851242a290ed21d167d0f8e19f83e30721496e0578300a40f2d049038b38a4b30a142068f2299bf0a1466f512f8ba612ec298912ea4af0d140708f4d072d49561da83db0846104c2088396a4a70f6c20352518b6613ea927c17d02f2244a926c4f90b79492e2c18526a49301bc7848423084a0ce4923c0f3005149160378339084200a40908158a48731fc6618c2b241a32fa920c5a90d9d1cb63968490a47f0e5c1ed83d091b323644b6523d815a0c0291dc17d110d48e6285850d1855) (ReplayFast.packedGroup 6 0x174c2cd86c30d4a0dfc2fa85e30a860e541a28339231a4afc92e8b8a953b14d483e82e306fe26b4566826b153a31b49648dbf05da2e1c5bc4dbf860e197c32e86a71e2244444d892e5158e32ba636c26b20fa3d7c6368ccf8b6a0a241f1c2e307c531b61bf82eb05fa0c1c7f0865f0cba48543538f11222232bc6368c578a9e16a42f64acd97662f6c2a1835922364a6c5ea4a9da0fa00741bf826b153a2b3462b80e501ea4824175826b0a6a41f4171837f0c761a1c3548eff044644440fd807105aa0b641478119248a31ec9728caf0a86446a63dc2ed16f2472c5b74c578a6a0dfc62b8f7324e22de45c68b8788e62d8c2a1835922364a6c5c34c5784d618ec33082230b260a3c038842906ba4912566c5351f6a2de45c6847325622d8c5c38ac78a860d6488d4a9d85c60a244c78a9d05aa07ec77f8ac1a41218ea54ec2eb241209ac7cc498f851214d4171837f01ca19844c782d503f63bfc31b866d0a4e160c750498f84d614d47af82e306fe0bac17e8fe1242a263c185865f0cba1a9c7889111195e26c62a784d10aee17b24c7c0e504d614d40bb815b00e2263c111466184d60b8c31d86611dfe088c0fd807105aa056c1758177061526b600e837f0bea178c2a1930b07260e549728bb30b3e02bc04e83e7004e00541a283390a9e09ac046827d249210a49258dbf086e0394108924c935717442ea8c9e9297166c35e86c31ee618f414c894b0441263e31e8663060d252e03890ea91f3070493848cd8b4a497a443c66910db197c186486382fa4c540a246a38a762b4a2bec53b15a90f8e16b82d5023e048498342f580520a3c3864243a62a050a039c07320fa104423581190b360dfc12182f526560f8c2be834b0d46152454e886d1bda174436d86770d56218c62d486d931e26c42e891128d474cac1dd86a318f6218e93691da8d4726ac28689828afb0f8c17a932b00e641f4208846b0232166c1bf8429084603943518a9d11f215f2351c0730822108c21b842901ca0f8c17a932b048641f423581190b361a8c23c886323b648d416f928d256e1c441db886d158e2b5445785d102f6461a436c86d0ba232ec8fc81c71ce121b623c859b0d7a1b6c7b98629027e05ec48e921f1199218e23c932b0b362b4c661926f1971211e6eb82f724391a8e0398411085203941f182f5048611ac930907d129626bc4d59235038e260c95b888707f20b7c73883b70e210f8e43682f5848601cc83e841108d604642cd837f108e218c1a5835906720f8c1a7839107fe0f9c4d68c5d15aa26c48fc86a305e926b62e8911318b62fd490a83f9186e3bac62b486380e641f4208846b108e04642cd837f0852108c07288631eea23e462e8ad513620fdc03a83ff1ba923e654e834f0ba21b6c31486770d2e26b409f817b11f24b1445749ad953a10dc3a2898e90c701cc2088423086e10a4072907d08d6090c42381190a8626b466189b123f2218c9368be6935b150c039841120fa11ac42389ad0a76446c5488431159a102490649ad8822108c56085d10a8610dc21480e50232166c36d86290d2e26b40a1807107a20fc42484c6f84260a6a4d6c54313592b062a18479135b446c4c185031359211e08c84110b360dfc5608cb3108e150c1ac8c19246a446c95b8cab08621024637855106c239bc0e08a3e8487090c213457d98ba15f44d8424380e641f4208846b023249842cd837f0486211c1a790530696442c1ff8e6118ba2b544d891f9222601d46674e61953a3982829c07320fa4984208846b0232090c1a7837f0b36211c54e93269cc3174436d85170c5219dc5fa8a91258a260a54ec47908ee263a423c34f2585090e037838d0486211c29d92d6908f10441ac884708f24c9a423c3590a8616ec88d91e284870d642a18847048600a495b84de84870d642a184c709ad01ce54e834b048601cc995837f10da414c23885d50b364c9435e8581081a1a6463a8aab038e077a63dd23919712a761218073153a31ec2118e6120a732442868c0e9cc310dc995859b06fe11c42ea86db264a1a5c206849107f2300a63dd32b06fe102c2098397015e027463d8c9d156e324463281c720a609f45e6826b03a23982829d28d16fe243c1428f6d1e4f0a5474fc6490cf531ee205859b08e24c92626c6870cfa3db254ec24300e621b6652840f8a1a30621e9c0fd03a2382a039c07306b20ce41ca40739ebe0dfc6268f2707260e5405783d307b60f9c01393190b3601cc64e8c9f069e485498b40738412166c039834f8a7214ec54e40738baa1b647888f7d1e0a01cc90a8c7b22be3202039c5d50db619dc36c8f7d15a621b462d8cc307ee44548e483af1d3e15e4207807300ea0d3c3674f27989a3c9c2a1859b20a62adc64f911b0a764c5e2e8932d192d414e79385431ebe414c21480e5265e14ec98b532f95aa446c2188acd152248369068aaaa62f17542cd86d91efa1af47b9837f23b2445290cc67d0d0d414e2a187a69e4f150c8299316989b166c1bf8c89158214ec90c8c4d08e631bc20685d51e4d4866560853b1912150c90c89a508ea446c65585d519664cb633486eb22bd48662a1905385c6414a213c50b0a2e307a121c42704864862995c53b0a6e2b1a994c59f0b4a2e62992c5d50db61a2c88a5219a43211c42ea931326494c9e214842301ca10dc1c453258a16)) (q (ReplayFast.packedGroup 6 0x162c20d85c68743153c29785d100e6166c171881b187a3c0c6458c610b5244545e3928d16f238741d0884390861b6270ec28518c2242407e80e50be231842d4854f052e1934323864f0c023c4430185ed05d638742118437022230240bb83f521aa0cb270ec58b083a171a1d0cb7918c230f4214841507fe3024484810307ea03f471083a11c394456558826b21d615d45bc50eb956209ac63090cd8b52333c1759053a2b617b27ccc649052a07045184f7585ee0a248954f038a3228c240dc81b103e150c1e780831b7f26c426b4acd84d228c24d8c58f098e13149238428897312e41ac8a3f159a14bc2e8859b05c6153c4d8854f06b211cc9858a9918663a842d48bb30bca4a343758dbf0c920a1450d8eeb83820a5225cca3f159a01cc636852f0ba2166c171854f097226c636186d90d4a3c447be89b1236a30ca4d8c54f07023c844d884d103f60bac2c082d902323c5a25cc54f0ba2166c239930b186616a420685e50dd61bb43248ea117664a345b182850d0612e493184da9d4330cc2d485e50de6199c54c826b060e45741758ccf16c531b62a183cf05c63a840a68c6c9d43135c94284de98db150c8cf4acd8a5e2b341a5835905c614bc2e8859b18da0e042398e7123d61b0c2ed82830cea194428b8295076208445454e718ba20e0423991eb0d861b640fd86a51e220b5417589b0959b2b342cf85430f8a39be3648cdd9e22326e2a78d10959b17442cd8acd08e631b628c8a1a947f306428d8a3e98830a442ca4acd8bb647549938651086e163c21584db01ca479255fc28920ed1f162de84370f892ad60f28a9d89ee13cc539c3eb1e9d01ce171806f00e60f942838487135b02ac0ba8f76931f150c4064575a4460bb48ad40ff85d6333a039c07306fe41f47af898f135a15d464c8393072a02b41ed83e7068a0d1c19c921508524abc07f8a73252a2a841fb8e2694e7447c55a852f253515d64d6898f20fa0074171837f157e2b5c55d84710aea2a7453985a5159a0e540138015249210dc2de86cb0d0a3c14557457595ae17d42f185430aea0e5255fc9ad131e41f41718073157e153c5668393152e0f6c1f383f71df12afe1bf911e935b263c83e8f5f05c601cc2e9859b06fe14d44d68abf19320e4c1f3921518824b9436186d90d4a3df46364c418ba62e1c62084770d861b643528f1124d639845be4c41a53631025c3c47119352afe039898f135a14d483e82e30ba6166c1bf8b8719ba176c36c86511efa2afc7828ca1170616948e64abfa0fa2afc1ca8345067210a407290f716ed2afe171854306b22afc26e81bd24e22dda5c3c5350ba6166c1bf8b870d86176c35286510a9e326426883950972160c1a283390852039414c81bd09b5326e2e986d91efa1b0c35291c9222a04642c085790a4e1b3c63dc1fb25a52e1e00e847708e232641ca930b16c2009c00a83450672167c1429249085210dc07290fe935b14d483e8f5f05c6174c2cd837f153a26b466782eb05fa3f8490a8b870d861b643528f111efa26c4636d11119363c1463e4b8799ba11c47af92150a6a0dfc9588bcb0a9e09ac13c8eb6935b2a74144853505c6174c2cd837f0bea178c2a18393072a02bc0138345068e0ce4104925d0b2a0b542ce82eb135a1b0c35286cf231a4444660498fa0fa0b8c039837f131e2ac45628b87154a115e206906d08ad2e1e5588473159a2a624c7d07d00e6263c54e8f5f05c6174c2cd837f0a6a31ec36186d90d4a3c447be8b870e22150c1c98395015e0f9c013921118da44446574c6d98da39862a78ded8b5617925c3cb871bab32d428b8c1c970f174c2cd86d91efa3c442ed86510d861a94171837f18da0a146ea8b869bb348ac2144dd5850a150c1ac8abf24c61372636cc6d16f131ee039853520fa263c7af82e306fe31ec388854307260e5497280af07b60f9c01392111baa318461e8c8718120fd47754dd588e64a6c6254dbf96f211cc5b14c7ba0fa0b8c63d8cdd959a4b9263dcc7b00e641f42a7837f19ba0e4c1ca930b013a0f9c00a83450672167c046924b0422376263dd07d00e6263c54e8c7b19162de46308285052a19443698f0f121131ee039907d131e153c54e82e300de0dfc2398c7b05d633741c98c33015e10347bb906d0232117a66ed07d19330b8c5664c7b88e631ec9858b630b3e0a1464c4c7b8a860d6488d8c7a993317b466e86ea98f714d464c932109724aa254ecdd7153a0e4c94c8394959b4c8455fc58f21992a761ac85431bae47ec057931c931f41f417185d30b360dfc4c78ab114f62b142978a9d072a2a641a2834708e61b0c36c8acd0d4a3c447be92af18f52a762978ac50a860d6488d929b157d263e83e82e30ba6166c1bf8535153a1b0c36c86a51e223df44c78bc717b631b62a79095136213440fd82eb0b020b6408c845c931f0dfc2e9859b0a6a2a7436186a520fa1b647be8f111ebe0b8c4c78acd18da4b2463dd095136207ec175929318f531b61bf9111199e0bac17e89b11fc248546574acd8ba6166c2ed86510bea2b342f182850a862e1e14b839501ca0d148e0498f86fe41f454e85d30b3614d436c8f7d0bb619441719271159a263c5bc8f0316dd263e2e9859b0a6a1b0c31e8eff03f61b647be8f110bb6194435282e306fe0a244c78ccf05b60a6417581190b0a26c422e8c8c959b) (ReplayFast.packedGroup 6 0x10ce5848b0f16062cfc5928b1b07ee16a42068ee309220dbc21986949617153c77c477196122bdc57c877115f526c62a18c99233e3d9c1e780f500fa101c05489b109ad115e5908b1716162cb459892fb0702115a7ccc0a704113e061718c0f05ae059c0aa460f85aa0cb4128860e9eaf145c28c89d09e07145c5814ed38a2e2bf2712cb3d164e2c441c09216961311dc2388b089c470b5c16c806d18f93876035806d05b1376607e8e2291c7112421d844511c5372604a809f0336439a6dfc2e318fa00a466ec12104b510fe21f844308962ff221fc8e7087e23fa659cab91fae2ab263ec28f052200a23a2c4770e8931768df85289363150c26289b100d220ea621c59b1f012ebe2ea86d91efa3f5c22e8baf07022f02607c15502b202ec0cd477187ee1dc25c3c26b15712b362ea85d319391dc61c0877091f71b4c833483ba47e0f3a40cc0bf080d1fd612882088fe34be415e47c58db23df478b407385c601cc36ec41121d241f4092846f07ca26b424446c587ee11dc36f467586b215f619c839089f33e0c14b4073890201ca1d7c381170d0e8614784c70b290e261c0911e80e713e4039852f0af901ce27c83a10b360b8c1c4807306960d641ab835d25ca0ebc41d8c9f188e328441b8c130ba60fcc63483ff076610e403891ab02ee056c0ab80f3083e108408f8029122204042638e25255e03f45c143af8b360ebc3e285d506b20d2c362840d0fe90ebe2cd85d506b20d2c36d8697075e19d4362c7f106b230ea33ac6750db90ebe1ac86c480e70e2403992e5075e311c63483f7122210f464f85d30b361b7a1d7c59b05c60ebc21b842b01ea1f1421b84230b1e102c2ea86d91efa1fd461d881510323c5c7848119035a136a3fac43d1e5223ea3e2cc81087a24921d7c5d50b360b8c36d86970d8a0ebc33a8c070a3628ba33ac5d50db23df435e867d1e0a10347eb83810232314c5b58f6d11f50ebe2ea859b0d86180435286750dba30ec1c08c83178a2abc13583f7222215bc8d583af18fa152c0bb8071098616cc26d84f30daa056a36ec5d50db23df47828de307022ee40bf88fa8d8b1d1462e407380e6150c1e786dd08e217542cd86db0d2e1b1236ec08300d2150c17188371b910e2636e83890f8a145c60947c58b36174c1ac834b0f8a1fc61c091128f8b145c5fc43898dba1f1497283888ee3423478243898ee2174c1c492df24bd0e263b885d305c61fc461d83810b361b0c33a83f723560ebc0bb80710712056a3f8c5d326351f162a18073079e1fc436e85d30b361af436687f50b461f123fac815010601a456647f1810601a42a18471106e36fa3b8c43b0892241a1c4c0e507111b7664f84711356166c35e86cd124a3c3c64044f989f20d641a784f906b20e842cd87710dba0ffc60787f108ee174436c8f110fea31062d48bfb8a9e17923facbfb0a3628923f8c35d06ae0d6462287f10fea2fb42a783f9186210e477c8ef70862106c26185b318820bd2607c59b08e2174417186c30db21a947888f7d196520ae22392868dbb13e41ac85d10742166c98c882b1886303c1fb8c650db610e436e482b869617442cd82e30bb61b6436d86511efa1a5c41583f707663e14038817702ae056c08c80e523b21162415c35917ea0fe42488439186d1dc627c835907421dc44158dd908ee17442cd8cdd0db1376628b8bec992f12f42aa9089218920ae238859b05c62e1c1c091d5087611145f547718b3e17442cd93190d7a1b3498985bc89f313e441586a30a5a467c07a87710e1e36fa351c52f0d4520ae41584f90ba20e842cd8dd9192e153c70e85a90bca1bac37786690c0211dc769856f07f22fb2769c477152e09a450c4e1d8b36325c2a785d118622a8c23b83f70d8618042b782691449325e2e88c9d2632310c36c86db07ee3c4434b915f0922325c21b85b3223617742e34dd980e60b8c2a183cf00d2020c6ec870f1b91376603488311b7d37264d8919f1f8e05347ab482b874201cc23885d10b360b8c36186d90db61a947888f7d0d2e1b144158cb38a9e17942f58577147f15e417585250d3e07ec949482b87520fe41fb8bf4875311c42e8859b0db23df42ed865107521a7c08c86db0d2e0b8c7c2849102ee10dc0aa842301ca164c14b82d70af649e2362c2e30a863d9c1e783f1092210dc211842b0b1e164c0a68f631f8d13e61d080730d8a13e4415834f8a5e0d3a415c52d079e14bc41544f98bb214b427c46c5874228fc362859f0ba2166c659854f1a221bac37686690d9a11dc2de843b186132ce2cd9319121e11248ea4c6d9da63b1c1d18dc88d8b11c42e8859b05c6176c36c86c50ca23df41758471264e0ea42c984b90d3d28fe03983a10a860f3c0418a3f00d2140426b84c3104e26c2415c08300d220ac566c9b1264128fe2a1847109f30b8c2cf87c50d961b2432486851e22192c17583a90d3e046416b85930b2213e21d4c40b0b0a37621d0c59b074232cc5628c8d0ba614d451f834b06b24b946288c1d0d860e0433a83f5075128fe1d08cb3158a14d42e98c8d00e6166c1718c73081a31b49728c510d86176c36c83810d4a19447be845d2222046465784c309b606f47b18283052912e608c82d6874328fc29784b91562153c1d08359187a30241fa8517191644545e3928d16f20a145668f990d692b36566856e9037)))) (q (q (q (ReplayFast.packedGroup 6 0x23968e284cf9f0649c21d4c5a90b562b6a0e9c1c7201906e603992a100e6074c95f81b905120b8c8f98dc9099e0394141848113560ea41758f77013602ac057819b080e0b0457a41d380e64a6495f81b905120b8c6e484cf01ca0a3c240807311ca2b0457882eb05b23ddc0fd8251013602ac057819b080e055c03881d305823aa45688221060a0bb453283f91c852bc656088e5257e06e414482e31b92133c072828300e626ac578854f09f217aa57aced71c8e123c6214af195ea4bba568c9b91cd52b0647282e30372372414492bf09022b0417582d91eee094412e809b015e101c5788b3b05da39d452a4ac1a57e06e42cc8ac111ca0a241718dc915a22b0424080ab013202b413e84070aba2cec73a8b0b14b139d62a7826b1d6d2cee5748b0b87f22c2a568c48123822b441608ebe95a3098c16090d891cb0b8c0dc8dc9099e03941448283257e26ac47288c5163e10f456844cf85c605542678c0e95eb11c462148e59356310c2388bd111ca2aea568c59915ea231497a817f230d133e05581671eed06e603992a103723e0407282e305ae0bac95f89ab00e6133c2da83a8899f06e47c080e505c60b5c175825b004e4afc24089ab00e6432c20f841d262e10c41b283a9224e177441d803125ae166c90e92d308e232446318c8f1dde302a1d4d1f30b364b0c937847124c506e6039929905c60b5c12d82db03722b44957876d02ce055c0388027219616cc05683690132008c081859d0b323e0407282eb03f6004c7b192bf090201cc1d484230786015477d8f59099e2aa41108a909553153c8f7908c899f285454a81c3261d0ea617182d704b60b6c0dc8ad1255e1db40b3815700e2432c2d98f8101ca0bac0fd8f63257e12044d585bf0bc60f1c2678b3b04422aa437586a725920ea259dc5991ce9133e218859915822cec2674ad180e64a6403992bf09020b8c16b82eb1f02096c013841d0b32162c20f931d1df6039416d81fb1ec626ac5688f89224e177441d807104422aa496f86eb0de6199c3348f8b08e222a27c4c2e305ae0bac16d81fb257e1db40b3815700e208849834ad180e64afc24082e305ae0bac7c0825b004e10742cc858b083e4c7477d80e505b607ec4d58ad1224e177441d80711ceb08847c44ad18b320b8c16d81fb05ae4afc4d5876d02ce055c03882211cea2b4456a854d21193bee218843322322b0459d8efaa63b0b8c98bc25b05b606e42ab802715394c1e1d486a98a9e1aa484643a995222adc1fc83a8a11b12ec29246a98d521a947b986ef211a0a5a96fca77137229d421c8e72a5af10cc6c452d38b361b3c2bd8c42a43b2f8448f8acb192a487452452c989764b162a785249f13272c55d8f891505498e9209262a4df2f245bd926f12154b0e5f0891f172649be142926ea3e72bbc52e8b3715c23b96135915c958326ac59291f308e2181a554c5e923ce2aa2110c1c71582088273ac6a90d4a3dcc361829708e20a145c144cf9dca133c73a4b3b8a9e153459d50cba196096a95fc41125530494171908b08de26b44d852a18a5e4caa94ec56f0cce123c18552998a624caa94ac38d18f941ae135906aa527070c4465203a1060d4c63e4a9b82fe221a472c26b0a1a239454d817f24054a1e2ea85d3156d4a162ea85d3192149fe286850f13754876238921c87e30fc41e552798182056a872c6c309764392937cf8b20aa0a5a309c6490c253c967928fd6a4d70e5c1e5448387ca120a931cbbf0c162a9a926c3e7226e0e5a925c12520512a6e5a99273151114f654d853c989b10346268fd695cf2c7c4628f6d15cd491e1309138a48b174c9504f138b7a3c4c2f6504d8b464132200c0ad080148fe0bf88a8a47314644f2523581ba040a7e9c65f1fa5486690c8f04a45709ac13489f8a43f39847df8f6ca43b05fc93f85daa42f0f941c9521187b60e4a86fc26b21bd48367be84588d771a5c35d520984da27028fdd0d523f300f40ac51eb8a9e488a8f2c55723c70aac16a51db936211ba3b6c2db0eda0b5a8ecc68b253942262a68cae8d6b1ad453d826d13851ad6135826913f51ace35a86b30d4e3c442f285eb0aee42228eac5ab239b153c42151c186023dda8dfc5d10ba6330a8c6c3e5072144ae13081e8a22b0a1462151138bba137a888c4c309b5436e0bf830ca1ab05540ac80bb011943162ea85d31911428e26190a29357174c4d5500da01a0a5285dca1303822a4a751c26904393a5e14285a5054500b67518dc31d2e00b403b508d8af617b2833c267060d3bde1558ef69f3317a42958b74935b027c4d64f0380d201bc04a80a321b51bf60a586fc9df301ac00b8e229def013c2ab8e2598fa0b5266bc01b0376081c0584c999f3236fa3b8c06b013e02841808e22888b01ac00f825a869f04041594073869e0d64171844507fe1dc41ae835700e6120422b8b1b0e1e10cc77b841b084243d46df83a10b863b5a222c34f088a1dc6208907d024a11bc1f28674888b01cc1a783591c4a115c2228f030a2e1dc258dc3f707f22bda222cb1b088a10e458e4b1b960a10ec57c4ae3963623045718b2d881a3db2587c4bd0a9a149236ec44f08450d3e17186dd069d26c61f28488869f26c40398457069e10ce21988b5087a2be2219c447087222e21a7c0731362115c58491cf069e12041ff84330ee20fe42488cd72175) (ReplayFast.packedGroup 6 0x16a4206853c91672f6c5e38bbd15da2d1c2d492588d67318462b8c8c89232de41768c8c891f071c142840d047716c411d927087a7020c0ad43af8a9e42221d4c1c7091d02ce059928d0be201cc1d492bf13560ebc1e9859b0922324463a8b8f08e2103448186690cf63db448e449185c601cc059928d07524afc1d783d3090226ac2f889030d0e124423892e918c62acc48580fd03a228cc0e08e0a8923166c56891cc87a722cc59143af935631e464a8cbb15962cdc5c9840d08e214d42cd86690cf63db448f43a981664a3403982e30752124495f84810d6611c41d78c6516fe2adc0e3868707a6243a1d7c0b30752124495f86b308e20ebc2878a24875f1acc238928d075e143c4f443af8d6611c449284bb0d6611c42ec85d1119e1bb41d748cf850a166446088af88163322359c5d10b324a342f890630a5a1af47b986b3119e22bc555927316e522be2cc85d10db23df433486eb0cf60b8c2068fd71e0a28fc08c805303f6160c4a588af1eda29ba359c5d10be2418c29682e30d6617442cc85f120c614b433486eb075d24960e292e0920714b440648cf96fe49cc55b4491875202cc94685f1257e418c2968eb71356166433484910cf6327c6408b99165a2492248c4bb0b3219a435e867b0d26299c481840d092223044674491887a3db424883f916bd240e557890316ed299e55d8b831207071c95648c1850a16c434143a9816601cc46092bf075211c42868afa87534a341d485d10b324a84334867b0dd617942a78ae3164906e62a781b891831664059928d239e2c7c59f8531257e2ca497a840d0cd219ec573453d850a14f2459cb1916662b8445e840d243d20a6414864a8d0f428408180230522096a29ed0d71cc1123e9458a62875f398434341b9a11a3e9c2f540ffa0ae1492059d2bf00e606e40598c3f0a7a26ac07f848f116623041d7859b07122cca1d7c2e30cd20ebc3758c75238a299c2f448c18a7a30d458685a90b361b3c17582ed199e2d92459cc55197631e459b840d0b363ca2247cc9518c616a4591859b0d9e0bac1768ccf16f503fe5ef8be1176a0e245e4405388e21b647be86690dd616a42f48fd700a60bac08c828305ad02ce03981b90a7a4afc4d5848f01fe02ca2bcc47105aa0b6c17581190d9e15e434f40ff88e2166417188b301fe1acc55585a90d9e0bac1768a7681ff22cc238859905c609ac35986690db21bac7be91c501fe0fdc7c2817f1182071c78f81fb120628fe7eb92d50bd103fe61b8b6701fe17a2459c59911662a8456a8ff3155d22ce238859905c609ac2ed86d90c8219447be88b3147e2cfc64081c71fae3c7c938811903f640745cc4a3f84d611c42cc86d91efa0e047828a9b120d22ce5898c3b038e3f5c77f9271023207ec80e8b6a816701cc95f81b9091e14f44d588b3147e11dc98c8b0918622a5c25d854f038e16a413585e50dd61bbc34e86390d4e180485e822309a215bc28680b2947f166451f8aa315ea2ada51fc5990cd21bac51f854f164a071c9598686947f19a437592230d0d22ce2cc89ab25ca22ca247c53d05c6123a488c10f0535123e5d885991356244424785990d662f042d4840d0cd22ebc36786eb02320bac8af85e505ae0b645f1854b0b1a16442ab84f292232ee45e28bd11fe62f9a459cc691222311c0bf843d10d30fdc8d541b980e64a840dc46b388e2166433486d90dd63df433684bb0a9e17ac51f85e4816700bc059430b8cd2197c3ed41b9861601cc95f89ab037204644598ac10d6621a459d8aa690d31acc238807313562c2c63a8b190a9e166c56d8669199e1bac4344b0b88e216a47eb868b0de21b6c2f2859b0a9e2cca359c07313560b8c5598c9118c62c8c135854f0b52166c56d85e50512333c37586f30d660bac94e866895832bbc2cd8ac094cf0bac6678b8e916731e464a8fd708e21a2c36d859b166d229e1a581de8d0f1a1c6328b6d0a9e333c434c2eb0bd51a1e2d485e90bca0bac2a78ccf16fd0fc6038834b06fe0fc2247c60716150c2e0dc8119257e22cc185868710d211c44548aa3156e05fc21e85a90a9e123c2f286f10d2e15b424b486990d22cec4538aab02fe153c53386f10d2e471c1fc8a8694cf47142f580ff14cd2cee2d48fd70d161bc48e285e90bca0bac2a78a77999e29ba434c8a915462adc0bf843d0b52153c8b384928d0f29dc3438a78861722cc2cc81b902324afc4d58b3b17f611c4135886918ca23f42a7848f02fe16ac5b68ccf05d617ac8ac830a90d309ac23885a9091e2c9448781c702fe23941868b7f0cba21a4667448f88e2153c2f286ef0de61804333856f07f2123c18582eb05da333c5a94bfb93561b647be86690dd647145fd8fd70d3e15e436785e505d6153c6678b7297f709ac33486eb0cbe436c47e8c41121d2cee59d847124512cee2cc86690db21bac7be8b0b0d0e1a7c5e0857917f52c2e5dd8c4117991a1e2d4840d1fae1a1c345867d0de217a42f282eb0a9e333c5a58f6d11b922ce0dc859902324afc4d588b316162cec75bc4710a1e28e259dc9ab167522ce5578abb150622cc754c43d08e23f5c0bf90c8967719a436c865f1efa1f6c0bf89111fae241a585cbd1178a11c47924af58a9e2bc62d4884295b7166c56891cd1dca4ba2568c5a90b562dc2560cbdf177e2f242d4854f08e2210a4a5c1c71295)) (q (ReplayFast.packedGroup 6 0x166c29a85d305c64afc649930308b231da288d203085108ee83c830680a702cc11d80531962144460c40538a1602cc11d8053165e14c456182891716174c65a848f8b56144a11dc0b30cf608ec9898923088e30aa11dc67b00a60a2452f823b091e16842388b7f24ee2ada2d0c0530cf6297c11d848f05120a0c03992a10b3223ec3288295038e4a1c460448f85120a0c2c982e3024a422c23783e5091e039499490fe8477297c33d80530b2602cc51f8ad3237e168464e84710475297e33d859901662cf452f853f167e473c2d08b2508e2474a552c437115f2b04212467b8a1619ea384c43b2575116e268912d08b519ee25d85d300a60a2414185930b3202cc954870914e22ab455c85b1081a1a3c33d8f6d11611c26059859900a60a0c14485d30976164c95487090a620a4414781c719921af4238930b106a20c4841802906a61b72384cae5163a16c4593840d0d1e19ec55245a194ce014a247c42902b20ef48e1405380a61684285848e8a27071c25d8285115e3982247c51300a602cc56181c7257e322c8628c71081a1c245c585b1091d1c2602980b30e122a846eb8c530aae047c7ba85b709fa32b2247c4bb0b32123a384c0530e1216860598cb100e616823e2c5d308e61f12560c0e518851c262858ac0899313243844ac180a602cc95f8c8b0a262b0c0e38bd90b3231c42068cb50b523ca462784b98a9e09ac1f885e488b3103436d92410d160bac25c845894df16dc402c6791e22103421a864b01f22012289ca6f00a6144a55dc353085129be02980b3165d252e7df8434914f103445348c1919a29ba453c5bd0dcf1b2c36486851e223e6c22c469f8b3e1b9a33ed0a9260a36fa303c2ed089205fc83a457988520d2c29ed1792179014e2858052847716640e386bd03731a647b9829b052a03942c188a70851014e0dc84710baa11440598a3f15421664029823b1bae314c2ab8119023e3dd42c585b70a7a15e436d868b19661a7c0e385810b0a4b3a2bccb3d163a2ce48ec8fd68a7b11c42ea8ac0847706e423885d5016628fc2cc82e30476181c08c853d0af231fc5ba8aad09760a142d581c70cf914f62388b1d0a7a0bac16a81fb1181181e23885d5147e166416b82eb0c0d230659e8ae5097626aa11dc1b9016608ea2bcc47108a228fc20688c0847717542cc8c831682330c56b8b9b081a12ec0e382850475014e0dc84710baa11440598a3f0b320b8c02986bd0db23df455d857903f6252c08c8cb30d3e071c205858125b9252e2cc85d50cd21bac17182d705d649043258aad0af6252a55dc0b3037211c42ea8a3f1576046405984710baa28fc560c5990db23df47eb8c829577166417182d717d20bac2ed86671f16249a029c4710baa28fc2cc8b3d14c22c7425d92450d163c140298b408c0f181c7cc4aa59eda230a457c5990dd61bb4457868e837306e40928aa483732aec0598a3f05c60b5c16d92bf05d607ec0dc8c9c957702cc95f8ca0924b24945934aaf88764132555c5a30b4a2db20efc34b0d32077a3f8c101178614f417587f0954b02cc54cc50f146d29de02186e88d070a142d5868294d716dc7ba4a678b264aa231cc6390cbd28fe29f853115a526ae2a78e611f4e1492488c8cd1631240e2cb85d30a6a3f0c570931b16e1144e28989d891832b342cc88c109763c9464e48c18d7a1b6c460868b1fae2e02467c63d03f60872459c27d017a031c0ab440f86123f2c78740b3881e02cc03988b316564a345c28285157a329463585b11952153c2f286eb0c923bac51d48b3816601cc2078bd311662e1420780b300e63294654854f157a09ac8668c6a9167103c059807317a62af41358ca519521ace176854f2511115e14b8e9f0869103e0598457081d1a7614492f90f0519f635e88af1e45123e142917c88af02cc22b850f144d115e05992bf08ae4a342e984bb091e1a742cc85a9081a19f42a785e50dda230428789ea8cfb02cc33e469d897614c42e98b21156231845bc81c7119e1bb4730467d8a1e2762247c599191a123c562453d8b5210340fe864a88af4afc298859901660b8c29e84570512333c175869d11661acc97d890308e62a6461981c70b52103432586eb0dda1bcc324867d0cce244447a49038a7a4afc17180b308ae0a2466782eb11661664298869d0166153c87546b3916614c42e985990db23c4435992411ce230ca459c5310ba616646468c7325ca314420686d907023df4533469d97661a7222bc53d01664afc25d85310ba6166445989ab08ae2ac454c8aa514d611cc176924088af02cc95f85990ba614c425d853d116626ac22b81c704d6153c4818a3f08e63a8251fc5310ba61664959912f07022d8a4d5cc8d13562b12459cbb3116514f605992bf0a7a333c1758a77153628fc555850f13852446184829b1222042421a4aab838e09ac2a783f10bd528fe52d8a3f04d6456a550c2e30046337254dc50f148129de28789fa94cf117494f91d6947f2cc462b8b168d3b2f6c9208bbc8a7b12ec2e985990a7a1a7452d8ac515622a94535854f081a488c46086ec8d3b09ac48189ab0a9e28fc0e383f1244646d45b743f1897614c437586ef0d3a18e43538601217a088c26883f10add28fe8ae8ade935712ec2e98599091f2e34639848f1661240e5908b7909222e2229ec5d317b62f1c5de8aed168e) (ReplayFast.packedGroup 6 0xb40ad83c7a19e10a2016c12d029a074401641a18a1a2c12016c1a10e1200b217ac5dd00a6129c255849d20fa011408f844d05c61fa45508445147e4bcc07f842906960d4c6df82f50b12335c0de90bd0d320f1c29e8285169a198453843c795e6198453042f585ea1d3a156c58b0b1e104c56a40ff883a10840a69116808b0b8c12d876d02aa055c0098027013202b421083970792023200ecaa105c61114029844d0bc6152400e9083008a0bfc17e80ff055a0b6c3f480730c6210a41a990c1078e4ae40ad843106ca127c1f790728fd314343f446318842051c0a684b50c620f2a156c2fd21060bac029844d147e0b8c0fd82d104123dc4865930500aa16741568431135a330c9058cbe935b2aa432bccc10a9a35b2022c05305c6178c2a4801d089a0b1432b85b9107e047c1688301015e0954131825f008a10a47d984f4808b11340968421029a0112429cad3167a2e5c8f48be4808b01140e8802e907f014c171876d135a061c41f465780a6113416282e30d0e48bc2f18549003a420c55084452196165481b811f024a0b445608301015e098c8dc81a1008b4c04429401d80a60b8c2f18549154211342c5858f0826104420e8ac9023e2b5400e815b104a020c24586571e9a0fb496c874e803b014c226858b0b1e104c208841d1592047c56a82fd08360bac0bb818d1f72127c0a4827d07963d7c7f08ad109e2490c029844d0822106c1e58f5f003a0dfc20e82e3088a28fc56d81bd154a0c2432f86a715562b7c784805b00892b7e96c8a5d075249d256dc1d11cb6399c2b48e6c95a30bf47f08f5f05562b4256ac301015e098c12f8f4f15a313ec3a74ac99542014c171825b05b605541038557030e0c0408082c905712b161628e191dba3b4474c8521172e31fc07e8922922324440a384b2869316442c980f508420d2463e4925807a433c1af809b252d1c26492838103471c2454f41a19cb239b42908e64805b3a0c0d0802c805f395c72d8db31cb2398c0d1802f00ed2b065698b3d172e31fc7038922955712ec26845118b260b8c87a8510954f10840a783ca954b26e45794a6f9cb615b47334a67987220162d488048fe32edc5e78be908e61fc252fcbcf0cc22ae252ed2b10a1a309a2d0c5a11941244621583c1095d240e12a8300919b16dc27948af85da0c1a453c40d1ed520fe41281568dcf2da462f86e7176d20f602985f30512164c1718125211611bc23f847d094a01bc1c881572382005404d808c904b178c1e284b490432f3c55c8b81261247a2384c1c31441148e2d582ed0a451b9e0e388e488b311cc22c46cb8ca24892342c2e3023e26b2303d20d0db117e62d4894b0bc9168651f82e3179e2ae4633826b0b52153c59381c707e217b417582d503f642d484645238a9e09ac829451f8b5216ac5ba45138b56103407e894b1cc10bee24583fb096d07f62d4840d03fa179214fc2e3024a0b5c17c82fb01fd0a1e14385f881ff0b8c2228053024a096c7b8801b01620e2c23e90ac81670b8c0298549244d01ce1fe83fb0161014e03980b300a603fc653852300a603fc0398513107e20f414f85930166329c1448b850b4a0a0c59590ff01ca10a42d08c4908e6147c64245a18b26480a28fca67053f01cc02980b301fe329c654859f257e32141718c6b0b7a167c36586c91e220a7c848864a853f3c446528abd0a6a1a9c64b8ca30cf21a142cf85d30b2e10348e584350c96344428f82eb0d1e0b5414f855714de2e12289c513086e014c03980ff194a174c55e85350b42164c14188af16551686029807301fe32942e98abd0a6a02cc653859705c64afc6428ca908b231aa291c913088631aa289c05300e603fc65285d3157a14d40598ca716564c6c63540ff80a602cc03980ff1972148c2898471257e3242291c43b18e9144e039805301fe31d403980b300a603fc65c85a316664afc94292a124bd03fe07f84710b420a2414185930a26014c03992a918c630fc976882510422aac21d908314ba31f207fc0730b424a8414482830b26144c02992a925a2165c2e986e70c0e229c2cf85bd081a174c36586c90d0a1a9c3478f111e0a148c28f80fe8b43168402992bf00e61c2423888cd16f6314c08f8dd70aae2a842898f750b6e140464748cd8a261c240298073257e16942388c63087616f43648f1119363252453c91116e11b9e2e98ab30a6a2dec4668b228c0f174c565853525d51686289805300e61b9c53382890b2616842ec85d3114e4a3c29a8a6d1596181c45648a792064bda373c51300a601cc17186e70e12176423892bf192a318c2cf843b0b7a1b2c36486a71e22325c2f48c8f05d616dc1f147098a26014c03982e3257e1c2429a8acb154e2acc2cf843b114d1c2628985970ba6014c03986690dd619ec64d8c788dcf144c0298073257e1b9c9748471179232543848c628dcf4afc28985d300a601cc1718a5f0a6a29b45658aa7156610ec20686e71e15297e2cb86690cf61bac63c8bbf238a2dc22d0c2890506164c2d092ed187e4ba423890830b4a20944108c6318fa10ec52ec35322a916862e985a1120719ec47d8b708b4329742d08b1891f70a1455288cc91830394212467b8b2e48b22d0c43b1205144e039805301662b2459a859b0a6a174c65e85130b260a245c892a926064752289c053016601cc65e8ac9166a))) (q (q (ReplayFast.packedGroup 6 0xac07f8289005e166413180450a922a8400e805301ca03d402480cf0232047c080819f1cd243f40eb81a906960ae42c58422833f0a240178aa105c611148df8599053643f432386510c920d2c2ed865f0846102c2c5841303a60f8c3f88ef705d60c1c5c3847314cd033e14482e305ae055c17f905b011a3fdc258404980a60b8c2f18289094a051c7b18e72805f014c1718411024a096c013802e805703fc144811b25420074171802b15a62cf45f28cc318fe071c2d48049038e0a6c14a80e50b0610ac0ef866080931934323863d1e223bfc83c864a80570074171802b019e01240ad80311ad101260158048819f046c164404980a64a8408d91bf01fe0a7414483c70b4206fc00e80e501ea012408f814d00ee033c211834b0fd243f415681c709fa2b3a067c413083e20ea03bc5dd05f62442024c2e305ae0b6c0ab82eb03f601c411086a915ad00ae950811b237e03fc14e8289078e16840df801d05920a245508053030e04040c682e3088a04b470c8049028e0524212842b1be6371c2c5841306b600ac1f187e905fa0b446df827d1d32067c03b8ea680930a2414e82e3025a3d8c16b825b05b638d473482fd033e155c06781c504fa3a1c30e8ea7048a01220dfc4bb0b322bcc530878b0f1e2c745a085a9081a153c25c85e50bf2448c46181c9037e1bac1c180fb050e1a3a1e3c05305c6049483e82d704b60b6c7b8868508fa006c85c4263964e2c447388b4083470b8c0c381470ed903fe171801d2542046c13185490bc60b348df8599078e164c141883d084a108c07f80e50696208487e8c4308e6068a1e3c2e3003a4a8408d8263059a46fc2cc83c701fe011416286871cd23d8c08f8edb091602bc1f683e520ba2b12131c05304c60f1c161853d0d0a122c057809d07f60fb413e85799d4e3b542b48edc8a7b0b0c76d44a79e9e1166209835308450f1e171812520fa1a143b6426385c6164c211908306a648bc3b88c7c8237007402985ef04c61634144811a84c70074131834980a617bc89342f5878212da131c0530bde0b8c913801d0a9220fc4888125023e122c1fd84b7028e468a0e9cca10f8a317a07fcb1d164e3fcc588402fa0fa1f94237401d80a60b8c00e802f01fe15242f1849d0956056c0e9828907c60b542c589250851074e02982e302aa048408f810102b601c42268a3f058a0b3417a853d038e074c2c982830af1074e16a81fb03a503fe0178053089a03fc917851081ff0b8c029801d089a2a8416b82d5023e155c080826305c6014c017801d05aa0b5c08f81250692113407f82cc8693004c00a835b010608240ad80af1f7249aa166cb9717ca330c176885281ff014c22682e3003a0b3416a81fb005e28fc25d80ff02b601c40e98ad7135629c20e9c1d3050a0a4e2868b5c81ff014c22682e3003a0b5c09282cd058a1fa416a811f005e43d40c68fb9093e05240ce80ff08520d4c64c81ab040e09f49808a6e81ff12ec16682c50aae07ec8df85990816162c2c7841b1e120f2c0d5820706fe3d7c926827d209613ec32b86a50a3e37d4322829314dd00be029844d237e28fc17180e5005e0a0c14480ff0a92178c41e82cd1886208423986e7153d0b365798a6115ca3b945a040ff80a6113407a802f051e075c17182890d0e0b1456084bb003a28fc166811f024a03fc318849b0cfa0bd658e8ae52202230a166c053089a48bc07a828f0b22163414180e505c60b6401681fb00da155c10480ab015e0974128848b05ea0a5c279864d06ce1a941a4837f0a4d00be20e80f5003a014c22691bf147e0b8c16b81250fd200bc0d0804508b2166441081b90d7a11cc62f8bb711ca2da2017c2e300a6113400e82d7024a1fa4079811f02020b542ab844501ea03fc31883fd093601cc02a820703ae00bc131c2c9056500be1628d310342071c29e401d80a61134171801d0b260a24167922f00fa00bc28883c702b100be00e828900fa0b3c02982e301ea00bc2a4808d0bc612ac0ab407d81360264180402f803a0a3c07a81d70842014c22682eb0512214c16282e30d0e48bc16782cd147e3dc402a802d005e055c03e88250bba129c1e4837f1ebe098c05588b31fc20bd433ec53d038e39aa29ecaad14e2440445842f595e6298473a8b4084c70b142c8858d05d60a04371825504be13ec32b8a6f25622b3c0e38b3880fb0b34342848b015e0a02017c421089a0bac42982c50b22163451f812d030e3ee40a78aa705020dfc7af825504c6097c27d802f0cae4ac490381c7159d00b62c990e9252a11ba00ec053089a0b8c00e85dd094e127425587e9005a0bd40ad807d085200f422cc2ad0e9d0fbe8df845880fb014c171815b00fa41f4209844d0b16163c17e87e9088a46fc51f81a1008a1d3c1f7803b153a0aac73543ef88260234784809d0aba3d3c96c407d80a600c417e82ff05c611343f492f300fa3f2429e82ad085210c41a983bd06ca0fba29ed2f305fa0b8c029844d20fa1fa422282eb147e162c2c7841b1e120f241bf8f5f1fc22b4496c924314ba195a17ac053089a1fa407a841d055a0bd222ccc9d198631fc22c8c5a85eb014c226874e855b0b8c222867c808b16640d181c7155a2ae422c8ad6805b014c00e849d20fa12ac25385dd05d6113417182c510a6011408f82d106021b8c04d80af04aa097c15682f50726) (ReplayFast.packedGroup 6 0xa7c14e85bb058d011e21b919b0d923c4405480a50912013402380fb22021c5a023c437008e0294027801902a23dd43da4151a3361b24788804f009a17a413e82eb0566153c3d5404782a2466c36485a30b2e02a4052848900a2013c02680470b721b4437a87b50f2e335413e869f1c363b2c7448181049e0f64178842f09ce06940ec46d1a3361b2478885a3050a03ec87f80e522de1c5a07dc04f01f617a22dcc04f009a458227cc14b0fa90a7e2dc84f9230602a405284890e1e1b448b4804f009635ac18f829f0ead1b460528097033645a227cd175003200348c180f701ca10dc05480a5091201dc0a8870f10ea13e43f287af014a013c026801920fa3dd414488310f960af440282eb1f1913e602684f922021eba27cc78d10ea013c02682b305720bac14184f90bd116e63878810889304942c982d681f7208474440778e1e01dc22487e880ef03ec03b80a9014a122438785b902a2025c389819b02fe0b2472345b98e1e1f2a0c0c6d30cce1b4434b8181092e02dc186407781f602942dd80a90096122403b82c51ad501de2dc80a501f616ec02780190d3e0bac03b45b981f6025c052819b02a202a4028804f0b7216dc43387cf09121c5c0bf8e3b09ce393a2dcc0fb012e02940cd85bb02a202a416287cf09121c5c0bf8e46886b0494179c2e305ad03ee0a887f1104a03ec40a88370e2e10347878aaf0d92046433c8f6d18a61ed207dc703104a02a4052848902a21fc42dd80fb089e1e7a07dc5bb060616743828f0f0d3e09f4364824f0cf20bcc2db8435114e03ea21ac04d107a1e82179c69f04fa093c2dd83030b3a16e414e80fb0aa2209a07dcf0f0da21a5c7cf86c90cf21034557843501f60bca382c58d0e0a1a7c55782eb023237ba3cfc051009e3a5477684e7101616dc3cf883f0d3d1c0e3f8844982a210ec2248702907f013c0268e95054238a241ec2c72201209605480a50912162c3f885bb0032003484580f7089e1092410c04d0542386a3f8c70f0fd31fa405480a5009612246b547e98152029c052804b0fca1ebc2db8861091221d42af85511b191f9614e82c68ee3013c02685910b120ae23a5cd4109d235920a8c74b02a21dc20dfc4c300a2013c0df478b8a8a3aec26e47718ee2013c02884f48ee31414420474f810e40fa3a0c53115551c26298908c8dcf150c7e346e588ee4142307c5450c1d1b8e2cd92308baf1b8c10bc5d7042e086443646e38cd21af432f8f7318de0c32139c27504e602c2354c4730d791a861758fc08d3303247d7468782fa11e4249467d8a5e14e462d466180d201bc1e7465780d601bc23743ef87de35d2322c2e300d601b404f80a120463be2318c4c506ae135a30fc2e7031e056a30ec5b709ed0ede63e83b70051183e26381cb09b117e604d91fc8b4300a40908e228b3f275c1c089d28aab34748b88cf08a7b0d641e8451f86ae104c214451380d601b416d45118bbe056a258c06f0961048e0ba82d6819f048c067440181321002267c04309ad12e6011904489630ce4014448f99ee342c222c1091a490e3e1a2838e84970ae481982b4819b033480f861f049510fe08e815502ca038a213c5ab21390fc61c683c887df0dbc6be43c78832048c1e383e3a31a11ba1e3c46908d60e440918f4c876f03cc0908f808707052c1288740869f162c54e43498b6e0a342ca42fb8a82088a128c2511a610bd6471843e859b0ae406ec0dd0b290a36145828c855b00f4372425184a23552146c28d00510a7e6a581f71abd0a4e0a58740850f167c789427d8b3e46ba0d0c1a1181d098e5a58555169109460f98d40848b3c2401480f30849088604383cc83bf3af475383051c89074e32a86ec81ab035406b85948393167c28f41bf8b6613da0d1c28d056901ce0398d54834305a40aa419f899e488a0afc26d22b9046e239924081ff01ec0ab40cf883211aa03bc2c9069d01ce0fb8d4080930fe41fb8bec808b0be480d402d803a10dc0228049084e007421b802d00920d2463f8c2b0882248a024c50b003a10dc016804906921434549404980e60074016826b009206840e380770a1a153c60283f1236901de6178c830882249a039c02d009214345d54049803a10dc1a4402d8a164a8400e84370b3200b48df82cd0976012456b8a8114c229c417682850b560eac37586490d1e0a5c20588c080930b348df81a1019e123c149402f876e178a016c01d086e014c17192270bde00b42c5858d084a108c0d182f4805b014c21b815e803b142c02982e3003a17cc2f1802f0a92014c87885f3031e0b8c022844d005a0a246eb8c5305ee0a7c08f832d04a248bc30780730c62056a016c053008a11349178077050600b428880e5009232745cb8cc318fe248c2d588a71d3e0a5a024c0491531033e2868c2e80ef014c022844d053e01dc5698c9d172e330c63f8923038e16ac1428f27114d01de2268a99089a01262868c2f180a2d7428988ee805f014c171801d0be6178c2a4802f008b014c17185f30bc6063c25b84b307820f14342842302ae104403b402f80a611340d0402d8b26420c092802c803b142c00e402b824a11ba00ec0ff0512046c950859905c600ac01783ef01fe0a24015802f023646fc950801d0b320b8c1318045009210ac1a590bd0d421a643618a5f08e62a7c3308bb680930b8c08d92a1237e)) (q (ReplayFast.packedGroup 6 0x91c182815d03051ece83390551dd51ea66ba836b1b091e863218d908f2f11e48d447919a8207d4698477583ea34ea3aac7750ea91e3668b81f51a311dd63ba817f02f624ba3bac9fb02f224d23aac897111e05f443c4487890e43cc058455f8eaa157a3adc9cf137227f23aac1f903ea34fa249c17f234e124a3a9c0c300b51cd629987c48e5f11dc434466187ee126232bc06f00da01ac16e859308dd182e2a1860a827f1b6c314813e8c5b36943c6460b86b21982001c0030a32145c3a145618f4247122adc5df1b91000e00180a300423d3a2acc599225d14862a38f2c880b16342c884f0842314ec305420f88f2499a0f8cd8f1bc104c66d58e2d0266379a00fc5451ea5005e0be8886800704c40f880170eaa1d6c2da8f6510ae1cf405180a10ab6000c2a18f028007007c05081eb0146025420280030ea61f1c42287fb04da0fdc6ad40038006083c6a6400380da0844037879700d2139427180028423084427284e31ced084674d84e71cf1083e2738d8083e304c40f8801683ef01b403582891ea907c6050809504fe1cf43ad4131802e1d544938f68802f005c09890d30262215c036806b03e225d47aa83110ac21634883886483e3438c098c857041e07c43aa80a30142027c034806d00d60c042ac8f150ac20b7c2c6892510ca148488383130ea6439c0fb872f19ca34540988d1a841f07c4050801f03d2028404f806d00d626b42ac420d92d6083c670820d19c9083e10782111a5d07c63aa88570f5207c4050806d00d60b644b385e10c5907c63aa88710ba61ecc050806d003e01ac43281f110d60b7416c89750f22164c2c885e105c61dd432b84d90e6a14d441a81bd08ea3bd23d4c75510ae268c3d4894b0ac21f1a4a5c0a1003e130c2d992a290d7331c2738cc490bf11e484b47a98eaa215c51f87a90ac302840518561003e07c44de894a8f530284051856110d61ea442f854f05da35ba51fc0a30142157490a49bd89ce1482316c85b10a1005e04a8017013e028c050862d0aba13d24d6c58d228d259e27a806d00d60b747b792aa8eab1d5442bc095001e01522afd1511a55148605080a30abe028400f81f100de351403685211a9a138c42f45219a7a14846a64755a1d2259c03789270eaa360c42b85211b19215e0368d528eab1d5428788569357028c04f8488934701b4035896e92eb01b403582e105b125be16f82d892d7338c69682131a9d259e051809f0915252e6c084e51a85249e05180a10ab924960368d5100de35e46c0852110e2485442f492386b23aec37349118ba614cc23d866891c717d424485b524b501fe03f82e10a8e08fc120820501964bc401448df92d611e423a8bc691a70b8446082051c49230601481291c4522ce1a9838d207d22262a2835d23d9221626381cb0dcd21fe2a28359010e33a43a7925510fe18c441d487f86b233a43a783db010e0b8483e81251ffe055a43ac5d30a5e4b9a436c4790cd1219e1fc8af890c3276459581c314b5214e98692c715791bd60928c5287730ee405f86f49083063c259483f8a6e14e461a483d8b6e0af222dc45b07023c842c0909a88b714cc1c0847308b520de1a28461072d0b3615a82b902e20b340804831840a3d52413c0131f1d209601c8090904300e401480f3012120562a284d8902303040ca480b86b2108a091c16f0245000e7478e911cfa000c6db48058bc2055a3f8c027003e006c00982e31c491fa60d490428fcb16a44a5864a8f9f010421147cb881a43b23c2c3ed1f75190e3e586430f091a662a184de84bb01b412e86988f9704d43c247b59d72139c73f47af87ba0d9a3d5c7ab03f207d473d47ab9cb607dc72b47a1a2b244323cfc4af019212ca3cbc7971d1a138c749479789ce13947734793802a01523c6cd931bca04c46f547859b5a04bc6d04643826638ba280c5010c86291c27e8a4a8a031464285850114851de63bc8ae1038229b23bcc1c503862952321c50f0a0a32da316cde90161060e0c1862d0c851d5e680810d1ab91c5e69b810d19f91c4e010835e8e1f0b9c0ab4705893605cc2128415020118d61da86348e07114409546f587b6100a368c35f004a03da34fc5a50b462d42338c099015a100a31ac3db0af918ce57a8c2e8c1317cc831442f802210ba2dcc1730209154e50f8075138d0696021802906ae069227cc06500c6367a217c02506bd0f6679a84b687af031402d43a78a8a135a1c3c9a3110a05fc4b742598bde12da0d8c1b104b207a2150cc0f02ca055214fc0c103350a761d3822284fb479c136915a849f093c0bf817d10fd093e469817b12cd09261248bdb11be05ec4ba4249849226a40bc8918849305fc0be88888403154c2f241ff88fa499423441d9953e14644de41d7886e337a0d2c04303ad06062ee911a82a3163c235846f068e463207dc043096102de2cc90e4815316ac7bc852a80f3080c029400582c601ac0648fa88007148412483d7073e01e4107800500060e1c0ff86350ce101e61cf820f0a42092405b80790c1218cc10040779d0e0a8475e404780ee0144027804d22ea10dc14f84f923361b2478880470f2617a413e82eb0a9602a43bc82bd0b2213ec8af87848153011c05480a5091245d414f84f90f2610dc8cd86c91e22054407d404780ee45d414f84f9008e16ec052804f00320b247ba82c682a3) (ReplayFast.packedGroup 6 0x1df60068ff0816300340584029801a00a23b8c00d1e111d3e0be917e8e8f3fbc50846fd961200b2369c00d015a19c48984005801a021c42e8ce90e9e00140ac46a98a8e48da27ec547010e08fa22bc26d1419112605f840285eb174c2e88c2c85270d74899842884ef024488580390851073e17184490055066e2c9802a8297052c7cb40dd85c6049416c40c782fa239a053c567060d029617a8904809f003482c908b040a2e42023c0c723bd006e0f288cc80330374080400d809e029400d85f10b8e162c0238019001a108c21280f705ce489c0c7916b04b10296023844d009f013c14940978be60b9c7d8404f8a3248ba026c53321dd012e07e828508ad006e00d800d009a0a4c027804b012e029c13b81cf0abd01467b2844d23410136027804b0526029c04b827f0dfa01443db804d04da13f416480a5229e1d1c3ab40a5814a025c0cd81bf032513f6149804f0096029c04b827f2286157a274c2e3233112b62a28f2c892f05fc24b440f81fa380a1c1c54509590c062ea86a8850f0ba40438547048106fe1748545244d052e24f915680ef01dc70c40518efa06fc028922f0dfa0c04072814b009e013402589671a82452c21b87d50b4643fc142879905664a0c17587e30fda13a414341bf80a248bc0a587b702ee1bf41c187990efa2b0478586d30cce337c18681bd04ca06fa1c1c04d009e0acc175814b081e1f52180c04d0096155437e4051809e013402889bd0ee24aba0dfc04f00960e0a0c5ce151d5e10b475a4051814e029418087b70296062c028804f0f321fb43ef82ed037e1ed43f1418ba2ca052c27e87e281ff062c07f4bc1808247e25dfc4111e192ef62c8858d0b2613dc92384049773076c15348618a860d648cf4853a226171c2c484da81ab035420f8b3a83e3131c0d484d88263214c430412f825e07c205cd005017104be0988135025e36725d9ca870f962a124abcbb30a16255a5d9c93f12ae143c509446180c2019c6d1438f88c20f941c74bb185c20b525d7c06500c2019c6dc4b939e1210a25c8c419082e00a25b5c58f16d52e3e2b38ea4971b409c0578aec971712dc0b484ae962f00ec0ea4777813a2c5a036c06d0eed2e2604c80ad080d298e16f82d487530ea44f181c3038a298a576c0cb080d0bd617a8c1b087a23ba573caed15cd241617a8905180a111c6384b878b1a16442794b85810e151c41d4b8394ba470a5c0c5390db12dde405858f0dcd045e22381168e2709b4952400f801e1c4a5b9d2010c8d2dc60868ce696df14e429b8c5496d7038c2644b6794a609b45f44b6596ca38f42b38e5296cb15b42b28e4096a7164456f49a58a6e23da48bc42f0851237646e8bd7134a05e448b4b4d839216c45cd4b4b9c3a3dda5a4c52f25891f2e23987ca82c3008c0b0402d899a00b200ec4cd00391a0e2e88682914f032c57148418be62102322c3e71fbd0086010864489f3018427c416b8baa05aa2d0c2e30b410f1e29d90de82c300441e340cd82c203323f3c5a9114d1a0e2cd8682888b14fc3f3410b82161112322c00f0c892d1e23b908688cf119c92b4305866e0c1259fcf4706c60f3205dc0bb01152cf62cb859b164d2cee01f8f92967303dc020863e966b0f6c8d2430f861e0c542f149bd8b1638c23d4c9bd0f520dc41b68d72937b26f46b883771af52cce22685ef095d2cc62c48591154d2cbe07a80f3099125c612f81ee91bb23740bd817f12e1237691d88dc8f2f05f43cb466188ee1982595c52100a52ca61368492964b09b44434b238b6648548a2885104c2216a590c56906192c7e7a183df162f0264244432f82d20cba2b0c17d0ac12c4e26191451fd213c20ddc1e503752c3e8ac864a961711342124b0389861b9a4efc9df16052c262a3906e93bf146c4ef46198c321a0257ac53b1d452bb62a78551197d2b9e660854d19852b8e1f0840695c301d423d8f1b04452a36063819a93772a344dd461381fa184a546cae70c92197c5718a65151a29d4136830705da2a52546c50f151a2b842f885b30b8e10848884ae794b22b8c9658a6495c72b8c2da927f151a136426d85dd0842171a571c5910b1e26ec2878a8d21462b862828a8e95bf0adc15c825f03692b6e12f816d06012b561368fec95a311347ad4acf856a13ca564c43b23352b16171815a9583110c3ea434386863d3a55ec09b20412abe05d808e8e13153c3844aab82ae00e40aa4aa981a604aa309c0eb0222184c87b4aa786860d92433c867162d283e50784fd0a062832507ca0f0a1a290a01ac03500b12a9684084da816f14c405b4aa18b363cba3bac7751a9929be69c81f51a9529b61ad842894cf0ba40aa4a5f8aae20f252ec025002a03da52dc06f07ca42fa51fcd691a06042c67849fb8b16164c15b49cf8be60b9c84949bd8f5235f24d8c66b056d268e2a384028ff7013c3fd496b87d2215a4b3d1731a39252e10d892fa0160a52492c52f161d21e62a284dc90e3082c029486b9e9623e2432c2e310c921a6227880a90cb422c01581231361215e0ba8488908b151c029483781060d6c1e742218a8e088215ac5910b120ad241ac2e706590ef61de90ce8ff706a412341b5836a07aa06fc0df01c213ba3e3c451072d13be27584ef0b290b76337855705b91f1604c805a860b0d0421440dd81b60372123c33b2161060e1f2883682bb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x262a2d2c37f2129165e2e88ca68ac7034c59c44438b26163489c8b8688770484014434f824e11ba162c94926210ab600a808883af075c65042a585d204842d081591eaa055403d84ab062e44ec3ef41ff982e11dc5f941e386b231da0ebc1e30a2e16ec00181ff12ae130c2a2860f18fa205431881bd048a3d5c0eb8cb683ff145c2858ac70b7a078c28581ff0a2e130c307800311121dc417a8f57196e325447d8563193d07fe28b81e30a16151426188151ea606f47ab8cb719be146421d41e3855a07fc59d85bb12ae130c17181e30b16164c2098a9d0aae0b5456d82da83c7110c15686ab1eae0b8c59d81ff0b76145c4ab82c5198a2b1c001915319be0a9407282eb0a3e10a48fd835d214204944828a89072a155c0e086d303c50a9614285a519be32f415281f518190ab60ff8517167616ec4ab8ac70d3e0ab41a7897b186e260c13588af19850d3e15685170b76165c63882f50db23df433d42ad8a2e2cec00185bb12ae2b1c0ff869f18e20bd42cb8b5b14ca2d0c4ae8c33169e0ab4135887500ea1b0c1758ae1086e18f40de834f043e21441ae835703f6178448242ad85ea29941088b4283ff186c2dd895703fe2b1c0c785f3198a0b9c7ab82ad086e0d3c4208f7b0c6a1a141ef924b0915186e02981fe8b7b146466044438a2e14646568443140d07fe28b85bb12ae2b1c3558cc30a2e16ec4ab8ac70d56260c66289770822186c2f985bd086e0d3c7cb81ff0f9e19d4919846e8b7b169473785bc8d57165c28b8c7105ea1b647be8cc50b7619ee4ab8ac70cf62ecc5f3434f8986444421584230daa3e841a7467b8b2e145c63882f50db23c4433d89df19362c1a33dc51705ea165c63885db0ca21b6478888f9142a326c508461b8a2e16ec4ab8ac717b2331463882f50b2e1b6c2ed86770ca2186c5f38a8514b22a44545838124e232e4355461b8b4a145c2dd8957158e2f6463882f525ce165c2ed86510c3606f433d461b8b76255c5638bd905ea165c888834b198e3b4c58d861a998f0bd42cb85db0ca223e421d4cc58a2e32da33dd2710cf52a26542847315112bee57b847315f5330e4c3847b17f12ece5d98a90998324c423d8a04855b454c66f80e5037a056c8ab9111055a433c65fcff9096932f686e8e9699770bb450a48af85da22bc8ac83aa997306f41a59110996f2cec91c4c718a5e14ec54844d386ae09121aac4d318e10cb61aa931e84e709cc0c882e5065932d601d803f02b532ce2619145066e2a72646c357191931de2a188610d3203cc63b4af188ee2bc2658c5f31e552cee650850b196215142a185b719323e8426a84b91676102c20885190b2e145c5088a091e522812658c50b191f130c2db80030c62323c26b4cad8a2e224215ec2bd0cd60b5a653c5d314a1328628b8d46907b17dc7dd80191079327e28c852f14a1326626185b7000644441ae8357156a319259dc0031675325628c89f4991f2a740f28c8d89860d746324c8186b20ffa63fd03b15c531f6008835d09bf31dc26f461b94b22bdc30d895098ef18c400184d70b1e162459d4c75937a135a48ac38702f205f448a4c718836165221dca070876282a26fc00309be1364637c35d137931a601a83d509bd1e9e1ac87a71015066604e80ad033127ee4fd81b4807b00f40ad4a5f85120bdc6298dd701b2297a633c4110b2931963b8834898b700e41204c57891205bc2374c518b1e2cbc2124c4f85121e0c4d882dc962f08e458b823c8f9f1f3c2124b3b967610a2623c3dd06851b260ba80b08a17142c3644b0f961e0c22567c54115c1095e2db825504ae2b3a61dc53906011b2628c8a490a3228a444c8f0f0d923c4461d4c3f83ca187261dcc9b14891cbe29c872e8bcf17442f34c3792ca11ec5ce4c3392ba11ec5a74be388f22bf24bdc94308f62a124bbcbe312ee25ea4c1cbf508f6260a2b5c97f21f623a22b1c56b0ac615d20a5c14b20f93066174808702ad02a607e80a8981f17cc0c7883497072e0c8c64c0d912203f45034bfb847a3d2458b4bed81b20af248bc42f172504ae786812b1552245a5f3c2f514b22a2420888fa8cf70bd457e867b15f1185e30b845c8c2705ec21e861297cb1dc42124be388ea11ec5f6497788e625da5efc95d08f22d52071c0e314da00a25eccbd908f611e45f74bd992fa11dc4bb4bd781363eb25e8c52f183d2f1604d8f408327027405681928e2f14e429b8bf0874b07040e18afe87471c5c68b439fa0720caa1cdc3a3074a0e7c1cd8dc0874b3b0c1d28dc28747371476783a31d892f0e966924a972311c45f6404b8b62012a3a3cc1708e23032369c747140913f617484fc85433ff411c41678cd60a8206ac09f015602b40b681670da62e441e28804801b003406a4b93801a2e4a036c00d00d92dae0068b6a9677003459d4b2f801a2cba552c00d1549296e0068a5a9723003489844c9801a1322560c00d1f55091e006824681f7003407d48d3801a234a1a4c00d0691230600688c0937b00348404487801a121a03fc00d00fd20860068820834b00340d2425d801a0972482c00d1c4909ce00682728b4300342d043b7801a0eda258c00d096101160068044848b0034122428d801a0a32466c00d18f91fb60068e228fc70034924470d801a1c323efc00d22491f5600690b88f6f003486147b5801a411a3ccc00d20e5) (ReplayFast.packedGroup 6 0xfbe1bd862f07dd363e68f836f1a4135d6091848a99f7020c0ea4ceb8b3607048ce4cc58be640425cbcb970a9e2e6a623c59b23392dc60b98018891f040c082801101320152216c26904da228a087cc47021e07cc662842d19fd043e699842d19f9042e2478b710216043c67d4b7196e233aa680ce731d6607cc74a4c479aea10b468048ff849e23fa447c343188e223a6c6d235084918e613386389b0b016c02c809b227d360e0578fe29ab3056c6ac8158951b2a340558fce9afb146c5074d79a276486a6baccc51cb91e4e1b38365013a1e4a6b7c5df0a2205640b1829e9abf15b476c4d498b1635224e2c26d04d62712447c3e90969222e445826b111d262e1b080751b9906ee10281ba808f08fc023824092fb262c4be48898b1e22243b84d5982c62a3247dc8fb07ee2fc25a6c5d51f091b5636a8b4c9aaf3efc8af4c7d88121ebc7d183c88b9716d42e543f1871a0fc234cc3590d312cc65988fa309ad31be6378948932b05e44ca49b1851226c416b46b78b36276a1f8c41707e240b423445cb8bde172a125c24b0d6e431c15b80ab02012a2663e83fe93f716d44fd82b291432a2444581c511410c1652e83049aa7008c008802518c9059e06881669163253407588b09aa329743c44d4fa26e0e526a6c5dd0bc20cc26a5c0f5178210a26a4c58f0b260b3266ac66b19aa319a6a3c54f1085351681683ca9a87420c1db424588b209141ad80f5085518ce3198c2a967f174436f483b9e8e2cfc1e745bb907616ea633c41118652a260e392928b7716ec5448c66838713340e14d3f8a9e277a69ec0c507a134c610287f09a5f3cdc1e54d2d81463d3a3c1c2f70f05020e04191f49a57048416d4d2587b6486a68cc3c119610f4e07a83d29a2f03147ce4d15804e47fa688d27113bd33de10180b092c3258423c8cf6950b2a1423c92da99ef11c44af4cf18ba21af2368c4250f9e1b4421145bb907616ea273c35909cd001617480048377132c0dd4a8988e22a22362c5390d89038e3c480e297070f945c14273812a09ca30bc4750c2d085e2ec8216922b0c0c48a40d58bba0352673c191200533961348ace90eb1fd443a4cc985a22012557c5f3101a0bdc6648dd6904b048c244408fa21636c45578825011e42bc1454ce384d2088a670c1c7138d32fe2a2885097c7130c43c8357111232fc5f14cdfa1d210441a442bd85120af25c5c67117152b8657084b699bb04a454549498b1e25242144b538b1e2d4a66bc4250f9e48ca5f1c1bb1919155e14482df05ee375c2ab8be2997f0814632428b8be632fa0ddc28b0375068e0d186c7056533560b9907a854b2334122802908420a92269c88909a51e2e43c89490f150ec623d83b097db2fb43374ccfa1a2478a3d5c43d1f3d114e3c88f3f0f5508f6018845304790f6601b819d07b133261148c0e998f24ec5108075139133166a181f31ab118e610e863920cd328612d8ca11e19161e2d88586998714e46244cc19982267c2398990998311ec23a8c4496d716445b54cbd8a7614dc4e245878b0e2cb201dd0a7007532e629d8539153d32de1368fd8969b2d346ad4cad8a5e474247dc3f511f52f9e1c0816a93170fe41fa898a91eb23d45f34be397c60b5a4a3c17f02f2251a248c491178d329e12d8aa9194302ac104816c993f30ac5fb8381182105b616a816d05b5326e85085b920f532561e88c7da4a60f3a63bc0af247931c689d8ffe908717444214bf39dfa2fca4d2c5391349319e23c8c3c818f031c46848db922a236a61bc0fd1c5530ce8ed846a981b12dc25980cb07be100a129c25322710bee03a82fa86f730341bd837d1ae50fbe8cb83ee94370fe41fa8a1a81ab05d406a4c0d9aea0de46c24bf397ee0fdc60d4be791c20fdc4734be38cd60aca47ac3f907ea23d2273c4230c161dc2271c4e309ca139c76644e39d02138c7454bb39ada13946a04b939a9245ec69b4b87813602ac0ca4b4d9aae0dac6ac4ae187be12ca56dc0cb20692af66b383791ac522166b288851acd2aee1ff87a8910b0dac6b1403b8076248a41dc47708e611ec4cc403b8c160d642a1851f107600ec5c988850112027405f83971ecd2a2e20883e387c60ce42374a8988ea11cc4c54a85926a11d45184a7ba15213241a4496192c211d45bc4a578a8a17d479649bd97c625424dcc40d17410ab615683ca887f174c21f49a18a5e19a21f1c41107c641ea4c1c1c524e125ee0bd8a7a92ef2174143804709f925d643f805292db016c018912924f1252607a80f313791b9e49186e701ea03cc30589bc920b33a42588220838726e43ad81c314ad23ee1fc8c4891b32af43da443f8a6a21b206dc103020a036c21f45bb8b7626223d3c7a7249e23645e948e386ca0d0421148d38b36244212bc25304ad013e881804e81ff0b9407f45a38b462d32460c5f31ef5006e265801a82c300940b0432d898a0cb2230c06308c11e262098aba8c670bd431945d78b36175a162c5d321c101fe04a807e82bb0b143c440b78ba602da05ac0b502b922be0ba88e28caf195c460445b88e6116a410c0691041220e4ba88d290eb387448247df8ce204123d3c96d110605fc4d046d59e8e0f22369c41f0b291aae0e983aa8d3f244c23c88828cf7274c23989d68ceb17742ef82388c6b1324633461b82063f1420a84248b7b150c3d345bb88e2)) (q (ReplayFast.packedGroup 6 0x23a42ed8f851086199c590497f912228544ae89f5126225fc4f285ff13a125fe57e88fa92bb25fc4e8893111f6076c4ae873d13c925fe47d8f9513ca2744498889121f6191c7888a151cc228424aec8fb112211343098a0a91f7075c50947e18fc2115a474c52f14211f86266895684c309847d085450c6110ee17185130876096a3cdcbab04d62a4a387c53b0a722a4c43f8bf68dbf14ec54a456b85c60b5228cc45713ca15ac28c8b5c8ad7231c4f2856b0dbe1c3c2a190628e1f2794463856b0dbe0b04295850516b11b7e2cd82f50be217bc5a18b5502fe45fc32f86df0cd2078c5ef46df8a5e2d6a2b5c8c713ca166c17a8b4f0a7215ac2f885ef16862d540bf8477164915ae5a78539118e2d7c4f2859b05ea15ac4ae80eb08f6310c35e86690d860a0c7b986eb0d4a0a6c0de81c114ca2d6c2a282e1192e21445ac456b8f3612b40298f6515a2113438782c88a17039402844578a162d5c3f0850b16ae115c39e8ba48a17142c611856b0c8e3c447308c1e8ad715ac57f450b8a16308422b8ba50dbe305438bc44d108223041ef818f05ce182405f8125023e3f9236fc48d08ae2e942858c210be22cac38b8bf111f611dc36f88e9087a076a36fcd3505ea1b7a22bc45718462d5c506826d0d66307a22bcbf508ad1f8659d8c2088af2f4460a8d3506060bd414487e10db6115c3458bfd02fa25fc27482f3181604647eb81da97fb34d417a86690cbe45fc50647e1851230543f0847108f211dc605897f17e213a4092907d0822492c1718b2b115e420c1c682db036e0eda22bc2eb05ea2bfc22b8aa097eb2cec6108afd8b6a3d92026c4bd0099276683687ca8a7f16cc65984da8447276428d8afc827714dc661413997ea14fc0e3826b0446166c09c829b026a04ec18541398ca219242ed865f02721f6a5fac1c70a7e166c31d86410c7a3dcc331829b052a1f6c2bf81370bb523668f282bc918b09a41358a02911712a46bc442d885a222a461c03100b60f5469e43bb882211bc1dd8a8a8ac741942268562917f052446c48bd83ae1d1245dc54f0e5922e6324865f22fe28da45bd2191659223645a88c30a32223245ac8b9117a22dc45a8503117d22e6287888c916f16cc7b288b5158e22dc45d83f3086611dc45c88c517db34fc3964beb807e035a125c58b0b2610541254b9f9a422e660848d06899f133c26c4af585122fb2565c4c509b922863bc89cd136e071c4f643a98752292456581c1166d1d064508af4833704942a787090e8207ec1bf819b05b5036e7e2923501b50f1630d8d9a817f055c55580bf07892e5616f820305f20b620a6c03901a6053407b4b51972a15345cc474b8e9635b2435c59b10d52cd613382ed20a52bd645688bd03822262564c3492271292e6b081f91a750e7e2f085dd073e35324d1c5d119c90f161e289a320b5196e59583fe8c23196c308489d98ae1202063c0c710f902e605c83ca81af03dc06b84228187030c02d8d408adb075c44e40c39a82030c73d8a4b0ada3a12525c0c51a81291e0f8912a8ff316643fc463985c60a2409284e905b60bac0fd86388b5f16bc176855120a5236e13592a6870f0e1c46d4a458a5e0b12413cf11188116960fd85a48e8b292c28d8c268d9b14ec36646f186b2150c26f84b90d311b3647c81c10c9a18f4671469183822bd226bc2f721a2135a24bca3b1452125c49b86cd11321a447cf46cd94761bc451444979452125c348c6911e22209a24bca29092e209c5238a2914761bb43668ac8892f28ec5148497143a1d14378c43d1131125e51d8a291492283421c85210be227f41fc88270de21a5c24b8898904f31045224485876a121459a83ff104e10bc89a906495f332ec4f24ae78a5e14e45fa4aa5a40a2c1a087c10f17252a7e5108b1103822a7a2d6c4410b591cb639691b48d930f7c36447938f260d9401281031a152a1e0bd84790931281e009902492f334841b98d2292df075c573485b88a212023c1cc5922be317a26bc4d70f0520d60ba87d48faf1b040ed470f831e17bc4608841181a0f7c3388fe5106a011409280bf0e1d14ae2d985c8854716ac15181d30a5517a67c591590bd1098626185b3153a216c05782611e9e4852355d1410ee9135e16f844283b7076c6008505140d110e1448ccf0579076e50381db0a1e2ffa0edc4c308862a1c2a2860f09ae076c3eb8c8c8887281c0ed853b15f2166c2db82f504d2070428c8c050e7a2e7c1448ac717d633944bc82e30886084483c8f1c888711dc7b28bfc83b7076c2a58b5108862a1c5038af911f2191c7888ded180d0e762b7839d09a1110e50385450986076c26b860f0a3230142d9912b1965076e5038d9d173e300c57c87d703ae143c6028bff0be2442415f85b3098648545a884f3180e0a140ed81b10d560bac16f896f14c6037c22180af1e9e3ecc1d680151f422a92355c5ab0d560a8a6cec26d180e36748ae8b509b3b300c603854f04da075c602850f17fe48542d9830305120d0c6c183211ac134d62cc859b15fd34ce69b8d3506e234ca6c9c4411a6d36462c58f652276104c2c9858f153a0d0c7f384f094fb104c2c5858f153a10542c985c7085617743fdc7fb10a124560e681cb00510b2616085b505911d6e098817f0387070c3ad8aef038229f241ac5f110690e1e1c3891502f62f52317cb2f0851) (ReplayFast.packedGroup 6 0x16e4259413396ee039e2de81d0817706c48c882388097012c4488a070176139c01f8b768177012c4488a07118e3e547e2889908b2002c35c811101761aa41d181c10ef23dfc4dd40bb8096224435c85f10176401c3a040bb818e281c07386a90175044600588c70b9e3e5418f8b871ea207a47a7810e81cf10442e78899118e3e547e2800b0be2108c0738d3307820c6408781e901db026c7ed40e7a2ee3e8a05dca0705be329c2f487cf1ec1012e2f88b2a8017231c44988e711ca224c46385f11f2a03b417280bb01ca3f1452e8f1901ce002c20583ad072a161c088804b13d2279c7f989f0822327342cf8dd8801702ec07685f105ca3c6407380e50016224c4638f95026604444f589cd13d2279c2cd85d50d890446088861321ee28c432386790fce2902088c0fd13ae088c0bd8b2d0c320442099c5f101da0b9478c88e5003e1b4205dcf951b1a3e5c07682e50016239444988c70be23e540d380fd03c2377c0758f1913ae084c0998d9b017610aa109c0fd1c0231340b18223177e2c2a0d3cf950be2231c4498213001503b60058893118e17c47ca80ed034e084e4e680eb22ee27bc08d838523ed069e7ca85cf118e239400580ed1b1a224c2f880fd034e377c07581e1063e0c6c70982131b360c94948421380ea084c4e98f011c1107866ef8e03021604d401883c4834f224c07e89b501d623a2076c00b11ca224c46385f11f2a03947e28a0714ba1ac407681a701fa382408d91771141069e7ca88e50be2231c449800b1f8a281c52e86b101da27b408d84ff22ee27ba076c0e522ee2ddc08d8365104203b44f389b7131627ba076c0fd0f26154c6cd400b91ca224c46385f11f2a24b400580e522ee24e43c9811a81cf239459c8cdd0c7d002e472892b0b363e544968285118e224c7cb893311d603b4073800b00a224d2005c0fd0b621c7438d8b2d08aa22dc34083350c0a1b04153824d034e002c2fe84e103c123ae449892d01fa23a630d8dde91cb231c44988e511cf110408d48e585ce224c46385f11f2a45dc06d896d0236342c07e850313dd23862f891b091431e4c4748ce1148503e607e80f9114234dc71b86e1021207446ef8df101fa2282468c2e70be24042463c5fb0be245dc51588bf8a06046a455c44707f22a1a452c26914b1228e2f89176913f3c1c8c4897114c50e161b28fa3070922661ea91290855225e26a81d08bf7146c0ed40bf817e05bc2fd437b9eb23e8c1bd48918be2468a11bc241199208da3c9c0fd06c211043c98e1f1f8a37ea43ec3c107fd125e24b8a4890f714ec43542fb84d20bea2e7c5f10b9d1bfe4b8919106510c161828f4e8d6f0b247b2459f8b3e277a2c3c5990d6d115662688b708aa161a36bc75516c907760ee8b6285470a8c43d88a302fa22aa151c94712f625020f9c28511ca0bb48ae81f3054519fe287811a8cf710e459f43af875e32aa196c32d1a29064e45f81490325152e2cc867e853b171c16485ce833f0d6401d8beb16ed035e06b842a818f031c47640df84c22142063c89301be22942a580c7118e067c468889111e1067e449850f08ae031c463854b01be2294134852f0cf617c444b888d038223e432690630c7a18042a1856f053a2382063c67b0b6a037c39e888d0b36031c7b288e681bf19ec06f873d033d152e2a788f0833f067c449867b0a0a23ac112c261197d067e21f889281bf224c06f850511d5037e449843f11a2037c2a585450c1e32fc261911b111a06f433d85b30dfe23c40cf88c70512354c12340df8cf616cc449826d0dfe23c42a7887d09e6483c44c84570a8a183c65f911b099e06f444683370052067c06f88c7051244f417082250dae3aaa44cc50f112521f644984c3087f143c22b40c791262344452848d00a621f4063843f1fa5225e29a88930cf60bd439e888d10d6231a29fc4c30a7d19ee0eb88ee8b5b049449843e3912a0f8c33d8a23143e2864449811b142e10346ab85ac8cf70f8c2398a390cf6289451a854f0b5211cc2f286eb0c923d9402885b501ca43dc4f443e3889a104431f83e3024a158a449c893112e226244dc5d10cd21bac8e248978a1a046a449c56d1126046c281889b112b16cc7b24893912e227c2e88895023622342cd85031136130c99086c51125225608d889708722252498c3bb0c7d23a64ed84ff13b9011e2ee80470a2122fe0b188be912316ac59a47f58b122d4a139c5f304e51d0e2658c3e8b0f17542c345e98b263282221c5d115e10bfe0fb8be285fb0aa4667428b8a7641c2139c09904e509ee0c786f505ee375c5578c0f0fea081c818828b04f5085623c8213042a218a15ec0eb08f238e208dc891142a23ec47482bd13a2046c4f2828503b61c5c4fa8af901510af64e8811b13ca0a140ed859b11d223ec17a8a0b087a28540548af913ea17c459586c51409046e0ed88fb0e7a27d415e82eb142a046c2f48a0a823723ec39e82bd142a0bf417f82eb13a223a417181db0b3617bc913852d0886281408d8a09024a408c92581fb03b616a41bf91f11421110e17186fd2022115a15ec8fb0e7a27d414485b511d20b8c4d8844309d20af41798a0903ca04640ed87431d52282a3a1c1db081a2744474859b11f61d0c17a844d048a2814239920d170123a6474859b13a123a64bf8a0b12ba27d4498817d142a076c2d4847905ea))) (q (q (ReplayFast.packedGroup 6 0xa2c2d6863710463df48e543198bde018c033806100ca133422286fd0c6e2f0c7be83190fde472c3f9431988e61f6428a874886270c643b586fd0eca2f0c1894319a0221d942d6831388e61d9a156c06100ca0a2a109c63d051505760ae821304371134005421382ba182443782130e6605742f985e10f1e14a423d87ff1e3240443b9821b10b1084e437821305d6019c03282f710ee1ec42d591f084cb425443b421b80c2019485990990889084e3c7815d0426007c3ac850f10b1084e0ae8c0f04ca018c033806100ca1dcc3ac81c10436252c31b858505063df421a845f1065073e032887700ce4254437415d82ba073c109887702ba073c109883300c6019c8e482ad10dd0be647c8758855b019c8364213842611c4294926c8427200c3c087070be21cf43d186130e4e3cac5958c5c839f0574425873d0e1620740e782e7055a11d439441cf903a1e943a6822300c21c4429484730fee1aa4366876882bb073c109815d0e150ab6031806104461e943b7872884271cf416f85f100ce01940ae8223109a1e9466a85e3100e03f4109872921f621243c3864c8427018c0308065024a492c6ff83bf1b29057616f85f119aa178c39e85290e7611e423b82130d5221140ae427188f211dc39141cf90de09c439982e7109621dc02986f50f6216ac092887700c6019c03080650a9e0a9c8f887ff05d6021c0e782d90c8a36a2153c06700c201945a3908f212909c63c7884b08f2166c43b85d100ce0194834886e82bb150c0ae421380ce0184032879d0e021fbc3e983ff07f203f47108d99077e383a0f0c2f9170e45320e4c087151233a20e2c0cb07fe151c54441a7a2da348a0cfcbfb0471067632c824082b300a4466883082674ad40ea412b910a1554063410f80e62af408d40f98052372407b40e7995a19f443f86a281af22c453040bf8392168c64140559196247c45685d110d5004e282850f1235002e7ca800b0026039c05f85f10b8e16cc44c83ff08620dec8a08054817f02fc17385f101ae03e421184d50bc503e62f891ac81af17c48d88d150026010c1af40bf817e23842f8881b084a281c35c86b109aa48da05fc0e7002617c409580bf0856297406b9177018e0d9455d40bf825610ac09580d701f2231c7ca8fc5017e297409580e70026002c2f8810f074607148bb836507fe10c43d49141186e1462087c5cf140e29744638f951f8a039c00585f1063e2e1c7a881e922ee0da408740bf81ce231c7ca8223087a38a407e894f02f639540ce80be82573e542e7812b114617c409983d501ce002c18c887d08620dec3554133a2ee4642095c12b0be23e542e3881b0b6607b4503842482570f542af800a822304c43a0817b0941035e01980d681f3039c07c8411090103e607c801308462a2c073848081f340f466b40e78e2e03e42b1811101ce40f4554842482231c5c2e780f90ac6004c00588c70be23e5484f879f09660c7c18d8189022204aa07cc7170b9e231c7ca8013001617c407c909f0f3e12cc18f831b02b2044644c861b22ee0e0c3d78403015e044207cc7170b9e22644638f950c36002c2f8813306260c7c18d819f22ee0eb480c80f923120b720cfc0130e2e17c40ac41338e2e004c2f88133003e05668d686d0826717c425b8ae10026100c04d88c71f2a186c44c8717060a30340059177022307bc07cc10f0972183402840e7802617c45c540b9808a0b5a02ac7752322292a025ccef03ea33b2009c5f1002603e402583d90855012e07c8f950be2173c00981a700962234085831b202203e42e7804b111a3e542f888c70026069c085831f00161aa407380550172364c56c40f98d52004c07385cf0be244a45bb8f95118e069c025888d001601541d1831f01722b6452a8441042502e607e8f7f114a381202ac7791efe0e9452c4013822244a40888031118e3e5409985b900962234111843d0d52002c2f88159033e02e404c816f00ae017402a862d002645dc429894f03da256407c8e0c817304cc0888159205a1ddc244805d07ca02e20cfc16910210566088803102660b9c0ac815b02c6141c060805d1a8904467ca81330b72012c44685f10222042c595832e82230444468819e822317c459586a903a2231c7ca81330b72012c111888d00162974503811103c1084e35485cf00163e5418f8fa5172606c410641338be22cac09940bf817e231a099c8c70b9e012c4468223087a1aa40058f9502663f1450386b116ee44a40f0831f170e07a45c941e1887a0e8c250877902f6103a099c8c700962234111843d1f2a04cc247819d1bfa38a40848e54833b231c2e7888d044610f40058f95063e2e1c7fa819d227e3402099c8c7009602fe4468223087a3622025c04b201202fc099804b01ce3e542f885cf118e069c00581e1042602bc04e83fb15c2016c18f810f036207a40098a070112083413881c50e821de47bf845684e3376c69980c7049b03ac4a14213809617c42e78213049a464c1e091b0849b084c02583d703c202fc0738f950be2231c0d3800b049a18fc2158a07091602ac35f81e9021d09361e0926c842702fc02585f10b9e427c25b831b03223ce4800863f0ac60eea0f0c0bf009617c47a381e1213e12dc1f4901503223ecc15641e1817e012c1fd8304817f17c4025818f108223041738d1915c202fc65841a784e2) (ReplayFast.packedGroup 6 0x2c243f94001800e011c03685ef237a01fc356868b01e219dc357862b0d4a057407d87bf00021fcc170901081f7001c02391bd00fe1ab434580f10cda018c033847508ba15cc29786d880ff001c033806500fe4254078c06300ce20b48e5880e80ff019c0328f7d00fe4254003882d10aa11d43fc407f80da17bc2a2906e808f00140338065008e1a24352805fa12a1cc2023c007000a1c9c031806723961c92004c00500121cdc3988005000e011c393400988f2001c8de806300ce002482786210c563df48e487810b36176c297882c8013001c0ae806300ce1dec3df91c90d1a18ac004404780ce447a003c05f000e01b40ae87d1008e17bc426904f02fa18a4332917f0eb9011e00382e1000a01fc023884c80ff001c170805f00da489c584852908f6200202fc007000a1cda023c5e31e3209c4294403f8b324782004c2bd0df5001e036800505c200fc02f8047000e1cc43fe884908f614a4913400785c21744036800500ce019484a86af0d5a1a94315867700fe000439485ef075a1cac287871c800314bc00480070002018c033806100ca11ec1d89085216e47740a1814107ea05e41a8861101e101fe170806d000a018c03087230fee489c38081790e7603ac09e40478ba209c403f852f054e011c391407f8e621ff482790490dc9011e0338065209e189c31586a5008d017e01f82e102ba1f243dd815d0a6601b4033854f054e1f042f783ad0f7a1f0c2d484bb224500fe17085d100da00140ae806700ca151c913803f0f821c843e484790a5e425435290b70ef500fe20880fb007e01b41708547244e0a440948123186500fe07d806d16120b842a3922702ba017c033806502a201fc0ac888308ca0b443c288af1d3a052401f834c82a30e341a9834f07e103ee036800505c2151c913926108d2054407d8731109205f423c904f0c4218ac3148f110d3619942f28b2109290546170806d0a8e489c9308469071a017c2ce85a7069a052603f88cd0c6903ee1c6806d05c2151c913806700ca47c4175888300ff02142a392b706b601fc64a406d80ce019443b88130b5221bc84a854f2241013e297816a800b013c31b866d000a073a027c005009e1dcc0ae82ad0f99013e002806300c2019407d812510ee21bc0278d9f08c219142a78da8809f00140ae80fb10de052435286ef00da21dc17087cd00be020403d804f08fa11fc8e280b10f62080c96040fb800a20cc07d86890d4a21bc0a4c00500ce019413240fb800a018c03391cb102501b6002886f000a1e3c425806d106611c42ea859b10e21dcc07d868b0db614c4299885910fe1ffa07dc0631fae204a036c00500ce0194437887700da197c353909480db001403687b109d20bac0ae87cd10963e2c38a407980c2019403c406d800a1e3c002884b00be01b43b980fb08ee11c43ff8833010e42ac459812501ea03cc0ac40fb800a166c033806510de174c8ee885910fe1ffc299906080db00140ae87cd00c2019417c82130c9900160ae806d000902d613585ae80f314ec8354005800a014a023c5270ae2176a01fc5510a9a21ca002c16102a202d40a4803f0906001201fc149108a0264056839706720722002c15100c601846d3815100c2019400282d11b750016698812102a2058405a8149108a001404d807909fa03ec0e44005824205440b080b505d22cac422800519d224140418041008d00160a48b2b108a0ed41ed8ac11a2e00140e28287221e00fc32282d3170a46e42339137255e16cc2e0834d1e0e2eca0a4c84500ce01841e68f3b1ba102d605a815102c2019c03084811ba102d60b0815105d205bc0ab8161016a05220b7d13b072505860a8812505d2055c83d816918cd0546043815102c221340c6880082c30544043822900ce05bc3f9911f0ff905460fc822d0102021c02f816102a2056420b92af046a1eec3e482a70fa108d611a88010a7221cc3ca84770dca174c2cd82ba846b019c03282350ffa1e742d582ed23e108d637282a70ce648043d6422d83f20204043806700ca1f044269029009e0544424838f0a9e425495786a50f4a1bbc91141f9824a07e2114c063045107e6043806303f208a63fb8849109a20742a7847303fa201a0fcc087016b02d40b7818d80c6019c0308839102e2d1c82f8fd682df019c0308b47054e19cc7be91ba8293019c03287c11092213484a86a50dde47ac3d281250b6a0a246a740b580ce20043fe911f024a1fca036c06300ce01942f7831305d21484913806d045e02d4719844d04b102d61749227045e17bc290816f242e02d40a4818c82df0ba4913822f02de11940c6c06300ca00c4689416f85d2489c05a8187046a419205ac5ef077212d2036c5ef0a420184032806d09f22ebc05a84651b7502d618f8bae80db1134192806700c20ba491382291b7a17bc03684b3095e061c12e85671ba501b60308067064a11841749227045a36d41148dbd04161234096816f05a2372c0fc80b51b5e0634251806d1b9e15a46e9432585d20c940ab818d030e080c52d8ac116650c962f78521024a0c7e90b921116650c4e0ae831284b317bc0a4825915c21122189c3130e760c6617192268627113417192270a52489c2f7806100ca0c4c18c901122ee16b41a6831f0f761ff4145909912490c7e23985030fb10c6618c87c31012018c033806100ca)) (q (ReplayFast.packedGroup 6 0x18e42c2807908e63c7c39a8c47019a08420dcc2670bc214b43d9829505d6193446782d482c3014c5ec414b81fa47ac0e98426824702a4063406380c602962a2807e80c7046c03180dd0246029422b8b5b1522141414288f9184a191c32980c70056076c13080fd0b622ee429f40a5814a13342a4412380c6277a052c543087d018e08d802b001617842ee850f08ae0eb4031844d00a5018e08d850f08ae150c2f085dd075a00ac06380dd001614b417a80a50296153c11a812300c64454435824c80c700ac005843714b2018c111895104d215bc35d8a868297115c015800b0a8602942f085dd075a046c2968b07152a261c0e082f501d6311a0a4c0750d99048e10d802a81bb1cf401540a5805611345ec40639636088a015c1d7160a00ac3f0405f8b36226a015c59b02462fdc615802b18223fcc0ed402b80c626140158123095a0494208907d15161b7424e863e8057048c5fb8063130a02940158bab0b360bd454980dd01ca017c0bb87db0cbe19a423b84731836052c608405f81ba0394015879b152605840318985014a00ac5d5859b05ea05242ed82111e3a194417581fb00be0a520a4c12317ee018c4c2847322ae304206ec02b0f362a4c0918bf700c6261405282f52176311c14d84730c9a1924608863d0cbe08740a481fb05d603720b0c1c111f5048e4ab806303c62612031c7e102c2046c0918a9300c62d7428282ff0e890586031812315262d7414487eb039622248518cf88247166c0158bab05ea082c135813908ae058456786f117ed018e0158bab185e17fc030402b80562a4c29d8b0500c6261416f812308ea11e423d8c1118362fdc2088cc5185e115c61581db038e153c2d481b90dda1792091c02b152614ec58282f5216e18f4139812316b909ce0158a93160a375c0fd8691023500ae031898505ca09cc60d85f3185e09d422b8f1918562fdc2a7847b0ab20dfc64f802b20fd09d6139801f183509ce6158c2f00c6261423c8b050b3600243758c4103b5018e4ab8c2b00c6014c43f827504e6018c029802b20b242b42d28c2e84eb1a9437782730dea2d747308c2e84e7018c60d8bf718220e246174063960a09ec5ae828500c60bac61785ab018e30ac1d586ed0caa1f5a031c063139d048e43588fa814b14dc38784568057076c091828916ba16c42c982a704e6306c1458125005602945ca80ff14b630645fb8bf3185e11dc45d8c2a84e70a9c1728b050be60eb45848c2f08ae30ac5fb854f1cc212ec89186eb06fe234c015898482472c140ed82e50fd6048c13a85f308fa0eb4617827308ae16a417582f70c962d7437586491306046a13ac2a705ca048c58281db0516049413a8c32854f14bc615428b960a26142cd8c1b08f218ca139c2e105aa09cc67b4275985e30ac2a781db0b52179437586a70dda164c205895704ea1d1425e89250d0607ec5ae8bb11bae046c175827d175509d62a28c2f1856153c0ed85a90bca1bcc333858b023609d41f48b1284eb0b842c988251aea118c799866f0d422eaa138c8ad0a6a2472132ca1b023509762ea860684b3297428f41cf9126073c08d42358a322b62118c6b715a108b68688fcc845317ec515421f8852147c152421389860a242db82130c3a13cc1f5883c8427130c95782890b6e0aac16e91e501c217843fd911a83f30d5c56541cf834e25e41b98b9919e5071610689b5136e24a44df8613138506ee209900e831b17dc00c416b82d6211a0b7c1cb037505ae14482f705be2362049c5430a790006000809282c3046c0e08b0482bb15540304151918a2a0c13689ca82930c1c5d5414386b61dc20a0c7571a3502ee8c080ba81f70a141358fb518f603ea09ec1c105f504de53c923f15610436086817b02f22f1a086c8d502fa242200bcc8b002e2f3a07dc92f1dfd03c6915920914f101e6609851b147101b619f834709f5015e17285f1220e44242c4806d066209d403c8057102a35f403fc43f023501e617285f10e7a01b419582eb0662002c21b910900fe03c403c889281e3442439e806d05ca17c4198832b23221e44118830e80ff464406184e5086235b2036c00b086e1cf488485f105ca0ccc37f806d00e60ca41758893117e01e64f78a4d145603f405485850fc901b6199806d04620c72036c2e50be2442439e86ff220e16243c88815141d019e0338d5f1d55019e2b28b8e80cb26bc2a789b280c709ec16340618ada146c477405f850615aa027cb1112b601d453040479a52043468740098ba62682003c2a923c9001644490a28003075c002815d00ce019400086370cda1f4484a87c880030574002873f00021d8403080650a7609a410f40058002001c3af8007000a000403180610df205e4075813d0c5219948bf8738800f0014030806504d60a2c31e8663061a05e437b8009000e2232004c1c11119001e2cd826b00c20194145863d0cc60c3431d8f7312960a6c2bf813700f10016002873702ba1c84000871f00ce0184032828b0c6e19b402f40018002001439b815d0fa2001c41c806300ce018440b840d0c2e05e438c40018012001c03180670002207402386211efa472c403404780120004023815d0f82018c0308007103a11d40a081790e15000603685ef008e001c8de806300ce019403f86ad0d1603c400080fb08ea013a07dc00700ce019441191dd08f6) (ReplayFast.packedGroup 6 0x207c64580dd0b3601e414480d905d63224297854f002e321c002c16f0009005e2d3827d150a179a000c0dd0b362cec05380790ba20294144847902fa00fc089811505d60bc4177866f176204640fd80d9105e3274297854f00120b1409f80170dd615dc25f84c101de03a41378201000103661448bb1040a19bc06c854503ee0b842da8af5056e0bf442890a322360384123411582fa1744184820f0cba14bc78892bc822705f423c8113061a197c0048ab682270294078403f807e2acc28789c0807f05f423c859b00f2174414481130a6e1fe401f833d0cda18ac175866f176204640fd82bd0e12243a089c4790b363244004865f0e9e28ca06ec0a515d6088c0be895500f217444ef852f0a9e0374334865f22fe275a06ec0a50902334c66c8bc503321572053c079014a029c593822315d605f43ed86650d2e003445588b4814f174405280a711be16ec23c8139190a150c1ac800d2236140c64340a78ba214ec2cd86690d26197c052810d0fb62f1c05388d4816f002464440a5814a037459d80b681f7143c48540dd8e7a029205bc07901f6044c05282f7193a14bc1448bb103f62cf42a78a45016e15dc649801f01b9044e660900925f903ee51b80a50a0a297c3a240df9532324a06ed2fd1085029605280cd83ae28dc063c51b0019029e455800c814b002c22680a7014a01e2053c00d162a2db4630899311fa43ec0bd80eb0c9e180c08b40a5801610dc06380a512a62b74446817b0f5603f434a86150229029606385d1014e039406680eb12be24cc06e80a50a1e266a06ec59b001610dc2f8887b0d8a25148038988819b17440068881119211e44498503121a21ec28788a9044a242a053c0a71102232423c85d1222a14b493640a7801610dc066895f01fa029c87b40cd8b52174423c817b0c261eac414869305d6188c3248e39028a0a5c08c8219050619bc53440c7801610dc111899916f2242407590fb01fa029e32786030225029643085ba80ff191c3248f110cbe029c2f6406392921314263835d0875010e28185170e8900ae1bb800d8056003410d802b008602945d3806300fe00ac05280c70b6a076c5ac828505da048a063c02b1eca0032031c0a51852031c031802b01be00ac03f800d0bde018c17a8457089a002c5d6831920de261c09c8a94818f00ac57e800c80ff00ac0528b0100872254006c00d00fe018c4068043137a066c21980c702362ca4574407f83b6066c00680cd00862ba401585b50bbe2c1c2d480c702fe01fc2e289b105d62c3a03fc0cd001a066c0218ae9018e05fc14484330bbe046c136807f1c7e3acc89d8e1680ff360c54688251ca9010e06e80cc801b029400680cd005601fc39e8ba6801b046c03f843f005603342da80630e7a2144261911b0f72010c318828d0692003407d407f8372115c29b81b908ae0334052807f0512066c2cd82f502c2152c43687471302104443241618cbe066c063817f02c106e603f819b023609b40e581d30cbe06e20e9c0a50336166c17a886d0cd226044ba81fe839702942978c2480ff066c2cd80cd00c60bd408d807f10a2130c88d8043158e18c41368cdf0396031c86d865f0cd211dc5c841cb958e2b9a0dcd0db018d066e01580cd04461f740528c170b6a018c17a867f08ae446c42884c306b20d741ab81bd17de337c1468539181211cc62380e5255e03ee1aa8a7c819b0334015806324d9033607d8ba30336033422b896508f22eb42cc8b430b5614dc421854f17510336031802b01be03320cdc0fb0f72033401585b300c6066c22b911b0986133c1ab83b703e232ca0cdc0fb16862ba4142859b175a16ac17a8537175212ec2a781db1882448c375837f0d1e492c4dc40fb81f62c1c60e819b130e06e403f80fb16be0a1460e80cd00c60bd442884c3037a441423b932117f106e629b85390dbe115c43f8bf88337066c2978c2c8337166c17a886d0cbe1d3c08d40fb81f6033408d82ed00c609b47e086b30cbe1924287845710a206f46884161a2fe046a07dc67f0469033603181db01f6031c40680cc81f70294614802b16b217c45d38b0103e6046a066c0a516022d6460b861313010296282811a80c7018c2a1807e80c7029403180cd0efe17740158549023614141098b0080c703344ef80cd15b2018c57485e10bba03ec22b83ad14b209ac3598b0681f7033456c8063154a018c0668ae9160e47ac37586a70a9e16ac2cc85e10a5a1acc2f3826b14b2151c57b8afb1222066c4a840cd8cfe115c03180cd0f7217842ee83ad005603ec11a811b0a0a084c5d340fb8bc219fc22b8063019a17741d68a750a5a0bd40dc867f08ae150c03180cd173a00ac239847708f62e845d180fb12c903362f0802b0cfe115c06685430bba0eb4031823102c10336066867f08ae166c29682f50d86176c334805f0d4a199c375823502363f0417581cb03a5084e109852a83a700ac2da85e10bba0eb4296876315220a2434e8c9704262a3a0e5c59b0a5a178417a86bd1ee61b0c31e8eeb0d220a0c83b41b990d6046a066c5e10cfe115c2ee83ad152a03340e0811a81f711342d640cd819a178433f84570bba0eb454a826b0a862fe42cd82f5159e49c44c38f7301f630ec0928078819b178433f84570bba0eb454a826b0a862fe4616859b0a5a0bd411a811b0382339414489870372)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac07e864704d2377432982df14ba281c36082eb0cae00cc68142fd818e099a021c00d008624fa17dc1f708f6085a021c00d158e010a17cc51500190306018805b2252030456241f59b1e0032025c78d0096042467e81f519fd0bde1bd800c85eb3d2409942f1852234aa177c67b0019075e83e80008333003428d819882fb078c4ab410d82fa0432068c1d701a1013e0eb804e81af075c06b415d83ae0572032c1d700c901860eb8060817f075c05f42dd83ae1e0a169c1d7153d0b460eb8cc6858b075c66042bd83ae2fca15dc1d719710ab60eb8b66854f075c8df429b83ae1a8a145c1d7195909f60eb8b7484f7075c58e427583ae2da2139c1d7162109be0eb8c3884d3075c5db426783ae24ea130c1d71321095e0eb89a6849b075c4a6424783ae2bca122c1d715c908d60eb8a52844b075c561421f83ae2a0210ec1d715ad08660eb8be8842f075c62f421583ae320a109c1d71735083e0eb8b408403075c53841ff83ae25ca0fbc1d7136507ce0eb8a2083e3075c55641db83ae29820e9c1d71391072e0eb895a8393075c4f041c783ae28020dfc1d713e506e60eb89628337075c33e419983ae293a0c2c98f12ad039e0eb80e682f7075c5cb416f83ae2b4c2a78ad682cb075c69f8b40819f033c0004161882200020afc2890b29056e040815a82a706c40f689710fe1052e134826d14fd04fe1f7800c8273153c1c08f170b02134209bd0af0001048e31785948197032c14340f1879e0f441ed9255231e2bb2065c54720de0b8427e8205048a03c4674918f01960722078c35301e1046e2348000822f41ec0004115803e086c4ab410d821a175c43141138046245a086c5d9042e484c31286291ee6199414d8215061904062cd86d881f7153c2e8830720a62a8432f86630aee1a9c300839c81070674120808323162412078c35b054903be4448545043e2032002c1f705120012074c7a90019038606389f681bf075c51640dd855226b206dc257204d034658e80eb132d03360688101082a10a205bc16502a502d61ee8304816720ec1ee881880f34ad437440498086003200bc5b50b9100060068017016a000417380b70166037406d804907320034240807915ba088c58a80fd07e6037a03cc07901ba0384006407980f21744024847701d203bc02480cd00f200341f984770b3617c40008f2b0a5a19ea077c001019a17c417380b716da318c512887b075a2a8a074c00d0a2a2894006851501ba120405b89e9009200341f9800105ce02dc05980dd01b60e6407e80df87fe389a059c0cd0016012406e890908ee0e6421b80b300f1037610d80cc80930334005844d00910366442800c809303342f8800105ce02dc06d8b2b16c230f44798c3107fe03f4024896d1a1102de066873d002e003405ac51b13f102ce48488fd11e60fdc45d890e802f003400b851b13ad029e1ab835d0519005e053848d016e005a054c5030019029e06680a9014e02d45bc85ef089a00348bb80b2816b005c03c80cd01b202d45b9850b21ed02d605a8c8681b301e400b80d904d61acc64440d9912a0332059c50316f902a60548017038e1334105830301b2074407882790582396a054c50f146100b6223800c802f00b400680170a1a029a00bc0a500f2005c6488b7b0296318a016c0cd000203742f784ad002e1334053807914d20a1453482ed01522a8a00bc079002e033400080df099a00b405940df921e005c45480a70a46232200bc0010416037c479887f002d037e4548001121e23f429980790b3603342a784431212037c0df890a81bf243c2cd85330a9e110c48480df019a0e6428783e281bf14cc066805f15fa2322053c0a701b32bf406640a7814e036406ec0dd001a037c070c51b1461037e000887f00f2003402480df0a7211dc2e8859b105619ec47e40df8a36286206ec00d156201e42e8859b060600044548137088e1cbc0f18a9681b3031c51940a7814e02de10580530001029e066830304610296286800c80e309ec029403f85c60614910400987ea0032000c00903ae000403085ef089a45dc00685031219005e07d88928013003428b800901be005c00480a50a2e2f3c0bc803f01d601c40de88b9053501c605280090a2e005c5e78179007e03ac59e86991982311429c9315028a01c403a8ab90a8a0b845668c9d047e2e04621807903f619b42c18b48807f0024593844b002e0294575817925c602945758cb713ad005e49980090a3a267a004c0a5046200060008009002e28c411180a5178e00fc64284910e2500fe111803f24e223e40de8ab1197e1414643403f814a2f1c324865f09223f0200bc0790ba2005c23c8009014a00fc2b089f90a1e21ec5e48a79014e14145e540a7814a32fc0de8bbb24e22f344138646807f0294575815f13ad002600b8001014a2b745a2896116f227a42cd874f0cbe00245bf4017800202944b4893304da257c4ce86b300f1000600080c71265000603c80a51676029c06e859b00022f3c46f8a79002e0bac5e6859b014a14bc2a785e70b522eea00bc289014a2ec406c8bcd03f62f24297854f09760b12000cb3b014e01e414480a500022ac400b8c85007e2ec464481fb0e121abc0868ad5146100fe00080dd00f20bac644859b0a9e00fc05b86eb0bd500fe2a78c610b52414c1368a84802f2cec05380011562) (ReplayFast.packedGroup 6 0xc5c18a8081046d00fe05e8115024a2e5407f89ab05c602c405c80451c2e00fc2c9859105220a3c16c8aab04560d1c258887881a3045442d8115033221fc06880d701de0ffc15e810b07023bcc1a7834d01fa02bc01381e900d9042e06381f281fb0f9c1a740ef81a2035c4b78431058e3b7a06bcdd7000a135a068c11505c6163428985890a8a162c149860f060e03bc21086dc819f09a413681f2819715141718241010208e41028f2d0f1607e415240bd824a0b8c04880cf000201bc2c783450a8a056448a8bc109b902460928348811f034c38140898a8e3c0c06582e910fe02240ea8cfb07a6349441b40898a4217c42a38f030196021c174828f040a06740d787f102da360c57689030f6e33a4957841f10b9001e04480070c1214b40068c53054e04941628267049a33ac0e54089800e0a9c04482c504ce09340e5887b0371022616f818f024a02240ab40078c1214b416f800d011e155c629800702320244063812d058a072416882428123314c093812905be33145358500811f0b7c0478cc512ad023e0968091009e02441228091025a018405e82c7022e428404740bd8b7204b403082c7011f09ec07e808f1b2d024609682c50c1214b416f8061001a17cc2cd82c701a243dc14286470c9e194c31480bf017a05140bb832b05d6024205ec12d058a02f2068c59b037e09d410082130382268a062c0c5017b0aec2cd90f71ee602f403a91150ba20872062c20100ea09d205eccf1042d024636786c104290226173818f0be60b1c1194069801209ca032c3e5069d0036006821b070500362f98065022612d4072800d055e086c0308bd70ce201a408a808f01123cd40628ac118d90226072815d06ea0332034c0bd04e50196072800d055e086c030806503220624801842b084a01742c5858f003228fa032c5f301ca086c0308089001a0abc06880e30b5201a4048811500c902f6075826080cb018407182c5057602f42cd80eb00ca210a05ec273009e00246e2409181ca086c00682af00d201842f98089021602448528956812340f420d864303060f2c1cd82608113126c7a2810a80d3039400682af04360184018806902ba339c51f4069801a039415780690be61b1c0118011082a2f9424f823305ca022404880bd214a035a119c3310bc602f4119839e855f086c30f818f05ce00c40aa866b02b90036089800c8213153c10b400d8be6003425a821b00c20f5c1578d0d0212349a157c00d0be612d410d8375019a0e0c338400d843600342dc82af16e202a44ab84c311790c6e69183731a4100362f980e504360184085849b063610a42c58593111e0c7c0d383271a3e00346904327821234140068d06863f039418d84290b1e086c01a84db12ad0c6e1ea80e5202e17cc10d80610216126c0d3819586e62e7a085c42b096e12cc79a8705021504762a781988227044c10d8061031e038c08e8198803f007c4ab411d80c2166c2a7852f01a216a416288428227086c18940d78436035c030832705d61b8c29d80d1058a4904071c20f01d607da053c20d138d000e053800301c60d5c1ae80c90b66044a053c00301c6029c85141138986000c7a78cb3015e0c7a071c41f083629f2064c5b3228a48542618bbd148e177440d8594816f01441ba85b31eca32040288375016e1cf406483850b663d94001831b01c60d8c3a1802903aa03cc4bb811281c701441ba85b31eca014c06440b786c603241c2819500a2000c19d8591099613245978113078602dc082812101c502de264811d016e2daa19dc375032a01442d984f1248e13da18dc35307fd065602883750b66163c1b184f109ee0f847f340c981920f7c1ba80510b663d945c4848881930d8c1ba80510b663d9419d80c90782065c884831b0e210326064840103290cee1c78375070a01442d9839507261cf41af8bbd06750e4e1c78393072b0dd402885b31eca0e321c9c3c124da0dd21c7cf351a4d0e3605287a6870b0dd402885b31eca0d6c1ff437592ae0e341c282c706e90e360288c8f09aa32621c2cc8112ad0dd61c2837487170d44396407d80fa31dc203405180a2031c1ff8359141d01fe0b08424808f011c6c540518092086c7b280510b3a16d4072807f071302a406389ee80ff02a406389dd13fe293403f90f68463086c118407f85da01fa1c2cad1000612a42108f3500c2155405488bd06c60e144ab8359191a1f7a1c2c0230e86040a1bacf351ad23cd41ba83631ac905a60b4902e870718242a1895686d7058408d400d86d600321b9c37300190dc61b8800c86fb0df4006437586ea00321bdc50900190de61bc800c86df0dbc006437787f200321b6c36d00190d86220800c86ab0d840064351887200321a7c45107250d362288394800311ac000434988da00021a3c46f00010cfe1c58000824f049c0004339871a000219ac47d00010cbe23f8000825304a40004125824a0002194c41700010c9620c800081730b7c05c41bb86ae06ea178c2e305e10c7e56481b4863b1b54006431988e22d32189c0c703910c3e1c089d882bf130c2db815e861b4c844ab430987ee09ca183c4d308450c0e2398be685ff2d2483c83aa838f04f40e342fd9882066217dc86b03e50b1602182c50822012417d82892146255a17dc04305fa11ec1398275050a09bc17d82c500c2326c16390fb0bfe)) (q (ReplayFast.packedGroup 6 0x210a006c0050be600340388185012d00360248085001a0e0c002400d858a00fc2ea8005001a0aec139826104ea033c06286cc812f00142f9818f058e273c04b8f2b01aa3fac56d902b096900fe01d803f01430284107403f800a00342a08473007e175467580ce807f0214024403b80760014024803f010b16dc0b5403f83e214ec13d827d050a09ec2ea85f3001a310c1628473030a09ba01dc115000b012416f803b000a00fc042836b0eee3d0c7b38956810b032c02680b112ae073422784e6807f01340028d51009200ec00285471e060b7c01f8085067e02fc065cb0312ad02fe02680b10ee221a44ab40858a8e3c0c01f88cd0f8e20940718117025224544ab403f8a8e0d6c04283d101e20f6c12087c702c24ad2002c19b054e066401d831305be001401f859b009a0b1405f8d46807f166c02682c50db219b47be86690dd608546ea821701961f2c02682c50b36176c32880d1022500ee01d82bb007d00ee01d8589061900ee14d8957007e013416f8049160604b4358803a807f0134162800501be166c01f81650265037e1628109028a037c1078235042605240fb40df828a037c13d822302ca110a06fc2c50ba219a437585db0c82042c09e82fd01bd042608485d1042d05160f88225043a05bc2214005809216dc002816a82733ca40cc413590b63b5a099c27b041e0e2c1114109821209ca096c0b102c23d2208cc0ab1f0d044e14c81bd01c5042e126810b04cd04260ec82fb04e9034616286db0d2e039408480d082170b1443581b882130b14072816100fe10a421b834b057a0ecc09a86c504ad03461fb866106320342083cf51060903fe58b81a90ce903f67a383c9016702cc1ff40fb86e6359a077c1970dad019606380a5092d001639e80e30e7a03bc002828b041601b41898dd7040a314c08c82c5037a04cc032816081df1cf402440e78b22163427983eb1359038e0248cbf12ad03460b08f90804b255c18980e3004a166c2e882c505c2066407380d10cd21b6414480050dd619b464b88bc81cf14bc0cc40e38626066429782a7004a07dc10c82c50b3642dc06886a50512001445e892503f62ec4175833d02f20182068c02506260b1406882a701ce038c03040d186260094162859b0ba21af47b986d90cda19a437580d105c2066406590f900c1039e88a821281af049400040d1858a07dc0dc805f03fd033e88a81be8197160c141857b050a0bfc10940bd84d60872058c023051e06b40d5816d0e05018e25c8b02807f0c241114021804a00844ab803f037a13642c88062807f01b429d803f19620132032c5d50b36176c365825c807f019403682e302fa00fc239826904e6085c46d82750512024437982fd04dd00fe03285d500da0b8c01f820f0432166c95985db04260a24048403f80ca00fc2cd827304f602861878198812309ac3338641012100fe40685f500ca175403682e30bb6190401f80e5188e091c1088eff05d62afc050403f901a01942ea86d90cda3df44ab802500420b8c05890d50232066409c803e816300441ae8c6f085613742558cb480df01bc1a340a1848a0bb412340958132061c08f911c812308ec77f408d82c2045c1a38423066a15f2040c53905c603ec17582d705aa046409281fb060501b601280c703a50196092806480430084658805280cb01940378095013e02840518021012232c42434065804a0b8c032858f0b221624865406585c6009403283470b263d8c26c895680cb01340328cb105c6178c012806d00021a142528157155601ec16d80b9119a026c19c808c80f70b8c6688f7106721f543f6406d809a019401282e30b260ca416d8f6304b60e441038f710f32255c0ab83bd09b9019619a81d6809b00940294045845e201201fc26f042e04240fe402592ae00fc52b8045007e066443f80e705c60094026854f0332174c022887f05c6039c01f8025009a042423983130b361b6c345806502323c5c206821480cb039c022887f03320b8c01f8025009a042423985d30626166c2ed8667043208d48bf81771f820bac1808f73227a299c965817a809b0c4c2a2804d08e60e042cd85d306021b6c36c8f730d1619b42688f210b02160c0fd8f17052a04640de82d91faa0a82026c269042e033c359800504e9009601280450626066443f80e7117a25bc218804d00ca1514598404d8ba6013423991b680cb09bc1aa8ef0808331bc4448306804b011401f887f00ca009405783e900820bc4010854505c60a840dd8914808300941f683e9015a027405784ad094a1274022803f033221fc07381fb00820464090806d04fe01ec181810880f7116c13780cf03160014083406d833222f44b784bd08b614947d382dc808300fc01082e302ae08ac11380ca804b12b4252803f00420b8c020806d0046009409082f10b42055c03d883480db01b4022803f0162020405cc2e305b60b640ba8280816300fc0108041095a12942a282e3040a00a40588157045607e2058c0450103047c8154041895a12940e680810a2201048a4406d808a02ac8154045807e00840cc80e705c6049405e83ad0bea0cbc19a84a51556055c03d80b104064b0417882db05b205642c9858d0f0a095412f834706fe01b445e896f05864a6c1568eaa807f0b8c08a80d1024a02f41d689ab007e0f941a3859306520c9416b891502b2) (ReplayFast.packedGroup 6 0x65c1248071011204dc52e81f51e8e40541b54089800a002c038844d0492065c01d8063816e0c6a01dd0170075010600280f502c2010402c842100de0ba407980630112029c2ee85bf0b8a31d400585dd02c20bd4050809f0f2203e4868925d0361029e03784ad00c90106002800b053a058403180f3008201bc17480f5014e1f8c0928346814f001400585dd0112009c05085b30b6a0b2405d861b08a606ac11e80731b062a3479e836912ce138c49040a18bba058417a80a08083183c02040a1836e027e00582a1047e04640a68000811301bc044809f00a624f204fc00b0112272c51789e3140601bc520889308f203ac21e810d013e15fc3278296811329442978597145e278c2cd806f1482022451186c5087a224a044c00b000a28bc4f1859b00de2904501808906a20ddc42f893c812f002c0e883a902a209e472f4095889a0012036c0b7007d01160058161024a075c1a3811901720f9470b80448027004c54d8ca88027004c0368053109e25241d3406d8152000c6574013801626a40098bda805b3e8c47140138016004c124802d012a03ac04b806d1481025e0168377012d027e34b8686812f11e4075849924f61a5204ac91908f20ddc24c869b0cce45fc449402d805a241c1a88918805b0d840168c728027004c06389e280e30f548948136802701c40098895000901c6005822300e203844ea886704da10cc3cb407184460d4423c837717d901be118800480db49f48bf404b8b4e16a411440359afe008e1b98d86802702a406389dc801700140258035016e0014009800b00de170c15f803500da040c0828023015602b40f48fb322c501b60028013006a002c03785c3057e106c036821b00e23d445c381072272458a038c005002600d4005806f07aa170c15f842100da086c02a81cf202e000c0e88d390222349a001c003000901561ea8421083601547d99017014602bc038913914dd015600283d501920c6c0e88111012a223417c869f04e2015204ac1a7032a33b2009c0050026012e17285f1075a086c032401380261afc002800b006a106c03785c30026027c1ea82bf015607bc038806d01320c8c2af80930152029a009c005006a086c936887d000a002c01a806f24da225c15f889f05be04147d183d50b86108420d806d043602548c28311039e012c009835706ba0e8443a4095800a00d4037926d112e0afc44f806d043617c40f0800500de0afc0058105006a3e8c1ea85c30842106c036821b0abe224c0e78f510f6a0714049c1b7041101c625c8f49034901be01a80b7006a0f540028035221203ec7d18d6480af2b041b54035800a01b4005821b086e015c018912900b2016c1998035026e004404c87030852163c26d80650baa031c2c38cbd00e20444037813080e304bc052893680af0014005873d00da01c42c585890b66170c02b8429140e1ac40f684db0f22283a038c2df00da01c40428095060901c6002806d04361cf43888097060a17c405085431612101c57681d10136157404984f500e10286002821b07fd025e002873d043602bc1ee83e1012613d41ff80050be2150c5848feb03a201c204ac3e900e9024e00281ef2272163c9074085810a02466b9808d86de35ea042c37906e635c203dd01500eb361c1bc8d7680e3157c507406f88e2378a036c00505ce1c44002821b00da1514029406d800a086c2f88b2b000a086c032854880d703ec6b24069824a0bca030c2e105c60a8a02fc0050006446a027c0050b6614ac6598180809b35940398b8d01f501260a38196808744a417b403f800a171c2d982f6801b0b840064025800a05841a3880b090a108a006c0050bde0eb400680219eca0012006c0050bde11342c58f190da100160128005001a00840218268804300340028399043e00fc0ff804908e60082024c199001a001410f80e1043216a42a082470b36351a01fc005043217442a0824708f642dc31e81c6801b0034004804d058a01844ab82bb00d600fc0b0800d00d2017c0248274801b01ac2e8806112ae0aec02682c5007e058400682730202017c788827502be0b72006c06f00d601844ab82bb007e058402682c5001a01d4036804e80df01ac2e8804d058a09340e5859b023a0f1a006c06b00c2255c15d803f02c20134162800d03b601b602f82010093057c024400d84d601ac2e88061057600fc0b0804d04ee0b14002800d199a332c5eb926880d7018415d804d058a083c10e81f70b360a9c006404d807e0184010c161000a0084171804d03ae049404a8d4b011a0cd424f8347223a201403d809b0171018e035806e80c3255c0f1803f12ae0584405844f007e255c2a1835902c2202c12c806101260f3c1fd849b236604a426f406192ae00fc0b090a50a860d6414d819900624c8c97f814d00720ff41a380f7063a0dfc03188bd253602f201fc29b008600fc2cd8070807f01b402185d5042a085c23986d91efa00fa006c00d00c101b6021806d04d6047404282c508e60b8c1378575236a09d4379828905a60242042c5d5023a1b641e38f11236a0024137407184f60284139406d83e2076c0ec840d0b3604e201fc7cb033100ee7a3836a804b0014012401f87ee0bba006c1790615001e2c9816d177e0b6a002c005003e00140038005003e00ec002800d03b608742cd85a900da1824162852d02de))) (q (q (ReplayFast.packedGroup 6 0x1e028802b00122e2400980f5086e03343fa80050bba177c144810b0572092c868802d003a001a009c02b00b2004c1bb800303120ffc5c480ed208232048168edf1c8e005409a855103210056305800901ea2524373887f218e3e8412582cd21060a32009c013002a016421880c5009603ac1aa8d6d06423b32025c04b009e052c1368545014228f463e83551d99013e00480f520a60bac627401580b20224114801518e615442188a2704da35b43a98eaa802b0224031890702fe00541bb854318fa0d6400183d7009d018e11483770aa2000c5c480ed208240b476f405980b2018c1bd889280c70164031808906aa01cc42d901900e23592031c00901ea018c42d811902c206d40d18001059e19ac56f406380b2018c723817f18d60d54039cd6b06423b2a031c00900c635aa02cc0090056328c064891b02fe0164031809f1ad501667238d1d0eee016a02acfb300e9002600485b91ad6123c004404f81b205e40fa401786ee033a00ac0170025002605f8009018e028456380bf002a031c0528a3a809b0ba42a380870105005e1ff8076802b031c05f83770006005444983d702f205fc68e4015818e002405f80a1158e02940714009802a02fc00b83ff000600240a980c2802f02fc00b804d015228f200bc0bf009a0ddc001807d01da07bc05f815d002a02a4507838910fe005c708404d809e005405f81530f220134039832d02de0da2004c00901420ddc0ee8c4a809f02fc01880152252059c1ea80bd0b1610a200ac0bf0022005401580bf01a2013c04d809d03de0d9c02a842101b207d40ae80730279015600a804f013607bc04e8367017e03442aa8054809f005405f80d1009e155408180591e0e25c48c8918103da248c0d98bb10209016602781030f120d9402ac04d1125013e01580d114ba108407f836501b207d420383e10121005605f80d100aa013c00880590212155435c801502de094408dc13d1a390426015804f01e2040c08d81d105ea151c2c7841b01fa042457180d882371e4444940598022034404e80150aaa224c08187891e9e013200ac0110056034452e84210d723d3c06c81f502ba094409e401181a200c4894805b07aa01641eb807101320274008801500061c0c3d080650f8e0f2a02acd85017e034407f855500aa224a07fc02b140e10840f4809b015e0c1420380d880ab02fc068855502062b1c0d880f1017a17742ef805502ba03fc082c1d10e82061472d405581e202f42ee80bf01a215540818ac700aa03f4095405581e202f42ef85dd036202fc01580d108360154129819e82070ffc47a8002818b031400940bf812a00aa00bc017138e09ac05f40c58aa20eba048c74b032101de1bb80028057041403b802b07fe0df4001402b812200c403b83d5020600ac1b880c5163e000a081cf471a5d03161b68ec6805702441ea80771d8200ac1eb80028123040c17b80770f5e014404840a184ca0ffc001407782063b6c3bb81190142035476e85790eee046406a89ab205a1b243be817303be05440f78077025a2d42050c1190ea102466b2836d1ac502365c4902d080e0f6c08d406586ee25f202fcd871afe0dc46c4403f800605ec01f805f0202000c05880a122520194210841d0122031401f808d01ce44a40488f47113a01d2062d0a900f5023615484ee80cb000c0bd803f00be0404050806520320d94894833700e90196894808d232900fe04a80a101f644a401f405f818e028444980030172010c00180b90bba029402f8a2900ca038c1b080c5138a3ac2030c1930e81002e0058060809b002c026414b80161ad203ec00b00f903be00580ee802f002c0a54005802e00120c9c00b0eb5036e00580da8323002c1c3418f801617e20c5c00b1ab10626005888a830f002c0c94185801610b20c1c00b05450606242800482fb00140058d9082f7002c1644179801635e20bbc00b151905d60058ffa82df002c6c1416d80163f420b5c5cb0009059e0058d6e82cb002c47f415d80162e320acc00b1a85055e005816682a327ec0024149801623720a3c00b0f4d05165918004827b002c3aa41398016070a09bc00b0ab504d600582488267002c14f41318016093a097c00b227504b60058262823b002c0d0411580163e02089c00b1b91044640d8004821b002c3b6410ba55e0012084d2510009041e9078004820b3d6c00241038b9a0012080c5c7000903ee2f7800481f3170400240f58b6a0012078c5b3000903ae0058bd481c7002c4fe40e180162ed206fc00b17a50356005827e81a3002c0cb40cf8016235a065c00b15dd03260058bdc818b002c13c40bf801627fa05ec5c9000902ee0058be08173171400240b180160b02053c00b071902860508df919ea0dbc1ea8df681430c8467a409f801631c2044c00b01c101260058048805b002c116400180020d1c1f288568007001400185cd000602240168ec88113000c76a836d1ace0f547624003800a028422680a7000a000c0448ec9089a03ec04f805c80070014005844d014216cc05885c9026a000c01d8ec901f600c48098d6f071a390a058c005089a0284053c135026d0286002844d1ace1b8404fc7771dad022680c8ed680c7002c0028fb70062065c6b7801680af02b404e80af07be015a006c00b02c20224211803b00e200340cb824900c50226002800b089a) (ReplayFast.packedGroup 6 0x432c78c83ff00320274370801480330004002800301e2005c14890cb1e32002c080802107fe108418291290109005e000800301e204040058a0708420084004860d01ee00cc01c8017060a02140fa83ff01da2bb458481830412083200bc00b0002000c078810101ee00cc210860d2222297400480ad002a3cc41f08405002e043200ac0010006002c078810114ba108403d808480170024171801502aa03cc00540158242002e005800d8512001a005c001000603c408082e30042044c00480050246108401e870c800701bc00183d70016007400683670006002400a8e4d06de0f54725401580120de41b983d51c91003600f800280170304001c0030f5e3e8c80c80748007002c00180010cb600340048013084200740fa4013800a02dc214400d800a000403684228017002c1b58409022e04a400680090002004c00a8019004a07d4306814d004f0ffc584802f03060b2c576820c804b0ed41ff4019800a10a400c8180802b002c1b584090069004e005836b0812003400480570049002e006800900160fa402b83ed0636004c09a819106aa15446c0400b800a00540138347091210241bf800d00122e2418d8135001606440a4853b2535005600a8027824e1222012c31b003b02a40c840158002003400283470232215c5c18b0916950036000880d008a014a004c00500020024199801d05c6005404a812f0cb60d9c0428421001a035c092811c801b00740008015012a196c1998009001900560028423002a1092002c0010b16164c088802102021074002800901a22a9c08a865b023e04cc04240058002162c080841d0042009400280b50032005c0034025804a05842c5802110b60004088865b00e900961eb80058002162c08881610042216c002401f813a016a00cc86107fd005e07a802107ae02dc008c0a703e9003642d812f06ce00d2002c0051dc601d41b783211dd100161bc807506e60c84770400390b600d2000c00701f6177401380011186000c004817905ed000e00880010bba230c01385bd01f60014001842301fa058400681f510b607440308d388007004407d80010bba3c0c0138459118616f4001835b083e0a3417a8595002e29ec59780d30052007c08c885b0eee3ef406a802501de09b400c402981f617747d98a73016613bc0b780238abe03ba00fc0010bba230c01380b700bd005e013801100a2010a008c0fb00021774781802708b2230c21584250286163c01180031569001600085dd1186009c2de801103a204e469c80010bba230c07d802710b61ddc7ee80050746005a008c0010bba230c01385bd01f60034211801102321ddc7a1901701aa013400dc0a70635004607d80010bba009c22c800d0f9e108c00185bd05ea230c008816f02ba129c02f401181ca177446185df01f6009c14382411eba0f0c01a803f14e6004400b400d81f600042ee8f03004e116446185bd0bbe000c2c78415083e04fc07e8a9d09e21d0c07487e9114e316c0144001814a003407d80010112240461a8c79163231ac41f8a2908ee17442cd817f1649003607d85dd004e31a431883ff003629cc17b874301d2249c646400181f6000448f888d134a23dc489859b08ee007a000c36101f6009c0008c55195202ec59b809716de0fdc0bf859b063201fc020800c800303ec2e8800101be032c070859b0d89000607d800113b6088c586826d08ee124a000c5d101f6166c0008a3b027631241368289005a221c0158146805b31244c6802b81023292000c59b0ba203ec0bf872f143a0a24136849308e226340b08125000201a200dc0fb0bba009c634863107fe0bdc00d8f69223634b4646400381f2000a013c0b90005008e05b82f6802b02dc0048fb705ed002600a8189001201bc02980d08013000c03780d105d204bc0c780f10162044c0048049227a15741558b2f09e50026001806f01a204bc0588289022a0494004818f02c604cc2ae802705d2062c07883430045009e0a781870229008e0118ead0ace3bc200ec06f01a1005600380f10202005407d80d100623edc0b340199aba0df46ad401581ea040407d812f1c2e034409b8c5102f2005403a800301ea1b4c7d980dc802b05f42124011828215a40234009825e05a2003c0b10005001603f8161011a039401f4003801205ac00180d10022031c08d4003802a00240088007000600645c480050bbe055a00cc01902e635aa00cc01d003213ac0354019801203d400c401d801203d40164003800e004400a8027000600ac0c4801c80070024015804b1ada15542108d6306f2159c00180db1aa9012e00480f5056e0acc0f38005080a17747a380b302060f341108f6702ea0412013cc7f0012005407a8027056a06341594027800e0044013402d856a0062013c4ed00d500760bb8066802b001c004801507fe196c2ee8137003a0794013858f005a02cc083402d98fe0052013c00924ba056200ec007002a196c2ef8009004e4a0a00ac0090022001c002806b0bbe25ac00a801d004e4a040738054804f05c40ab401d856213ba00ac009000a04dc2ef801100d6001c07a802b0b1e164c00a834103ca0d0c20e8c65025e056c02940159a920022008c0c10021004e044816502622652003c009000e004c00285df002a25b4008401580d60d9c1b280af02de009c0f5810e80273e8c00383d500d5)) (q (ReplayFast.packedGroup 4 0x3c4010800917120c6c00782e1075a029a007c0110012000c0788021001a2e2418d8085013202ac00580050646003c0c18093041900463e2800d800a004421483d5002a003400180f1158e004c00580210012006a00ac00500220034214800301e22b1c0008b0914ee29b40058d51002600847d98a73014602747f588cd00ba13bc011400d8022000c0788005085200347d9833701460054659835d119a13ba00ac00301e200140088429001a3ecc04e805d0016022c01d901700260084004842f0e0600540538e50802b0044005800301e200840048cdb00c9003e00280110852000c078807902be13540a2400d801a000c002815f000d003600280110852004c005800301e20084004842f001e006c00180f1000a00dc006870c8027004c008c00b0002000c0788101004200240028421002248cc0a68033256a005404281f5002e0064047902d004e0daa00cc00b0002000c0788101002248cc0198421002a02140108b88802f002c000800301e2040400892330066108400a8085015a023c02b40158022002c52e8f471e9e40541b580ad011d00468948001000603c4080800b002a0c1421080170bc2446c010800900210056001800101e2040421080170bc20b840058021013a1b849918a890029005e000800301e2008400280170522) (ReplayFast.packedGroup 0 0x3400180ad00023d3c002925d000d0006006816d0022003400580010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29152 : (runProg 6 (evenMask 217) (s29152,get4 s29152 0) p29152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h47 h52 h56 h64 h76 h84 h90 h93 h100 h106 h107 h110 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29152 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4551 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1047 u29 29),(R Z5125 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2078 u100 100),(R (R Z5675 u100 100) u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3335,Z7184,Z3335,Z3335⟩⟩,⟨⟨Z290,(R Z4743 u76 76),Z290,Z290⟩,⟨(R (R Z1234 u84 84) u120 120),Z5245,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R (R Z5813 u107 107) u117 117) u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3724,(R Z7590 u28 28),Z3724,Z3724⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4870 u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1604 u127 127),(R (R Z5358 u90 90) u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z6753 u4 4),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,(R Z4007 u76 76)⟩,⟨⟨Z778,(R Z4997 u100 100),Z778,Z778⟩,⟨Z1879,Z5486,Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R Z6868 u4 4),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4626,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),(R Z5146 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u106 Z2177 106),(R Z5696 u100 100),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3451,Z7278,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4768 u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R Z5267 u127 127),Z1358,Z1358⟩,⟨Z2488,(R Z5837 u127 127),Z2488,Z2488⟩,⟨Z3780,(R Z7688 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4897 u76 76) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1650,(R Z5390 u90 90),Z1650,Z1650⟩,⟨Z2735,(R Z6786 u4 4),Z2735,Z2735⟩,Z4071⟩,⟨⟨(R u1 Z814 1),Z5036,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1929,(R Z5590 u100 100),Z1929,Z1929⟩,⟨(R u57 Z3020 57),(R Z6922 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4338⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4654,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R (R Z5177 u84 84) u127 127),Z1128,Z1128⟩,⟨Z2251,Z5727,Z2251,Z2251⟩,⟨Z3534,Z7443,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5294 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2525 57),(R Z5868 u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3837,(R Z7741 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R Z676 u30 30),Z4924,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1700 65),(R (R Z5417 u90 90) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2792 62),(R (R Z6808 u4 4) u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z875,(R Z5065 u84 84),Z875,Z875⟩,⟨Z1962,(R (R Z5621 u107 107) u117 117),Z1962,Z1962⟩,⟨Z3104,(R Z6993 u28 28),Z3104,Z3104⟩,Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4702,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5206 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2332,(R Z5789 u107 107),Z2332,Z2332⟩,⟨Z3616,(R Z7519 u47 47),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4838 u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5321 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u52 Z2617 52),(R Z6717 u4 4),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3877,(R Z7800 u47 47),Z3877,Z3877⟩⟩,⟨⟨(R u7 Z719 7),Z4959,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,Z5456,Z1773,Z1773⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6838 u4 4),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4203⟩,⟨⟨Z940,(R (R Z5086 u84 84) u90 90),Z940,Z940⟩,⟨(R u71 Z2013 71),(R Z5642 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3208 126),Z7054,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4492 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4599 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1072 u117 117),(R (R Z5130 u84 84) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5680 u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3372,Z7211,Z3372,Z3372⟩⟩,⟨⟨Z294,(R (R Z4750 u76 76) u127 127),Z294,Z294⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5250 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5819 u117 117),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3738,(R (R Z7594 u28 28) u47 47),Z3738,Z3738⟩⟩,⟨⟨Z547,(R Z4876 u76 76),Z547,Z547⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5365 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2676 52),(R Z6759 u4 4),(R u52 Z2676 52),(R u52 Z2676 52)⟩,(R Z4022 u76 76)⟩,⟨⟨Z794,Z5004,Z794,Z794⟩,⟨Z1898,(R Z5490 u117 117),Z1898,Z1898⟩,⟨(R u121 Z2955 121),(R (R Z6878 u4 4) u47 47),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4631,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1106,(R (R Z5159 u84 84) u107 107),Z1106,Z1106⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5701 u100 100) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3456,(R Z7287 u47 47),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z329 71),(R Z4776 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1369,(R Z5280 u107 107),Z1369,Z1369⟩,⟨Z2498,(R Z5842 u127 127),Z2498,Z2498⟩,⟨Z3805,(R (R Z7694 u28 28) u47 47),Z3805,Z3805⟩⟩,⟨⟨(R u93 Z644 93),(R Z4904 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1654,(R (R Z5396 u90 90) u127 127),Z1654,Z1654⟩,⟨Z2743,(R Z6792 u4 4),Z2743,Z2743⟩,Z4095⟩,⟨⟨(R u65 Z840 65),(R Z5041 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1945,(R (R Z5594 u100 100) u117 117),Z1945,Z1945⟩,⟨(R u57 Z3030 57),Z6931,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4352⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5182 u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2261,Z5732,Z2261,Z2261⟩,⟨Z3564,Z7461,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z369 71),(R Z4805 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5301,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2547 121),Z6039,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3858,(R Z7749 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z680,Z4931,Z680,Z680⟩,⟨Z1706,Z5438,Z1706,Z1706⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6814 u4 4),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4159 u84 84)⟩,⟨⟨Z883,(R Z5071 u84 84),Z883,Z883⟩,⟨(R Z1971 u110 110),Z5626,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z6998 u28 28) u47 47),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1195 56),Z5214,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5795 u107 107) u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3620,(R Z7527 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z446,(R (R Z4843 u76 76) u100 100),Z446,Z446⟩,⟨(R u126 Z1546 126),(R (R Z5340 u90 90) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,(R Z6732 u4 4),Z2632,Z2632⟩,⟨Z3881,(R Z7824 u47 47),Z3881,Z3881⟩⟩,⟨⟨(R u71 Z740 71),Z4983,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1817 u107 107),Z5462,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2888 56),(R (R Z6844 u4 4) u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4227⟩,⟨⟨(R Z964 u84 84),(R Z5094 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5652 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7072 u28 28),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4614 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R (R (R Z5134 u84 84) u100 100) u117 117),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5685 u100 100),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3420,(R Z7238 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z298,(R (R (R Z4756 u76 76) u84 84) u100 100),Z298,Z298⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5254 u100 100) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5824 u117 117),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3758,Z7617,Z3758,Z3758⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4882 u76 76) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1637,(R Z5371 u90 90),Z1637,Z1637⟩,⟨(R u52 Z2680 52),(R Z6764 u4 4),(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R Z4031 u76 76)⟩,⟨⟨Z804,Z5010,Z804,Z804⟩,⟨(R Z1920 u117 117),Z5497,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),(R Z6891 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R Z5165 u84 84),Z1115,Z1115⟩,⟨Z2209,(R Z5717 u107 107),Z2209,Z2209⟩,⟨Z3505,Z7303,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z333 71),(R Z4782 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1378,Z5285,Z1378,Z1378⟩,⟨(R Z2502 u110 110),(R Z5848 u117 117),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3823,Z7723,Z3823,Z3823⟩⟩,⟨⟨Z654,(R (R Z4909 u84 84) u100 100),Z654,Z654⟩,⟨Z1658,(R (R Z5402 u90 90) u127 127),Z1658,Z1658⟩,⟨(R u62 Z2777 62),(R (R Z6796 u4 4) u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5053 u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1949,Z5600,Z1949,Z1949⟩,⟨(R u57 Z3034 57),Z6942,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4363⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4674,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,(R Z5737 u127 127),Z2295,Z2295⟩,⟨Z3570,(R Z7480 u47 47),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4826 u76 76) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1487 93),(R Z5306 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2585,Z6247,Z2585,Z2585⟩,⟨Z3863,(R Z7755 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z692,(R (R Z4940 u90 90) u100 100),Z692,Z692⟩,⟨(R Z1736 u42 42),(R (R Z5445 u100 100) u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u56 Z2830 56),(R Z6822 u4 4),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4171 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1976 u110 110),(R Z5631 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7024 u47 47),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨Z247,(R Z4716 u117 117),Z247,Z247⟩,⟨Z1203,Z5220,Z1203,Z1203⟩,⟨(R u62 Z2351 62),(R Z5800 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3668,(R Z7558 u47 47),Z3668,Z3668⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4848 u76 76) u100 100) u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1563,(R (R Z5348 u90 90) u117 117),Z1563,Z1563⟩,⟨(R Z2660 u116 116),(R (R Z6738 u4 4) u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3885,(R Z7831 u47 47),Z3885,Z3885⟩⟩,⟨⟨(R u71 Z748 71),(R Z4987 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,(R Z5475 u107 107),Z1823,Z1823⟩,⟨(R u57 Z2935 57),(R Z6856 u4 4),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4240 u117 117)⟩,⟨⟨Z969,(R (R Z5098 u84 84) u117 117),Z969,Z969⟩,⟨Z2030,(R Z5657 u100 100),Z2030,Z2030⟩,⟨(R u126 Z3303 126),Z7091,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4620 u107 107) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5140 u84 84),Z1095,Z1095⟩,⟨(R u121 Z2128 121),(R (R Z5689 u100 100) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3439,(R Z7253 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4762 u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1312 u28 28),Z5261,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2480 u64 64),Z5830,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3763,(R Z7648 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z599,(R (R Z4888 u76 76) u127 127),Z599,Z599⟩,⟨Z1643,(R (R Z5384 u90 90) u107 107),Z1643,Z1643⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z6780 u4 4),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,(R (R Z4047 u76 76) u127 127)⟩,⟨⟨Z808,Z5029,Z808,Z808⟩,⟨Z1924,(R (R Z5505 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6912,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4647 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R (R Z5171 u84 84) u127 127),Z1124,Z1124⟩,⟨Z2247,(R Z5723 u107 107),Z2247,Z2247⟩,⟨Z3528,(R Z7408 u47 47),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,Z5290,Z1391,Z1391⟩,⟨Z2507,(R Z5858 u117 117),Z2507,Z2507⟩,⟨Z3830,(R Z7734 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z667,(R Z4916 u84 84),Z667,Z667⟩,⟨(R u65 Z1692 65),(R Z5410 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6803 u4 4) u47 47),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5060 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z5607 u127 127),Z1954,Z1954⟩,⟨(R (R Z3069 u107 107) u127 127),Z6976,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4687,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1167 71),(R (R Z5196 u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2318 u47 47),Z5745,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3611,(R Z7502 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z424 65),(R Z4832 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5315 u90 90) u100 100),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6705 u47 47),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3873,(R Z7762 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R Z703 u110 110),(R Z4947 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1755 106),(R Z5449 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6832 u4 4),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4183 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z5636,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),(R Z7035 u47 47),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4483 u100 100)⟩⟩,⟨⟨⟨Z270,(R (R Z4733 u76 76) u84 84),Z270,Z270⟩,⟨(R (R Z1230 u84 84) u120 120),Z5239,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),(R (R Z5806 u107 107) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3716,Z7577,Z3716,Z3716⟩⟩,⟨⟨Z493,(R (R Z4855 u76 76) u117 117),Z493,Z493⟩,⟨(R u93 Z1581 93),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2664 u116 116),(R (R Z6745 u4 4) u47 47),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z3983 u76 76),(R Z7847 u47 47),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨Z770,(R (R Z4993 u100 100) u107 107),Z770,Z770⟩,⟨(R u52 Z1830 52),Z5481,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z2940 57),(R Z6863 u4 4),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4254 u90 90)⟩,⟨⟨(R u52 Z983 52),(R Z5119 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u56 Z2047 56),(R (R Z5662 u100 100) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3323,Z7153,Z3323,Z3323⟩,Z4535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4591 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1051 93),(R (R Z5126 u84 84) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3337,Z7198,Z3337,Z3337⟩⟩,⟨⟨Z291,(R Z4745 u76 76),Z291,Z291⟩,⟨Z1235,(R Z5246 u127 127),Z1235,Z1235⟩,⟨(R Z2449 u107 107),(R (R Z5816 u107 107) u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3733,(R Z7591 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1606,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1606,Z1606⟩,⟨(R u56 (R u52 Z2672 52) 56),(R (R Z6754 u4 4) u28 28),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z782,(R (R Z4998 u100 100) u117 117),Z782,Z782⟩,⟨Z1888,(R Z5487 u127 127),Z1888,Z1888⟩,⟨(R u57 Z2946 57),(R (R Z6871 u4 4) u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4627,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),(R (R Z5147 u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z5697 u100 100) u127 127),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3452,Z7279,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z326 71),(R Z4771 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R Z5277 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2489,Z5838,Z2489,Z2489⟩,⟨Z3782,(R Z7691 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z632,(R (R Z4899 u76 76) u117 117),Z632,Z632⟩,⟨Z1651,(R Z5391 u90 90),Z1651,Z1651⟩,⟨Z2738,(R Z6788 u4 4),Z2738,Z2738⟩,Z4079⟩,⟨⟨(R u1 Z823 1),Z5037,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R Z5591 u100 100),Z1931,Z1931⟩,⟨(R u57 Z3021 57),Z6926,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4655,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R Z5178 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2252,(R Z5728 u117 117),Z2252,Z2252⟩,⟨Z3548,(R Z7448 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4797 u76 76) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5296,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3839,(R Z7742 u28 28),Z3839,Z3839⟩⟩,⟨⟨(R Z677 u30 30),(R Z4925 u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1701 65),(R Z5431 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2815 126),(R Z6811 u4 4),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨Z877,(R Z5066 u84 84),Z877,Z877⟩,⟨Z1963,(R Z5623 u107 107),Z1963,Z1963⟩,⟨Z3107,(R Z6995 u28 28),Z3107,Z3107⟩,Z4447⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4703,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5207 u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,(R Z5790 u107 107),Z2334,Z2334⟩,⟨Z3617,(R Z7523 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z436,(R (R (R Z4840 u76 76) u100 100) u107 107),Z436,Z436⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5323 u90 90) u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u52 Z2619 52),(R Z6719 u4 4),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3878,(R Z7809 u47 47),Z3878,Z3878⟩⟩,⟨⟨(R u71 Z733 71),Z4964,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5457,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u56 (R u52 Z2879 52) 56),(R (R Z6840 u4 4) u28 28),(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩,(R Z4208 u100 100)⟩,⟨⟨Z943,(R (R (R Z5087 u84 84) u90 90) u127 127),Z943,Z943⟩,⟨(R u71 Z2016 71),(R Z5643 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7058 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4602 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z5131 u84 84) u100 100),Z1076,Z1076⟩,⟨Z2083,(R Z5681 u100 100),Z2083,Z2083⟩,⟨Z3378,(R Z7212 u47 47),Z3378,Z3378⟩⟩,⟨⟨Z295,(R (R Z4751 u76 76) u84 84),Z295,Z295⟩,⟨(R u121 Z1276 121),(R Z5251 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2453 u107 107) u127 127),Z5821,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3739,(R Z7596 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z550,(R Z4877 u76 76),Z550,Z550⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5366 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z6760 u4 4),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,(R Z4023 u76 76)⟩,⟨⟨Z798,Z5005,Z798,Z798⟩,⟨Z1899,Z5492,Z1899,Z1899⟩,⟨(R u121 Z2956 121),(R Z6880 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4305 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4634 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z5160 u84 84) u107 107),Z1108,Z1108⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R Z5703 u100 100) u117 117),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3458,(R Z7291 u47 47),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z330 71),(R Z4777 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R (R Z5281 u107 107) u117 117),Z1372,Z1372⟩,⟨Z2499,(R Z5843 u117 117),Z2499,Z2499⟩,⟨Z3806,(R Z7696 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z647,(R (R Z4905 u84 84) u90 90),Z647,Z647⟩,⟨Z1655,(R Z5397 u90 90),Z1655,Z1655⟩,⟨Z2744,(R Z6793 u4 4),Z2744,Z2744⟩,Z4099⟩,⟨⟨(R u65 Z843 65),(R Z5043 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1946,(R Z5596 u100 100),Z1946,Z1946⟩,⟨(R u57 Z3031 57),Z6932,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4667,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5185 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2262,Z5733,Z2262,Z2262⟩,⟨Z3566,Z7463,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z370 71),(R Z4807 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1481 93),(R Z5302 u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u121 Z2548 121),Z6057,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3859,(R (R Z7751 u28 28) u47 47),Z3859,Z3859⟩⟩,⟨⟨Z681,(R Z4933 u117 117),Z681,Z681⟩,⟨Z1712,(R Z5439 u117 117),Z1712,Z1712⟩,⟨Z2825,(R (R Z6815 u4 4) u47 47),Z2825,Z2825⟩,(R Z4162 u84 84)⟩,⟨⟨Z897,(R (R Z5072 u84 84) u127 127),Z897,Z897⟩,⟨(R Z1972 u110 110),Z5627,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3120 u122 122),Z7003,(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4462⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4708 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1197 56),Z5215,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5796 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3635,(R (R Z7528 u28 28) u47 47),Z3635,Z3635⟩⟩,⟨⟨Z452,(R (R Z4844 u76 76) u100 100),Z452,Z452⟩,⟨Z1553,(R Z5344 u90 90),Z1553,Z1553⟩,⟨Z2655,(R Z6733 u4 4),Z2655,Z2655⟩,⟨Z3882,Z7826,Z3882,Z3882⟩⟩,⟨⟨(R u71 Z742 71),Z4984,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z5463 u127 127),Z1819,Z1819⟩,⟨(R u56 (R u52 Z2891 52) 56),(R (R (R Z6845 u4 4) u28 28) u47 47),(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩,Z4231⟩,⟨⟨(R Z966 u84 84),(R Z5095 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2022 71),(R (R Z5654 u100 100) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7078,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4615 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R (R Z5136 u84 84) u100 100),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5686 u100 100) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3433,Z7244,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4757 u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1296,(R Z5256 u100 100),Z1296,Z1296⟩,⟨(R (R Z2477 u47 47) u64 64),Z5826,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3759,Z7622,Z3759,Z3759⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4883 u76 76),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1638,(R (R Z5372 u90 90) u127 127),Z1638,Z1638⟩,⟨(R u52 Z2681 52),(R Z6767 u4 4),(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5021 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1921 u117 117),(R Z5498 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),Z6897,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4643,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,(R Z5166 u84 84),Z1118,Z1118⟩,⟨(R Z2210 u47 47),(R Z5718 u107 107),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3517,Z7337,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4783 u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,Z5286,Z1388,Z1388⟩,⟨(R Z2503 u110 110),(R (R Z5849 u117 117) u127 127),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3826,(R Z7727 u47 47),Z3826,Z3826⟩⟩,⟨⟨Z657,(R Z4913 u84 84),Z657,Z657⟩,⟨(R u1 Z1666 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2780 62),(R Z6799 u4 4),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4115⟩,⟨⟨(R u65 Z851 65),(R Z5056 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1950,Z5601,Z1950,Z1950⟩,⟨(R u121 Z3046 121),(R Z6949 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4364⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4675,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5192 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2304,(R Z5739 u117 117),Z2304,Z2304⟩,⟨Z3572,Z7482,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4829 u76 76) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1490 93),(R Z5308 u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2596,(R Z6337 u47 47),Z2596,Z2596⟩,⟨Z3864,(R (R Z7756 u28 28) u47 47),Z3864,Z3864⟩⟩,⟨⟨(R Z700 u110 110),(R Z4944 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u106 Z1743 106),(R Z5446 u100 100),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 Z2833 56),(R (R Z6826 u4 4) u47 47),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4172 u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R Z5077 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z5632,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7026,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4471 u100 100)⟩⟩,⟨⟨⟨Z263,(R (R Z4719 u117 117) u127 127),Z263,Z263⟩,⟨Z1210,(R Z5221 u127 127),Z1210,Z1210⟩,⟨(R u62 Z2356 62),(R (R Z5801 u107 107) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3671,(R Z7561 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R u106 Z473 106),(R Z4851 u76 76),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1574 u29 29),(R Z5350 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2661 u116 116),(R Z6741 u4 4),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3886,(R Z7834 u47 47),Z3886,Z3886⟩⟩,⟨⟨(R u71 Z749 71),Z4989,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u52 Z1824 52),(R (R Z5477 u107 107) u117 117),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u57 Z2936 57),(R Z6858 u4 4),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4247⟩,⟨⟨Z971,(R Z5100 u84 84),Z971,Z971⟩,⟨Z2041,(R Z5658 u100 100),Z2041,Z2041⟩,⟨(R u126 Z3306 126),(R Z7133 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4622,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1097 u30 30),(R Z5141 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u106 Z2164 106),(R Z5691 u100 100),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3443,(R (R Z7254 u28 28) u47 47),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4763 u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5262,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2485,(R Z5831 u127 127),Z2485,Z2485⟩,⟨Z3764,Z7672,Z3764,Z3764⟩⟩,⟨⟨(R Z620 u29 29),(R Z4889 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1644,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1644,Z1644⟩,⟨(R u56 (R u52 Z2685 52) 56),(R Z6782 u4 4),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,(R Z4049 u84 84)⟩,⟨⟨(R Z809 u76 76),Z5030,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1925,(R Z5508 u127 127),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6913,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4324 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4648 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,(R Z5172 u84 84),Z1125,Z1125⟩,⟨Z2248,(R (R Z5724 u107 107) u127 127),Z2248,Z2248⟩,⟨Z3530,(R Z7420 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4792 u76 76) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,(R Z5291 u127 127),Z1392,Z1392⟩,⟨(R u57 Z2512 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3831,(R Z7735 u28 28),Z3831,Z3831⟩⟩,⟨⟨Z670,(R Z4919 u84 84),Z670,Z670⟩,⟨(R u65 Z1694 65),(R (R Z5411 u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6805 u4 4),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z859,(R (R Z5061 u84 84) u100 100),Z859,Z859⟩,⟨Z1956,(R Z5617 u107 107),Z1956,Z1956⟩,⟨Z3071,(R Z6979 u47 47),Z3071,Z3071⟩,Z4427⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4691 u127 127),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1169 71),(R Z5201 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2319 u47 47),(R Z5748 u117 117),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3613,(R Z7512 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z427 65),(R Z4833 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5318 u90 90) u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6713 u4 4),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3874,(R (R Z7763 u28 28) u47 47),Z3874,Z3874⟩⟩,⟨⟨(R Z704 u110 110),(R Z4950 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 Z1756 106),(R (R Z5450 u100 100) u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6834 u4 4),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4184 u84 84)⟩,⟨⟨Z917,(R (R Z5082 u84 84) u90 90),Z917,Z917⟩,⟨(R u71 Z2007 71),(R Z5637 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7039,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨Z287,(R Z4734 u76 76),Z287,Z287⟩,⟨(R (R Z1231 u84 84) u120 120),Z5240,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2368 62),(R (R Z5807 u107 107) u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3718,(R Z7578 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z497,(R (R Z4858 u76 76) u127 127),Z497,Z497⟩,⟨(R u93 Z1582 93),(R (R Z5355 u90 90) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2665,(R Z6749 u4 4),Z2665,Z2665⟩,⟨(R Z3999 u76 76),(R Z7850 u47 47),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩,⟨⟨Z771,(R Z4994 u100 100),Z771,Z771⟩,⟨(R u52 Z1832 52),Z5482,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z2941 57),(R Z6864 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4263 u90 90)⟩,⟨⟨Z1023,(R Z5120 u84 84),Z1023,Z1023⟩,⟨Z2058,(R (R Z5672 u100 100) u107 107),Z2058,Z2058⟩,⟨Z3325,Z7154,Z3325,Z3325⟩,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4594 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1054 93),(R (R Z5127 u84 84) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2080 u120 120),(R (R Z5678 u100 100) u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3339,Z7204,Z3339,Z3339⟩⟩,⟨⟨Z292,(R Z4746 u76 76),Z292,Z292⟩,⟨(R u57 Z1239 57),(R Z5247 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2450 u107 107) u127 127),Z5817,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3735,(R Z7592 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4874 u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1614,(R (R Z5361 u90 90) u100 100),Z1614,Z1614⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z6756 u4 4),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,(R Z4018 u76 76)⟩,⟨⟨Z787,(R Z5000 u100 100),Z787,Z787⟩,⟨Z1893,Z5488,Z1893,Z1893⟩,⟨(R u57 Z2947 57),(R Z6874 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R Z5157 u84 84) u107 107),Z1103,Z1103⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5698 u100 100) u117 117),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3454,Z7283,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4772 u76 76) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),(R Z5278 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2490,(R Z5839 u117 117),Z2490,Z2490⟩,⟨Z3801,(R Z7692 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1652,(R (R Z5393 u90 90) u117 117),Z1652,Z1652⟩,⟨Z2740,(R Z6789 u4 4),Z2740,Z2740⟩,(R Z4087 u107 107)⟩,⟨⟨(R u1 Z825 1),(R Z5038 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1937,(R Z5592 u100 100),Z1937,Z1937⟩,⟨(R u57 Z3022 57),Z6928,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4343⟩⟩,⟨⟨⟨Z87,Z4656,Z87,Z87⟩,⟨(R u7 Z1135 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2259,Z5730,Z2259,Z2259⟩,⟨Z3559,(R Z7449 u28 28),Z3559,Z3559⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5297 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2541 121),(R Z5977 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3840,(R Z7743 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R Z678 u30 30),Z4929,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1703 65),Z5435,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),(R Z6812 u4 4),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4147 u84 84)⟩,⟨⟨Z879,(R Z5067 u84 84),Z879,Z879⟩,⟨Z1966,(R (R Z5624 u107 107) u127 127),Z1966,Z1966⟩,⟨Z3116,(R Z6996 u28 28),Z3116,Z3116⟩,Z4451⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4704,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5210 u100 100),Z1182,Z1182⟩,⟨Z2336,(R (R Z5792 u107 107) u117 117),Z2336,Z2336⟩,⟨Z3618,(R Z7525 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z440,(R (R Z4841 u76 76) u100 100),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z5325 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2620 52),(R Z6720 u4 4),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3879,(R Z7816 u47 47),Z3879,Z3879⟩⟩,⟨⟨(R u71 Z736 71),(R Z4979 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5458,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u56 (R u52 Z2884 52) 56),(R (R Z6841 u4 4) u28 28),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,Z4211⟩,⟨⟨Z958,(R (R Z5090 u84 84) u100 100),Z958,Z958⟩,⟨(R u71 Z2018 71),(R Z5648 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7064,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,(R Z4495 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4603 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R (R Z5132 u84 84) u100 100),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z5682 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,Z7223,Z3384,Z3384⟩⟩,⟨⟨Z296,(R (R (R Z4752 u76 76) u84 84) u90 90),Z296,Z296⟩,⟨(R u121 Z1277 121),(R Z5252 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,(R Z5822 u127 127),Z2454,Z2454⟩,⟨Z3741,Z7612,Z3741,Z3741⟩⟩,⟨⟨Z553,(R Z4878 u76 76),Z553,Z553⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5367 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R (R Z6761 u4 4) u47 47),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,(R Z4026 u76 76)⟩,⟨⟨Z799,Z5006,Z799,Z799⟩,⟨Z1902,(R Z5493 u127 127),Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R (R Z6882 u4 4) u47 47),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4635 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,(R (R Z5163 u84 84) u107 107),Z1109,Z1109⟩,⟨Z2198,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2198,Z2198⟩,⟨Z3472,Z7293,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z331 71),(R Z4778 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,(R Z5283 u107 107),Z1374,Z1374⟩,⟨Z2500,Z5845,Z2500,Z2500⟩,⟨Z3808,(R Z7715 u47 47),Z3808,Z3808⟩⟩,⟨⟨Z652,(R Z4906 u84 84),Z652,Z652⟩,⟨Z1656,(R (R Z5399 u90 90) u117 117),Z1656,Z1656⟩,⟨Z2772,(R Z6794 u4 4),Z2772,Z2772⟩,Z4103⟩,⟨⟨(R u65 Z845 65),(R Z5047 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1947,(R (R Z5597 u100 100) u127 127),Z1947,Z1947⟩,⟨(R u57 Z3032 57),(R Z6936 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5186 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u106 Z2280 106),(R Z5734 u117 117),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3568,Z7469,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4809 u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1484 93),(R Z5303 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2560,Z6081,Z2560,Z2560⟩,⟨Z3860,(R Z7753 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z683,Z4935,Z683,Z683⟩,⟨Z1724,Z5441,Z1724,Z1724⟩,⟨(R u56 Z2826 56),(R Z6817 u4 4),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4163 u84 84)⟩,⟨⟨Z909,(R (R Z5073 u84 84) u90 90),Z909,Z909⟩,⟨(R Z1974 u110 110),(R Z5628 u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7018,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,Z4463⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4713 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1200 56),Z5216,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5797 u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3641,(R Z7530 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z454,(R (R (R Z4845 u76 76) u100 100) u117 117),Z454,Z454⟩,⟨Z1560,(R Z5345 u90 90),Z1560,Z1560⟩,⟨Z2658,(R Z6734 u4 4),Z2658,Z2658⟩,⟨Z3883,(R Z7827 u47 47),Z3883,Z3883⟩⟩,⟨⟨(R u71 Z745 71),Z4985,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R Z5473 u107 107),Z1820,Z1820⟩,⟨(R u56 (R u52 Z2897 52) 56),(R (R Z6847 u4 4) u28 28),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,Z4235⟩,⟨⟨(R Z967 u84 84),(R Z5096 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5655 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3237 u47 47),(R Z7079 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩,(R (R Z4510 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4618 u107 107) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1089,(R (R (R Z5137 u84 84) u100 100) u127 127),Z1089,Z1089⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5687 u100 100),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3434,Z7247,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5257 u100 100) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z5827 u127 127),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3760,(R Z7627 u47 47),Z3760,Z3760⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4884 u76 76),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1641,(R (R Z5382 u90 90) u107 107),Z1641,Z1641⟩,⟨(R u52 Z2682 52),(R Z6768 u4 4),(R u52 Z2682 52),(R u52 Z2682 52)⟩,(R Z4043 u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z5022 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1922 u117 117),(R Z5502 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6901,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,(R (R Z5168 u84 84) u117 117),Z1119,Z1119⟩,⟨(R Z2212 u47 47),(R Z5719 u107 107),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3524,(R Z7358 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1389,Z5287,Z1389,Z1389⟩,⟨(R Z2504 u110 110),(R Z5852 u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3827,Z7729,Z3827,Z3827⟩⟩,⟨⟨Z663,(R Z4914 u84 84),Z663,Z663⟩,⟨(R u1 Z1678 1),(R Z5406 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2781 62),(R Z6801 u4 4),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4116⟩,⟨⟨(R u65 Z853 65),(R (R Z5057 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z5602,Z1951,Z1951⟩,⟨(R u121 Z3048 121),Z6953,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4679 u117 117),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1163 71),(R Z5193 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2313,(R Z5742 u127 127),Z2313,Z2313⟩,⟨Z3575,(R Z7483 u47 47),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z421 65),(R Z4830 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5309 u117 117) u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2605,(R (R Z6559 u28 28) u47 47),Z2605,Z2605⟩,⟨Z3866,(R Z7759 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R Z701 u110 110),(R Z4945 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1744,(R Z5447 u100 100),Z1744,Z1744⟩,⟨Z2836,(R (R Z6829 u4 4) u28 28),Z2836,Z2836⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z5633,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7028 u47 47),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨Z267,(R Z4730 u127 127),Z267,Z267⟩,⟨Z1222,(R Z5235 u100 100),Z1222,Z1222⟩,⟨(R u62 Z2358 62),(R (R Z5803 u107 107) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3675,(R Z7565 u47 47),Z3675,Z3675⟩⟩,⟨⟨(R u106 Z484 106),(R Z4852 u76 76),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1579 u29 29),(R (R Z5351 u90 90) u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2662 u116 116),(R Z6743 u4 4),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3915,(R Z7837 u47 47),Z3915,Z3915⟩⟩,⟨⟨(R u71 Z751 71),(R Z4990 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1826 52),(R Z5479 u107 107),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u57 Z2938 57),(R Z6859 u4 4),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4248⟩,⟨⟨(R u52 Z974 52),(R (R Z5115 u84 84) u100 100),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u56 Z2042 56),(R (R Z5659 u100 100) u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7134 u28 28) u47 47),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4623,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),(R Z5142 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 Z2166 106),(R (R Z5692 u100 100) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3445,Z7267,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4766 u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R Z5264 u117 117),Z1341,Z1341⟩,⟨Z2486,(R Z5833 u117 117),Z2486,Z2486⟩,⟨Z3776,Z7677,Z3776,Z3776⟩⟩,⟨⟨Z626,(R (R Z4890 u76 76) u117 117),Z626,Z626⟩,⟨Z1646,(R (R Z5388 u90 90) u107 107),Z1646,Z1646⟩,⟨(R u52 Z2686 52),(R (R Z6783 u4 4) u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,(R Z4051 u84 84)⟩,⟨⟨(R Z810 u76 76),(R Z5032 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1926,(R Z5587 u100 100),Z1926,Z1926⟩,⟨Z3018,Z6918,Z3018,Z3018⟩,Z4327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4650,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,(R Z5173 u84 84),Z1126,Z1126⟩,⟨Z2249,Z5725,Z2249,Z2249⟩,⟨Z3531,Z7439,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4793 u76 76) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,Z5292,Z1393,Z1393⟩,⟨(R u57 Z2518 57),(R Z5862 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3833,(R Z7737 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4920 u84 84) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1695 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2789 62),(R Z6806 u4 4),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4130 u84 84)⟩,⟨⟨Z864,(R Z5062 u84 84),Z864,Z864⟩,⟨Z1957,(R Z5618 u107 107),Z1957,Z1957⟩,⟨(R (R Z3094 u28 28) u64 64),Z6986,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4695 u117 117),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1171 71),(R Z5202 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2320,(R (R Z5749 u117 117) u127 127),Z2320,Z2320⟩,⟨Z3614,Z7515,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4834 u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5319 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2611 u122 122),(R Z6715 u4 4),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3875,(R Z7765 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u7 Z713 7),(R Z4954 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1758 106),(R Z5452 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6835 u4 4),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z926,(R (R Z5083 u84 84) u90 90),Z926,Z926⟩,⟨(R u71 Z2010 71),Z5638,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3201 126),(R Z7043 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨Z288,(R (R Z4739 u76 76) u100 100),Z288,Z288⟩,⟨(R Z1232 u120 120),Z5241,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2429,(R (R Z5810 u107 107) u127 127),Z2429,Z2429⟩,⟨Z3719,Z7581,Z3719,Z3719⟩⟩,⟨⟨Z503,(R (R Z4868 u76 76) u107 107),Z503,Z503⟩,⟨(R u93 Z1590 93),(R (R Z5356 u90 90) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z6750 u4 4),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z774,(R Z4995 u100 100),Z774,Z774⟩,⟨(R u52 Z1835 52),Z5483,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u57 Z2942 57),(R Z6865 u4 4),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R Z1044 u29 29),(R Z5121 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2071,(R (R Z5673 u100 100) u107 107),Z2071,Z2071⟩,⟨Z3326,(R Z7167 u47 47),Z3326,Z3326⟩,(R Z4539 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4595 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1060 93),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5679 u100 100) u107 107) u127 127),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3341,(R Z7205 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z293,(R (R Z4747 u76 76) u117 117),Z293,Z293⟩,⟨(R Z1256 u29 29),(R (R Z5249 u100 100) u107 107),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R Z2451 u127 127),Z5818,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3737,(R Z7593 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4875 u76 76) u107 107) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5362 u90 90) u100 100) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2674 52),(R Z6757 u4 4),(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z4019 u76 76)⟩,⟨⟨Z788,(R (R Z5001 u100 100) u127 127),Z788,Z788⟩,⟨Z1894,Z5489,Z1894,Z1894⟩,⟨(R u57 Z2948 57),(R (R Z6875 u4 4) u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4630,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R (R Z5158 u84 84) u107 107),Z1105,Z1105⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5700 u100 100),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3455,(R Z7284 u47 47),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4775 u76 76) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),(R Z5279 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2497,Z5841,Z2497,Z2497⟩,⟨Z3803,(R Z7693 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4903 u76 76) u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1653,(R Z5395 u90 90),Z1653,Z1653⟩,⟨Z2741,(R (R Z6790 u4 4) u47 47),Z2741,Z2741⟩,Z4091⟩,⟨⟨(R u1 Z827 1),Z5040,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1939,(R Z5593 u100 100),Z1939,Z1939⟩,⟨(R u57 Z3029 57),(R Z6929 u47 47),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4351⟩⟩,⟨⟨⟨Z88,(R Z4658 u117 117),Z88,Z88⟩,⟨(R u7 Z1137 7),(R Z5181 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2260,(R Z5731 u127 127),Z2260,Z2260⟩,⟨Z3563,(R (R Z7450 u28 28) u47 47),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4801 u76 76) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5299 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),(R Z6001 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3854,(R (R Z7745 u28 28) u47 47),Z3854,Z3854⟩⟩,⟨⟨Z679,Z4930,Z679,Z679⟩,⟨(R u65 Z1704 65),Z5436,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2818 126),(R Z6813 u4 4),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z882,(R Z5068 u84 84),Z882,Z882⟩,⟨Z1969,Z5625,Z1969,Z1969⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6997 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,Z4452⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4706 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,(R Z5213 u107 107),Z1193,Z1193⟩,⟨Z2339,(R Z5794 u107 107),Z2339,Z2339⟩,⟨Z3619,(R Z7526 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z443,(R (R Z4842 u76 76) u100 100),Z443,Z443⟩,⟨(R u126 Z1542 126),(R (R Z5326 u90 90) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 Z2623 52),(R Z6731 u4 4),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3880,Z7822,Z3880,Z3880⟩⟩,⟨⟨(R u71 Z739 71),(R Z4982 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5460 u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u56 (R u52 Z2885 52) 56),(R (R Z6843 u4 4) u28 28),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,Z4223⟩,⟨⟨Z961,(R Z5091 u84 84),Z961,Z961⟩,⟨(R u71 Z2019 71),(R (R Z5649 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3233 u64 64),Z7068,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4499 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4607 u107 107) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,(R (R Z5133 u84 84) u100 100),Z1079,Z1079⟩,⟨(R u57 Z2102 57),(R (R Z5683 u100 100) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3388,Z7233,Z3388,Z3388⟩⟩,⟨⟨Z297,(R (R Z4755 u76 76) u84 84),Z297,Z297⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5253 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2469,Z5823,Z2469,Z2469⟩,⟨Z3756,Z7613,Z3756,Z3756⟩⟩,⟨⟨Z559,(R (R Z4879 u76 76) u117 117),Z559,Z559⟩,⟨Z1634,(R (R Z5369 u90 90) u117 117),Z1634,Z1634⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z6763 u4 4),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,(R Z4030 u76 76)⟩,⟨⟨Z800,(R Z5008 u117 117),Z800,Z800⟩,⟨Z1919,(R Z5495 u117 117),Z1919,Z1919⟩,⟨(R u121 Z2961 121),Z6887,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1112,Z1112⟩,⟨Z2204,(R (R Z5707 u100 100) u127 127),Z2204,Z2204⟩,⟨Z3501,(R Z7297 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4780 u76 76) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1377,(R (R Z5284 u107 107) u127 127),Z1377,Z1377⟩,⟨(R Z2501 u110 110),(R Z5846 u127 127),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3809,Z7717,Z3809,Z3809⟩⟩,⟨⟨Z653,(R Z4908 u84 84),Z653,Z653⟩,⟨Z1657,(R Z5401 u90 90),Z1657,Z1657⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6795 u4 4),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z4104⟩,⟨⟨(R u65 Z847 65),(R Z5052 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1948,(R Z5599 u107 107),Z1948,Z1948⟩,⟨(R u57 Z3033 57),Z6940,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4672 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5736,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3569,(R Z7471 u47 47),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4812 u76 76) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1485 93),Z5305,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u52 Z2576 52),Z6083,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3861,(R Z7754 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z689,(R Z4937 u90 90),Z689,Z689⟩,⟨(R Z1734 u42 42),(R Z5443 u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u56 Z2827 56),(R Z6818 u4 4),(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R Z4170 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5075 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1975 u110 110),Z5630,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7022,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1202 56),(R Z5218 u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5798 u107 107) u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3665,Z7551,Z3665,Z3665⟩⟩,⟨⟨Z457,(R (R Z4847 u76 76) u100 100),Z457,Z457⟩,⟨Z1562,(R Z5346 u90 90),Z1562,Z1562⟩,⟨Z2659,(R Z6735 u4 4),Z2659,Z2659⟩,⟨Z3884,Z7829,Z3884,Z3884⟩⟩,⟨⟨(R u71 Z746 71),Z4986,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u52 Z1821 52),(R Z5474 u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6855 u4 4),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z968 u84 84),(R Z5097 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2024,(R Z5656 u100 100),Z2024,Z2024⟩,⟨(R u126 Z3302 126),Z7088,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4519 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4619 u107 107) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1092,(R (R Z5139 u84 84) u107 107),Z1092,Z1092⟩,⟨(R u121 Z2126 121),(R Z5688 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3437,(R Z7251 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4761 u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5260,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5828 u117 117),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3762,(R Z7646 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4885 u76 76) u117 117),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1642,(R (R Z5383 u90 90) u107 107),Z1642,Z1642⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z6779 u4 4),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R Z807 u76 76),(R Z5027 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1923 u117 117),(R Z5504 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6907 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4646 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1123,(R Z5170 u84 84),Z1123,Z1123⟩,⟨Z2242,(R (R Z5721 u107 107) u117 117),Z2242,Z2242⟩,⟨Z3527,Z7407,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4788 u76 76) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R Z5288 u117 117),Z1390,Z1390⟩,⟨(R Z2506 u110 110),Z5855,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3829,(R Z7731 u47 47),Z3829,Z3829⟩⟩,⟨⟨Z665,(R Z4915 u84 84),Z665,Z665⟩,⟨(R u65 Z1689 65),(R (R Z5407 u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6802 u4 4),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5058 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1953,Z5606,Z1953,Z1953⟩,⟨(R u121 Z3059 121),Z6964,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4680 u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1165 71),(R Z5195 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2316 u47 47),(R Z5743 u117 117),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3579,(R Z7491 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z422 65),(R Z4831 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5312 u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6677 u47 47),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3868,(R (R Z7760 u28 28) u47 47),Z3868,Z3868⟩⟩,⟨⟨(R Z702 u110 110),(R Z4946 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u106 Z1746 106),(R Z5448 u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6831 u4 4),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4182 u84 84)⟩,⟨⟨(R Z915 u90 90),(R (R Z5080 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1993 7),(R Z5634 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3181 62),(R Z7031 u47 47),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨Z268,(R Z4731 u127 127),Z268,Z268⟩,⟨(R Z1229 u84 84),(R Z5238 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2362 62),(R Z5805 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3677,Z7571,Z3677,Z3677⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4853 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1580 93),(R (R Z5352 u90 90) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2663 u116 116),(R Z6744 u4 4),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7843 u47 47),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨Z758,(R Z4991 u100 100),Z758,Z758⟩,⟨Z1829,(R (R Z5480 u107 107) u127 127),Z1829,Z1829⟩,⟨(R u57 Z2939 57),(R (R Z6860 u4 4) u47 47),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u52 Z977 52),(R (R Z5118 u84 84) u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u56 Z2044 56),(R Z5661 u100 100),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3319,Z7147,Z3319,Z3319⟩,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4624,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u30 30),(R Z5143 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 Z2171 106),(R (R Z5694 u100 100) u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3447,Z7274,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4767 u76 76) u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1353,Z5266,Z1353,Z1353⟩,⟨Z2487,(R (R Z5834 u117 117) u127 127),Z2487,Z2487⟩,⟨Z3778,(R Z7679 u47 47),Z3778,Z3778⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4893 u76 76) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1649,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1649,Z1649⟩,⟨Z2731,(R Z6785 u4 4),Z2731,Z2731⟩,Z4055⟩,⟨⟨Z811,Z5034,Z811,Z811⟩,⟨Z1928,(R (R Z5589 u100 100) u107 107),Z1928,Z1928⟩,⟨(R u57 Z3019 57),Z6920,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R (R Z5174 u84 84) u117 117),Z1127,Z1127⟩,⟨Z2250,Z5726,Z2250,Z2250⟩,⟨Z3533,Z7440,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4794 u76 76) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1427,Z5293,Z1427,Z1427⟩,⟨(R u57 Z2524 57),(R Z5864 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3835,(R (R Z7738 u28 28) u47 47),Z3835,Z3835⟩⟩,⟨⟨(R Z675 u30 30),(R Z4921 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1698 65),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2790 62),(R Z6807 u4 4),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4139 u84 84)⟩,⟨⟨Z871,(R (R Z5064 u84 84) u107 107),Z871,Z871⟩,⟨Z1960,(R Z5619 u107 107),Z1960,Z1960⟩,⟨Z3103,Z6991,Z3103,Z3103⟩,Z4439⟩⟩,⟨⟨⟨Z194,(R Z4696 u117 117),Z194,Z194⟩,⟨(R u71 Z1172 71),(R (R Z5204 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2321 u47 47),(R Z5752 u127 127),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3615,Z7518,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4837 u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5320 u90 90),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6716 u4 4),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3876,(R (R Z7767 u28 28) u47 47),Z3876,Z3876⟩⟩,⟨⟨(R u7 Z716 7),Z4958,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u100 100),(R (R Z5453 u100 100) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6836 u4 4) u47 47),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4191 u90 90)⟩,⟨⟨Z938,(R (R (R Z5084 u84 84) u90 90) u117 117),Z938,Z938⟩,⟨(R u71 Z2012 71),(R Z5639 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),Z7049,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨Z289,(R (R Z4742 u76 76) u107 107),Z289,Z289⟩,⟨(R (R Z1233 u84 84) u120 120),Z5242,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2431,(R (R Z5812 u107 107) u117 117),Z2431,Z2431⟩,⟨Z3722,(R Z7588 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4869 u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1591 93),(R (R Z5357 u90 90) u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u52 Z2669 52),(R Z6751 u4 4),(R u52 Z2669 52),(R u52 Z2669 52)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨Z777,(R Z4996 u100 100),Z777,Z777⟩,⟨Z1871,(R Z5484 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2944 57),(R (R Z6866 u4 4) u47 47),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4268 u90 90) u100 100)⟩,⟨⟨Z1046,(R Z5122 u84 84),Z1046,Z1046⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5674 u100 100) u107 107),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3333,Z7176,Z3333,Z3333⟩,Z4547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29152 ok29152)
