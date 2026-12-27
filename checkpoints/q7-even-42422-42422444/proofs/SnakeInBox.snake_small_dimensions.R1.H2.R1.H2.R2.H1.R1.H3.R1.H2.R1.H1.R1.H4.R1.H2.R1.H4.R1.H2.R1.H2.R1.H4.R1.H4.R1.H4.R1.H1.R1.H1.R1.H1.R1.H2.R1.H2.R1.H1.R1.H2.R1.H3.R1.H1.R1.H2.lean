import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s39372 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 7969786163542802956324) (lf 90117)) (node (lf 53330676293661) (lf 136351925076026) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 8043618185729653817398) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143297191) (lf 6125039685380314759180) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9664798852) (lf 14630871130) (lf 114362498351174) (lf 9664798852)) (node (lf 57727649128457) (lf 7822239228152575868956) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698520779) (lf 1008908579568877626) (lf 14698520779) (lf 14698520779)) (node (lf 2023543) (lf 8191029990041315360788) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 116553870114827) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 981886979388424232) (lf 16040452263) (lf 16040452263)) (node (lf 14832836821) (lf 101166210785318) (lf 14832836821) (lf 14832836821)) (node (lf 3326217) (lf 1071971070456479764) (lf 3326217) (lf 3326217))) (node (node (lf 120407194820755) (lf 100066027552796) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184567) (lf 8043735273822407524396) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 7305658325498614562824) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 828753601236353050) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138823) (lf 3506553) (lf 909828290939273254) (lf 1138823)) (node (lf 1008911880453062800) (lf 1032264) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933595480224) (lf 1116992771199664182) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121032745) (lf 7305658327697637818380) (lf 8121032745) (lf 8121032745))) (node (node (lf 86321394720901) (lf 837755296490422283) (lf 972891881472720958) (lf 86321394720901)) (node (lf 6862972516324592599178) (lf 8265006121918684200988) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432077) (lf 9150566950839874437184) (lf 14027432077) (lf 14027432077)) (node (lf 1693419988264583256) (lf 7010483405318030360596) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10134659219) (lf 864793387331960843) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 1008918473160097832) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966907031) (lf 5903588682303826657288) (lf 14966907031) (lf 14966907031)) (node (lf 3162391) (lf 7010483406417541988374) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305586188) (lf 589864) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 103916399583387) (lf 1008906378532012084) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070927) (lf 7305766411889671651336) (lf 14967070927) (lf 14967070927)) (node (lf 3244351) (lf 972891879056801818) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 828759099868315690) (lf 2483134469)) (node (lf 29140078370853) (lf 126458870415456) (lf 29140078370853) (lf 29140078370853)) (node (lf 1745101) (lf 9150593966940080570422) (lf 1745101) (lf 1745101)) (node (lf 8523735087) (lf 7453277316283856453644) (lf 8523735087) (lf 8523735087))) (node (node (lf 647185) (lf 100059182333963) (lf 647185) (lf 647185)) (node (lf 103915728511147) (lf 1008892086894460956) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 8265096220299510841420) (lf 14966972619) (lf 14966972619)) (node (lf 2105565) (lf 936839991890591764) (lf 2105565) (lf 2105565))) (node (node (lf 10182836931262867980292) (lf 105561572507659) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 837769598262853778) (lf 1035922479140732972) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885013) (lf 7969660047360073564168) (lf 16711885013) (lf 16711885013)) (node (lf 3522845) (lf 7969786155846221561878) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939732) (lf 123156845821996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 1008911876090232884) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 6493920523659648335884) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342663) (lf 936845490254118944) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 12483354682) (lf 7305766433879904206896) (lf 581639)) (node (lf 100617059360931) (lf 774704902646890524) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745223) (lf 102263037689914) (lf 57730333745223) (lf 57730333745223)) (node (lf 958515) (lf 7969903243938975268876) (lf 958515) (lf 958515))) (node (node (lf 1695883) (lf 819749693805658123) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 116553870114856) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 1008926171754922074) (lf 1745107) (lf 1745107)) (node (lf 3227907) (lf 999900282278887444) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488019) (lf 1117009264881107028) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 864785691287486508) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 7305604282303086018568) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 999913476552638486) (lf 3162411) (lf 3162411))) (node (node (lf 10805829783) (lf 105565330604086) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309487) (lf 1008922871206674484) (lf 105015911309487) (lf 105015911309487)) (node (lf 1908901) (lf 7453160222693544607756) (lf 1908901) (lf 1908901)) (node (lf 3277145) (lf 8560199065293870940192) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 1044936279626416164) (lf 155659)) (node (lf 10625756967207516225552) (lf 116561118134336) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197744817) (lf 837769594705231926) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071984270166769830) (lf 7010483400919983849484) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 352267) (lf 15435874315) (lf 114362766786634) (lf 352267)) (node (lf 90067113590792198824411146) (lf 819740902544556060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1008911876090298432) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 6493947549655459119124) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715081) (lf 136347495333899) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622121) (lf 954868679756480552) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564352199) (lf 114361021456432) (lf 14564352199) (lf 14564352199)) (node (lf 3260685) (lf 8560289130689348747284) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 112160655638556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16644513974) (lf 8265123224305089069100) (lf 16644513974) (lf 16644513974)) (node (lf 69825498701915) (lf 828759097586614280) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 828759098794573850) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1044936279760633894) (lf 1204363)) (node (lf 2886000675) (lf 126457528238156) (lf 2886000675) (lf 2886000675)) (node (lf 5570617411) (lf 8265060179407863906358) (lf 5570617411) (lf 5570617411)) (node (lf 16644907238) (lf 8560036924712169029644) (lf 16644907238) (lf 16644907238))) (node (node (lf 95118293049477) (lf 954848891969896476) (lf 972891882009591878) (lf 95118293049477)) (node (lf 59926672416811) (lf 1008892084880998428) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 9150620994035402981440) (lf 1695823) (lf 1695823)) (node (lf 141303956185273) (lf 8191075026037589147668) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403111059) (lf 954865381221548043) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1035944469373550632) (lf 1466419) (lf 1466419)) (node (lf 999917878626533526) (lf 7969624018563054534664) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3293463) (lf 8560009908611962896406) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682651) (lf 15033172008) (lf 121506840682651) (lf 121506840682651)) (node (lf 855787295844221098) (lf 864793387331960884) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690018337) (lf 8191246156226359771144) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375425) (lf 8781623041275036631066) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 10470088732) (lf 114361558712362) (lf 11074084997)) (node (lf 11611185285) (lf 15436071014) (lf 11611185285) (lf 11611185285)) (node (lf 116561924341892) (lf 864793387868880954) (lf 116561924341892) (lf 116561924341892)) (node (lf 131407076245678) (lf 114361558466572) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647179) (lf 9328721960) (lf 647179) (lf 647179)) (node (lf 103915460059277) (lf 837764092583575592) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845519) (lf 8486484170782192386124) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 6494019607249497178132) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85771907383428) (lf 8456306699) (lf 85771907383428) (lf 85771907383428)) (node (lf 1387172460461588500) (lf 819749695013699628) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 5903633718300100444168) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 114361558548502) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 12214255668) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 112155286896692) (lf 69823350956079) (lf 69823350956079)) (node (lf 141302345441489) (lf 7453151215494289850380) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162443) (lf 891813892027105312) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1630343) (lf 12886007872) (lf 8191246178216592326704) (lf 1630343)) (node (lf 1035923583015338118) (lf 774704906270769180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477237858288345158) (lf 8486421110491804434490) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 1007699) (lf 972891878117277708) (lf 1007699) (lf 1007699))) (node (node (lf 1433759) (lf 918828887084204043) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 837769590141796392) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 666609718516678668) (lf 1794259) (lf 1794259)) (node (lf 3350935) (lf 936853186030321684) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1117012562409111563) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 9150449846254446313516) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253867162) (lf 7305631303900850290696) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309867) (lf 8781623039076013375510) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 119858981978166) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299327646) (lf 1035947767908483124) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029942616103) (lf 6051225687487578062860) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 8560262115688654241824) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 8191327236412815376420) (lf 548883)) (node (lf 106113677893777) (lf 136352327729216) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557105825) (lf 8043645207327418089526) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908841) (lf 7969714092754625363980) (lf 1908841) (lf 1908841))) (node (node (lf 1400971) (lf 16644137080) (lf 122059750834270) (lf 1400971)) (node (lf 102816082665643) (lf 8043618171436002656284) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495254455082893324) (lf 9150503900445091135552) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2040055) (lf 936833394820726804) (lf 2040055) (lf 2040055))) (node (node (lf 14027071633) (lf 100064618414134) (lf 14027071633) (lf 14027071633)) (node (lf 3288702993) (lf 112155286896680) (lf 3288702993) (lf 3288702993)) (node (lf 14967054487) (lf 13960151163) (lf 14967054487) (lf 14967054487)) (node (lf 3260687) (lf 7305604289999667413014) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 1008900882987483180) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 7969786148149640167432) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522871) (lf 855785094605422618) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3473789) (lf 7969885243834116915238) (lf 1597587)) (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (node (lf 1663171) (lf 8265096208204882935862) (lf 1663171) (lf 1663171)) (node (lf 15973564586) (lf 7305676342096147333132) (lf 15973564586) (lf 15973564586))) (node (node (lf 6346382602072256233604) (lf 1008892084880637963) (lf 8560289158177139441734) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 9150503880653881835548) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 112158642372680) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315186360) (lf 6493992585651732906004) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 105562176553024) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 119855223881768) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568218308758) (lf 6051198663690790535176) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244315) (lf 8191093041535610290198) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 11543150636) (lf 121506572230797) (lf 121506572230797)) (node (lf 855786745484361882) (lf 981886979388424244) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556769312) (lf 1071971069651173384) (lf 193520556769312) (lf 193520556769312)) (node (lf 3506497) (lf 828753601639006240) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155205) (lf 327691) (lf 8781623050071129653290) (lf 1155205)) (node (lf 30239321546787) (lf 837755296490520604) (lf 30239321546787) (lf 30239321546787)) (node (lf 12027628456416746422278) (lf 8265006138411358617658) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315726385) (lf 7969849200743446724620) (lf 7315726385) (lf 7315726385))) (node (node (lf 81605370723245044590002182) (lf 123154362794024) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123812) (lf 981879282806915112) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1008921229322190992) (lf 9150566961834990714964) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 14093884496544365527102) (lf 7453277320681902964756) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 954848892909928580) (lf 1117004866834595916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 8264961094718503436332) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 828744803935240200) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162407) (lf 7305766419586253045782) (lf 3162407) (lf 3162407))) (node (node (lf 6375612447) (lf 13690830900) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 8456306740) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9445746397716005191888) (lf 8559955859918876213260) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391821) (lf 999900283084193824) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205138888510980100) (lf 1138760) (lf 8191327243009885143088) (lf 9740205138888510980100)) (node (lf 26940786663461) (lf 918820090991247388) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 8486457139288823463994) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395718072385586) (lf 8781695091172493295628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 1116987273641295883) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 954863182198259752) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 792714906532446228) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 936857584076898324) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 1117015860944044043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 1116987273641525292) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305051) (lf 6493992579054663139336) (lf 15101305051) (lf 15101305051)) (node (lf 3457325) (lf 6493974574551758274586) (lf 3457325) (lf 3457325))) (node (node (lf 14966841503) (lf 12214845494) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 1117015860944044084) (lf 1581121) (lf 1581121)) (node (lf 135805726957799) (lf 7010456379322219577356) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342687) (lf 936839992964333604) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 936845490656772134) (lf 1138821)) (node (lf 1008894837821505680) (lf 14630469704) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 141300197630113) (lf 864791192469504054) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500755017) (lf 936838891842076684) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 80999653353768227677749252) (lf 774704900767711243) (lf 1071975470918910040) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 864776895194464284) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 8486457142587358347328) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023607) (lf 6051252713483388846100) (lf 2023607) (lf 2023607))) (node (node (lf 1543675923) (lf 1008906378532012043) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 136347495497768) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005383) (lf 127557308473448) (lf 14967005383) (lf 14967005383)) (node (lf 3178773) (lf 6051252714582900473878) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 426024) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104749883086422042) (lf 100060390408244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321435) (lf 114361558433800) (lf 15101321435) (lf 15101321435)) (node (lf 3473723) (lf 7969849208440028119066) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3383707) (lf 1044949473900167206) (lf 872488965)) (node (lf 12013854883) (lf 123159932829786) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 8265123229802647207990) (lf 14161633475) (lf 14161633475)) (node (lf 892973) (lf 8191120057635816423436) (lf 892973) (lf 892973))) (node (node (lf 7527046286980775231620) (lf 94560953106443) (lf 999917878491463768) (lf 7527046286980775231620)) (node (lf 11068532859376786292748) (lf 8265123215508996046876) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448519) (lf 119855223881800) (lf 14027448519) (lf 14027448519)) (node (lf 1007707) (lf 6494001592850987663380) (lf 1007707) (lf 1007707))) (node (node (lf 46732801122323) (lf 981890277923356683) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388643) (lf 918828887084269612) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 7010429355525432049672) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391773) (lf 7969741119849947774998) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 11543314476) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559213) (lf 105557948629044) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490649) (lf 5903624713299868942348) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211591) (lf 8560036935707285307424) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 425991) (lf 114361558761520) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 981870486713860124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736546106338197510) (lf 918836583665827898) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 202317522337840) (lf 8191246158425383026700) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1433745) (lf 136347495235595) (lf 1433745) (lf 1433745)) (node (lf 846773498580074636) (lf 102258474123304) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123159329734800) (lf 1008922873220038740) (lf 123159329734800) (lf 123159329734800)) (node (lf 141303889002688) (lf 855785094202769428) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1252017190627065862) (lf 981901273039798283) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11437512784544503578662) (lf 7822257251347178405932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350219) (lf 7969669054559328321544) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 8191246163922941165590) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 15435874356) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 1035940071326974004) (lf 106115691405487) (lf 106115691405487)) (node (lf 9445746397715736690848) (lf 6272568601973985820684) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3391829) (lf 936857584882204704) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79174032212100) (lf 14228217940) (lf 909831590682116158) (lf 79174032212100)) (node (lf 57727112241161) (lf 85770363109404) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 8486484160886587736122) (lf 120410416455883) (lf 120410416455883)) (node (lf 16510501042) (lf 6493929535256949604372) (lf 16510501042) (lf 16510501042))) (node (node (lf 2214731785) (lf 102258474123275) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 864793387331960872) (lf 11745452199) (lf 11745452199)) (node (lf 1531287650685304852) (lf 972862189759823898) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3211529) (lf 8560199058696801173524) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 136347898544139) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 8265060173910305767468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 936838891573641224) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 7969714100451206758426) (lf 3211569) (lf 3211569))) (node (node (lf 53328528793629) (lf 116560715481146) (lf 53328528793629) (lf 53328528793629)) (node (lf 175926222913568) (lf 7084387493895012302902) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805324288167) (lf 7969687071156861091852) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473761) (lf 7969759141945038684196) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 855785095276511268) (lf 155653)) (node (lf 53330676293649) (lf 12483280954) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389089) (lf 8264979114614571089974) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805189808295) (lf 6272613637970259607564) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 15033491552) (lf 972886383511928902) (lf 1138699)) (node (lf 10920940892388331929636) (lf 8043600157037493141532) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14698537163) (lf 1035930177333149754) (lf 14698537163) (lf 14698537163)) (node (lf 8523817079) (lf 8559964871516177481748) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 119852807651339) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1008908577555300392) (lf 16040583343) (lf 16040583343)) (node (lf 14564368533) (lf 101166210834470) (lf 14564368533) (lf 14564368533)) (node (lf 3178765) (lf 8191327227616722354196) (lf 3178765) (lf 3178765))) (node (node (lf 120409073901723) (lf 102265050841116) (lf 120409073901723) (lf 120409073901723)) (node (lf 12886417590) (lf 8265096202707324796972) (lf 12886417590) (lf 12886417590)) (node (lf 14832738461) (lf 936839991085285384) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 7453232287984164061210) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3539321) (lf 114361558679590) (lf 1204359)) (node (lf 1335331) (lf 116561923440716) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 100064014434358) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047028777) (lf 7453232280287582666764) (lf 7047028777) (lf 7047028777))) (node (node (lf 95118293082253) (lf 864776894657298443) (lf 8560262132181328658494) (lf 95118293082253)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 981890280339488832) (lf 121510062301325) (lf 121510062301325)) (node (lf 1693419988130267224) (lf 7305631310497920057364) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10403094675) (lf 102263641669690) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1117004865827602472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577716375) (lf 6272523563778688778248) (lf 16577716375) (lf 16577716375)) (node (lf 3211543) (lf 7305631311597431685142) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397525) (lf 13690830888) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 1035927976698888244) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070879) (lf 7969849198544423469064) (lf 14967070879) (lf 14967070879)) (node (lf 3277119) (lf 1044949473094860826) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 1105931) (lf 7305703380186586021930) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 136354475212896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295867525) (lf 1008906380545622070) (lf 14295867525) (lf 14295867525)) (node (lf 69826438291535) (lf 7969786150348663422988) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 90119) (lf 102258474024971) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 1035913684658733084) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 8486457149184428113996) (lf 16040714443) (lf 16040714443)) (node (lf 2105533) (lf 7969741118750436147220) (lf 2105533) (lf 2105533))) (node (node (lf 10182981046450943836164) (lf 119852807815179) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703204) (lf 94566456131628) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711950553) (lf 8191020976244990836744) (lf 16711950553) (lf 16711950553)) (node (lf 3178785) (lf 8191147084731138834454) (lf 3178785) (lf 3178785))) (node (node (lf 8117414157133615939724) (lf 126455380754476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356244535) (lf 1035933474257109044) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890961617) (lf 828743704692031500) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408201) (lf 7969786161343779700768) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122439) (lf 12482723851) (lf 8560145030894435418160) (lf 1122439)) (node (lf 127005875298467) (lf 7527046286976412385308) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 7822338323837052616762) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007735) (lf 8191264172823892541452) (lf 1007735) (lf 1007735))) (node (node (lf 1302663) (lf 837764092583575563) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 119852807651368) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 1117012562812010586) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 1044936278552674324) (lf 3252619) (lf 3252619))) (node (node (lf 12282159251) (lf 1117009263874179083) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 7527136367765052981292) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 7453178234893030866952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 1044949472826425366) (lf 3195179) (lf 3195179))) (node (node (lf 12819112095) (lf 12214403126) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 1035944469373550644) (lf 105015911309471) (lf 105015911309471)) (node (lf 1900708) (lf 936831195260567564) (lf 1900708) (lf 1900708)) (node (lf 3359067) (lf 972891879459455008) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 7305766427282834440228) (lf 286731)) (node (lf 106113677910173) (lf 119859653066816) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 864791188845625398) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108013067185733798) (lf 7305631306099873546252) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 614411) (lf 15436177510) (lf 972888582535184458) (lf 614411)) (node (lf 10994466657705893576714) (lf 7084387479601361141788) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551710733) (lf 1116998268757803072) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523800631) (lf 828747003763834900) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456905) (lf 8456142859) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 981890277923356712) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564352151) (lf 972874284790382640) (lf 14564352151) (lf 14564352151)) (node (lf 3162383) (lf 8781695095570539806740) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539944263818) (lf 116558702215196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136352328261814) (lf 8486484153190006341676) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701903) (lf 7010555456314998652936) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359031) (lf 7305703371390492999706) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1071957877524906022) (lf 1335435)) (node (lf 3422871587) (lf 136353133035596) (lf 3422871587) (lf 3422871587)) (node (lf 6644359235) (lf 9150503894947532996662) (lf 6644359235) (lf 6644359235)) (node (lf 16040681643) (lf 8781397853597086302220) (lf 16040681643) (lf 16040681643))) (node (node (lf 112710479093893) (lf 954848888546885643) (lf 1044949476047650886) (lf 112710479093893)) (node (lf 24741897609229) (lf 85770363273244) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1035933475868033088) (lf 5302214727) (lf 5302214727)) (node (lf 141303956054201) (lf 8560009907512451268628) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013723795) (lf 981886979388424203) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 116556688949288) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621060246) (lf 5534689829625983565832) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3326231) (lf 7305649325995941199894) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 15435874344) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221082) (lf 102259413696564) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 193520556818520) (lf 7969903241739952013320) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408193) (lf 6125057710773940551712) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122437) (lf 10469212171) (lf 1044936280029069354) (lf 1122437)) (node (lf 94569074278532) (lf 16644030584) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 7527136375461634375738) (lf 1630279) (lf 1630279)) (node (lf 7449976937) (lf 972878683977744396) (lf 7449976937) (lf 7449976937))) (node (node (lf 385055) (lf 112155286634507) (lf 385055) (lf 385055)) (node (lf 103915728511141) (lf 94562832187432) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573325) (lf 9150566957436944203852) (lf 123709085573325) (lf 123709085573325)) (node (lf 14093884496544902529118) (lf 828759098391920660) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 954848892909928580) (lf 954875276826345483) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 7527091331768779194412) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 6051207670890045292552) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195173) (lf 972878684648833046) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 12482723892) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148527) (lf 116553870278708) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709622460577) (lf 936830095748923404) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195211) (lf 909828290536620064) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 12885426187) (lf 8560181059691454447664) (lf 1122313)) (node (lf 1035927981061849222) (lf 819740897712701468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1477237858288345096) (lf 918836587021303866) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 1007667) (lf 1044949472155336716) (lf 1007667) (lf 1007667))) (node (node (lf 1695903) (lf 954857684640038923) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 864791188308672552) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 666609718919331852) (lf 1728707) (lf 1728707)) (node (lf 3416479) (lf 7969849205141493235732) (lf 3416479) (lf 3416479))) (node (node (lf 50031738724379) (lf 1117012563684425818) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 864785694911365164) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253801626) (lf 936836692550352904) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375405) (lf 8560289131788860375062) (lf 3375405) (lf 3375405))) (node (node (lf 14966579355) (lf 123157516910646) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299262110) (lf 1117012562409111604) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273252903) (lf 6125012663782550487052) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 8560289137286418513952) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 828755801064947750) (lf 548899)) (node (lf 123705863938193) (lf 12885934144) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 8265006136212335362102) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032807) (lf 6272631652368769122316) (lf 8121032807) (lf 8121032807))) (node (node (lf 1663115) (lf 1106046) (lf 127557308973160) (lf 1663115)) (node (lf 11745468587) (lf 8264979100320919928860) (lf 11745468587) (lf 11745468587)) (node (lf 182526178598924) (lf 918839885556187200) (lf 182526178598924) (lf 182526178598924)) (node (lf 16712130743) (lf 7969687075554907602964) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027202705) (lf 918834384642424843) (lf 14027202705) (lf 14027202705)) (node (lf 4362477609) (lf 116553870278696) (lf 4362477609) (lf 4362477609)) (node (lf 16577667271) (lf 118759604838488) (lf 16577667271) (lf 16577667271)) (node (lf 3293455) (lf 936833394954944534) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104751532957909034) (lf 1035922480751755308) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913153249393756454942) (lf 855785093397463048) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359035) (lf 909828290133966874) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3506557) (lf 8191246172719034187814) (lf 1597603)) (node (lf 11476967587) (lf 126458065109076) (lf 11476967587) (lf 11476967587)) (node (lf 1728707) (lf 8486457137089800208438) (lf 1728707) (lf 1728707)) (node (lf 1654954) (lf 7453250294686092181516) (lf 1654954) (lf 1654954))) (node (node (lf 7526974222789667537028) (lf 1116978477548142603) (lf 1044949476316086346) (lf 7526974222789667537028)) (node (lf 11068262641749675245580) (lf 918820094346887196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 981901273039798344) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315055288) (lf 7010501419716539875348) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7748434236364146507923) (lf 918839882200645643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 123153758814248) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 6124985639985762959368) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 828753600967917590) (lf 3277083) (lf 3277083))) (node (node (lf 88521223348365) (lf 100067101294636) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559227) (lf 1008908577555300404) (lf 12953559227) (lf 12953559227)) (node (lf 123710025212113) (lf 8560262102494514708488) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522881) (lf 7305658338692754096160) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 1138728) (lf 855785096081817648) (lf 11074183301)) (node (lf 30239724216359) (lf 85766739132444) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 8486367067296275890234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 202317522370664) (lf 7453376395475658784780) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1187979) (lf 123151745089547) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 1116987273641295912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791199888) (lf 981901275455766612) (lf 114912791199888) (lf 114912791199888)) (node (lf 17249018081) (lf 936845489448812564) (lf 17249018081) (lf 17249018081))) (node (node (lf 116558702747780) (lf 1117004865827602443) (lf 116558702747780) (lf 116558702747780)) (node (lf 65425170161703) (lf 819749698637578284) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696389844702937114) (lf 7305586267904576503816) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211559) (lf 8191210135125922136086) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 14227767348) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 954875276826345524) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8302034753247350751392) (lf 8781316788803793485836) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457357) (lf 1044936279357980704) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605864921497911300) (lf 13691314252) (lf 8560262124484747264048) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 954848888547082268) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175202411205714526218) (lf 9150539925943575281722) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 1116987274916986924) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 981884780365135912) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 101165002874900) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 8191246162823429537812) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 123153758814219) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 94566456295468) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 828752500516749320) (lf 14832853205) (lf 14832853205)) (node (lf 3506477) (lf 828750302701420570) (lf 3506477) (lf 3506477))) (node (node (lf 8191210140627843104918) (lf 105565599039546) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356162593) (lf 123153758814260) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777095) (lf 7305604284502109274124) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375457) (lf 7969741127546529169444) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 7969786164642314584102) (lf 1204357)) (node (lf 1008911880453079196) (lf 15033172040) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7121298999747529801888) (lf 918834384642572342) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500754985) (lf 7969732107153134878732) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000833945388945089052676) (lf 819740897712504839) (lf 936857586895470654) (lf 81000833945388945089052676)) (node (lf 11745452195) (lf 7527136358968959959068) (lf 11745452195) (lf 11745452195)) (node (lf 14832738507) (lf 9150539929242110165056) (lf 14832738507) (lf 14832738507)) (node (lf 2039929) (lf 6125039689778361270292) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1116992772206690358) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 8456306728) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005335) (lf 5460866824533992112136) (lf 14967005335) (lf 14967005335)) (node (lf 3195157) (lf 6125039690877872898070) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305635348) (lf 12214255656) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 94905178124557991190806554) (lf 918834384642424884) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025195679) (lf 999900281473581064) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506491) (lf 936857584479551514) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1071971071664439334) (lf 1409359877)) (node (lf 12013887651) (lf 126458467762266) (lf 12013887651) (lf 12013887651)) (node (lf 14295867587) (lf 9150566945342316298294) (lf 14295867587) (lf 14295867587)) (node (lf 7315497005) (lf 8560054939110678544396) (lf 7315497005) (lf 7315497005))) (node (node (lf 139275) (lf 3489988615) (lf 1044953874765250648) (lf 139275)) (node (lf 11068532857727317475340) (lf 9150566931048665137180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 123153758814280) (lf 14966989007) (lf 14966989007)) (node (lf 1007675) (lf 828753600833699860) (lf 1007675) (lf 1007675))) (node (node (lf 29139004465157) (lf 981890281211904064) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 954857684640104492) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 7305577260705321746440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 8191102048734865047574) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 112161729380396) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 918839882200645684) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179297) (lf 6051198665889813790732) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227975) (lf 7305676353091263610912) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 1105972) (lf 972878686393663536) (lf 73735)) (node (lf 88859811084653856798556166) (lf 1008892084880736284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777987) (lf 954865381221662778) (lf 15503777987) (lf 15503777987)) (node (lf 202317388120112) (lf 8560181039900245147660) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 1695889) (lf 9060728872) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 105557411659816) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1117009264277127252) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 909828289731313684) (lf 3162371) (lf 3162371))) (node (node (lf 1252030384766599174) (lf 981901276328181844) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 11437512784544503578646) (lf 8043618180232095678508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733439179) (lf 8191029983444245594120) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326247) (lf 8560181045397803286550) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 16643981364) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 1117004865827602484) (lf 106115691405471) (lf 106115691405471)) (node (lf 9445746396616225063072) (lf 6493929530858903093260) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3424597) (lf 7969885240535582031904) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79174032212100) (lf 14630469639) (lf 114361961480254) (lf 79174032212100)) (node (lf 26940786647049) (lf 6863008536317934354460) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 9150566947541339553850) (lf 13893214411) (lf 13893214411)) (node (lf 991349) (lf 828744804740546580) (lf 991349) (lf 991349))) (node (node (lf 3288473609) (lf 105557411659787) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 102259413696552) (lf 12819226795) (lf 12819226795)) (node (lf 1531287650886656020) (lf 855771897982861344) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3227913) (lf 972891878654148628) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 10469310492) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076626847213796245654) (lf 8486421102795223040044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 7969732104954111623176) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 8560009910810986151962) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293663) (lf 119859250413626) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421881) (lf 837769591081353270) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608413863) (lf 8191048000041778364428) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490145) (lf 828759099465662500) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 114361558663204) (lf 286725)) (node (lf 10625612834976808796176) (lf 12885491776) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197744825) (lf 8486340043499488362550) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108016365787996358) (lf 6493974566855176880140) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 106507) (lf 15033171979) (lf 999907981276201030) (lf 106507)) (node (lf 10920940892388331913224) (lf 8264961085922410414108) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698504387) (lf 1116994970625966138) (lf 14698504387) (lf 14698504387)) (node (lf 8121147495) (lf 6051225691885624573972) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 119856096297012) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 102263037575208) (lf 1450033) (lf 1450033)) (node (lf 14832803989) (lf 101166881873968) (lf 14832803989) (lf 14832803989)) (node (lf 3195149) (lf 8560262109091584475156) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 105563585773596) (lf 120409073868947) (lf 120409073868947)) (node (lf 136352328261814) (lf 8486457131592242069548) (lf 136352328261814) (lf 136352328261814)) (node (lf 8265136760400524181660) (lf 7969741112153366380552) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473717) (lf 7969741122048971030554) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3187075) (lf 972878685722574886) (lf 1335431)) (node (lf 2617548835) (lf 119860458373196) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 7822338321638029361206) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500509225) (lf 936839991353720844) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479126669) (lf 85770967253020) (lf 7969903275824812474438) (lf 112710479126669)) (node (lf 26941055131685) (lf 864776898818342940) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 9150593972437638709312) (lf 14832738445) (lf 14832738445)) (node (lf 136905775325369) (lf 936836693355659284) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 918836583665713163) (lf 12013707411) (lf 12013707411)) (node (lf 105564995960976) (lf 112158642372648) (lf 105564995960976) (lf 105564995960976)) (node (lf 16577519767) (lf 828739306377019400) (lf 16577519767) (lf 16577519767)) (node (lf 3227927) (lf 936836693489877014) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 14227767336) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 1116992771199516724) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 936857583271591944) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309887) (lf 1071971070859132954) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 100064618266635) (lf 7969786166841337839658) (lf 9463472261)) (node (lf 10773096719422698307588) (lf 15033417824) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1679493) (lf 1035927978309894198) (lf 1679493) (lf 1679493)) (node (lf 16040911055) (lf 855785093665898508) (lf 16040911055) (lf 16040911055))) (node (node (lf 253963) (lf 105562176487464) (lf 253963) (lf 253963)) (node (lf 103915460059301) (lf 1116978477951549468) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 954875279644983372) (lf 14966972615) (lf 14966972615)) (node (lf 1810621) (lf 8191102047635353419796) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670547) (lf 136348502523976) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461703188) (lf 6863008545114027376684) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930389) (lf 8559955857719852957704) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211553) (lf 855785094336987158) (lf 3211553) (lf 3211553))) (node (node (lf 8117414155484147122316) (lf 136350985551916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823350956091) (lf 1116998268757737524) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709890961569) (lf 7010429357724455305228) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457353) (lf 8560081971703559094304) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1237127) (lf 12483387450) (lf 936857585955946544) (lf 1237127)) (node (lf 127005875364007) (lf 7822194192156302082076) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 8043699252721969889338) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 8560199054298754662412) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 864785690750451723) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 123151745187880) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1117015861346893920) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 1071957876316946452) (lf 3260675) (lf 3260675))) (node (node (lf 12282224791) (lf 116556688949259) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091735) (lf 7822284272944942678060) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 7969687068957837836296) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 8191327228716233981974) (lf 3244331) (lf 3244331))) (node (node (lf 14966595743) (lf 112162400469046) (lf 14966595743) (lf 14966595743)) (node (lf 7084410014100092207262) (lf 1117009263874179124) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 7969669056758351577100) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 1044949473497514016) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3506545) (lf 936857585150640164) (lf 548875)) (node (lf 123705863954589) (lf 123158187999296) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171377) (lf 7527136373262611120182) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266164902) (lf 7453205258689818394636) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155211) (lf 16644104312) (lf 1044946176573243466) (lf 1155211)) (node (lf 10994520702001000833034) (lf 7527109337371195686940) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 182526178598986) (lf 105561572573248) (lf 182526178598986) (lf 182526178598986)) (node (lf 7986798647) (lf 7010456383720266088468) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940553) (lf 837769590141796359) (lf 14026940553) (lf 14026940553)) (node (lf 3288703017) (lf 1116998268757737512) (lf 3288703017) (lf 3288703017)) (node (lf 14967054535) (lf 104465953628222) (lf 14967054535) (lf 14967054535)) (node (lf 3211535) (lf 5903651740395191353366) (lf 3211535) (lf 3211535))) (node (node (lf 8043618171440365453450) (lf 119857237147676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16644571321) (lf 9150566939844758159404) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701855) (lf 7305703361494888349704) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408183) (lf 936845489851465754) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3416479) (lf 7969849215037097885734) (lf 1597579)) (node (lf 6644097059) (lf 13691240524) (lf 6644097059) (lf 6644097059)) (node (lf 6644392003) (lf 918834387998048310) (lf 6644392003) (lf 6644392003)) (node (lf 1949898) (lf 6494019602851450667020) (lf 1949898) (lf 1949898))) (node (node (lf 112711552835717) (lf 981870486713761803) (lf 1071971073811923014) (lf 112711552835717)) (node (lf 26941055082509) (lf 7822338307344378200092) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1116998269160849472) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 6125057704176870785044) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161207443) (lf 1116994970222805003) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1008926169741606952) (lf 3959857203) (lf 3959857203)) (node (lf 1108004269683425430) (lf 5682263782215928414216) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3162395) (lf 936838892513165334) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186389) (lf 16643981352) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844155546) (lf 918836583665713204) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1585320401457315872) (lf 972891877848842248) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440961) (lf 7305649331493499338784) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 10470121500) (lf 936857585553293354) (lf 10000375941)) (node (lf 1368103) (lf 85765396955164) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 7822284280641524072506) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449976881) (lf 7305766414088694906892) (lf 7449976881) (lf 7449976881))) (node (node (lf 647199) (lf 116553870016523) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 918828887084204072) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 981896877409255500) (lf 123709085556881) (lf 123709085556881)) (node (lf 14093884496544902529086) (lf 7010555462912068419604) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558702747794) (lf 981896874993221643) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638307680295) (lf 7822239236948668891180) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 6124994647185017716744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 999900282413105174) (lf 3227941) (lf 3227941))) (node (node (lf 2214846487) (lf 12885426228) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705591) (lf 123151745351732) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441441) (lf 7969660049559096819724) (lf 141302345441441) (lf 141302345441441)) (node (lf 3342667) (lf 114361558630432) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40134926016521) (lf 12886040640) (lf 972891880533196848) (lf 40134926016521)) (node (lf 1035927981531652230) (lf 837755296490618908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 8043735281518988918842) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 8191327223218675843084) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 981879282806915083) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 100060390408232) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 909804098395127820) (lf 1728659) (lf 1728659)) (node (lf 3449251) (lf 8560145015501272629268) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 119855223881739) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 918828887084433452) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 7969714090555602108424) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391789) (lf 6051252716781923729434) (lf 3391789) (lf 3391789))) (node (node (lf 12819095703) (lf 126456051843126) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 119855223881780) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 6272586616372495335436) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 828753601907441700) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 828759099599880230) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 13690830920) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 8486367065097252634678) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274569) (lf 6493992581253686394892) (lf 7047274569) (lf 7047274569))) (node (node (lf 1155085) (lf 1032203) (lf 999917876880851032) (lf 1155085)) (node (lf 102815948431523) (lf 9150422815860589019164) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027432139) (lf 8043735284817523802176) (lf 14027432139) (lf 14027432139)) (node (lf 2023655) (lf 8191048004439824875540) (lf 2023655) (lf 2023655))) (node (node (lf 7674638256168252833928) (lf 954863182198259723) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362477585) (lf 123151745351720) (lf 4362477585) (lf 4362477585)) (node (lf 14564253847) (lf 118761215402072) (lf 14564253847) (lf 14564253847)) (node (lf 3326223) (lf 7969687076654419230742) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 10470015004) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909018) (lf 837769590141796404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357932668928030) (lf 891813890416492552) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391803) (lf 114361558581274) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 8560181054193896308774) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 136353669906516) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 9150539923744552026166) (lf 13624729795) (lf 13624729795)) (node (lf 15973564586) (lf 936842190377009164) (lf 15973564586) (lf 15973564586))) (node (node (lf 7527046280383705464964) (lf 85770362912779) (lf 8191327257303536304202) (lf 7527046280383705464964)) (node (lf 11068532859376786292772) (lf 9150539909450900865052) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 1008922871206674504) (lf 7449862223) (lf 7449862223)) (node (lf 1121531562716496056) (lf 936838892378947604) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1220629) (lf 954868679756480523) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 819749693805723692) (lf 3959840803) (lf 3959840803)) (node (lf 53332287332425) (lf 6493920521460625080328) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293467) (lf 7305658333195195957270) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638229) (lf 102266124582956) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107373) (lf 1116994970222805044) (lf 12685107373) (lf 12685107373)) (node (lf 123710025212065) (lf 5534689831825006821388) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 936839992695898144) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 11543830572) (lf 891813893100847152) (lf 1220741)) (node (lf 56628540153895) (lf 918820090991149084) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736542807803314182) (lf 9150449853951027707962) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1657385143260479536) (lf 936857583540027404) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1187975) (lf 126452897726504) (lf 1187975) (lf 1187975)) (node (lf 846773498580123788) (lf 94566456066088) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1008921229322190992) (lf 8486511196778003169364) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 7969786154746709934100) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 112158642372619) (lf 1237015) (lf 1237015)) (node (lf 65425170161687) (lf 7084387488397454164012) (lf 65425170161687) (lf 65425170161687)) (node (lf 12765696388194831515674) (lf 7453160220494521352200) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227943) (lf 936857584211116054) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 14630469684) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 981896874993221684) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9445746397716005191840) (lf 5903633720499123699724) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490125) (lf 7305766425083811184672) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205152082650513412) (lf 14228185172) (lf 8781623053369664536624) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 981870486713958428) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175256455500821782538) (lf 954865384040333370) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023603) (lf 6051207677487115059220) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 94566456066059) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 1008906378532012072) (lf 12819243183) (lf 12819243183)) (node (lf 1531287650886656082) (lf 909808496441638932) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3383707) (lf 936859783100186644) (lf 3383707) (lf 3383707))) (node (node (lf 87421711769747) (lf 1117019160485757030) (lf 87421711769747) (lf 87421711769747)) (node (lf 7010591510958326464662) (lf 7822338316140471222316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853197) (lf 7010501413119470108680) (lf 14832853197) (lf 14832853197)) (node (lf 3522861) (lf 7010483408616565243930) (lf 3522861) (lf 3522861))) (node (node (lf 1318945) (lf 12482838586) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 126452293746740) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777063) (lf 7453178237092054122508) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408225) (lf 828755800930730020) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 855785095410728998) (lf 1335429)) (node (lf 8265006124671624773776) (lf 15435874376) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933595545776) (lf 954863182198407222) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273269289) (lf 6272640659568023879692) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 81000834017446539126980612) (lf 819740897712504843) (lf 7969885257028256448574) (lf 81000834017446539126980612)) (node (lf 12550791339) (lf 7822284264148849655836) (lf 12550791339) (lf 12550791339)) (node (lf 13758980237) (lf 954868682575216704) (lf 13758980237) (lf 13758980237)) (node (lf 13872496543863466164312) (lf 6493974571253223391252) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812127763) (lf 1116992771199516683) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 954875276826345512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14161600663) (lf 5534653800828964536328) (lf 14161600663) (lf 14161600663)) (node (lf 3227925) (lf 6493974572352735019030) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635340) (lf 12482723880) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105016045559979) (lf 954863182198259764) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321423) (lf 1044936277747367944) (lf 15101321423) (lf 15101321423)) (node (lf 3522875) (lf 936859783502839834) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 8191327237512327004198) (lf 2483101701)) (node (lf 801734203301724323) (lf 136354072559706) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1679555) (lf 981884782781349942) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 828759097855049740) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 3489988619) (lf 1071984268622545000) (lf 253969)) (node (lf 11068532859376786243596) (lf 8486511165991677591580) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040730831) (lf 136347898544200) (lf 16040730831) (lf 16040730831)) (node (lf 1007725) (lf 7010510426915794632724) (lf 1007725) (lf 1007725))) (node (node (lf 46732801187861) (lf 1008911876090232843) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 981879282806980652) (lf 12550824099) (lf 12550824099)) (node (lf 1549291054346960968) (lf 7453151213295266594824) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3473693) (lf 7305703369191469744150) (lf 3473693) (lf 3473693))) (node (node (lf 6936696433977169445004) (lf 116559775957036) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12684992669) (lf 954868679756480564) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 6124985642184786214924) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260743) (lf 7010555469509138186272) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 1138740) (lf 1044936280431722544) (lf 188423)) (node (lf 88859811120685952419553286) (lf 85770363011100) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503843527) (lf 981886979388538938) (lf 15503843527) (lf 15503843527)) (node (lf 974965) (lf 8781541968785162420236) (lf 974965) (lf 974965))) (node (node (lf 1302667) (lf 8456044555) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 4832264232) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 114361558532116) (lf 3187075) (lf 3187075))) (node (node (lf 1252030385236402182) (lf 1008922873824018516) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 105015777091763) (lf 8264979109117012951084) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510733439131) (lf 8559964864919107715080) (lf 121510733439131) (lf 121510733439131)) (node (lf 3424553) (lf 936859783234404374) (lf 3424553) (lf 3424553))) (node (node (lf 6375858207) (lf 1032244) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372719) (lf 112158642372660) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913024067) (lf 828744804203675660) (lf 6913024067) (lf 6913024067)) (node (lf 3490133) (lf 8560181050895361425440) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79174032212100) (lf 14630838362) (lf 972881985465417790) (lf 79174032212100)) (node (lf 57727649128485) (lf 7084369465202851627036) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410282221763) (lf 981886981804605498) (lf 120410282221763) (lf 120410282221763)) (node (lf 958549) (lf 7305586274501646270484) (lf 958549) (lf 958549))) (node (node (lf 3288604689) (lf 9060286516) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 918836583665713192) (lf 16040452267) (lf 16040452267)) (node (lf 14564368595) (lf 909815093511405600) (lf 14564368595) (lf 14564368595)) (node (lf 3260681) (lf 999913476418420756) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 94568469331996) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 9150503889449974857772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 828753600028393480) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 7305649328194964455450) (lf 3309873) (lf 3309873))) (node (node (lf 35736342732817) (lf 123157785346106) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691421873) (lf 7527109351664846848054) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805726941383) (lf 8781343810401557757964) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 7305703376888051138596) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 972878685588357156) (lf 548869)) (node (lf 10625756950164884652048) (lf 112163071557696) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691323553) (lf 9150422830154240180278) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365787996326) (lf 828750301761896460) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 221195) (lf 15436144742) (lf 1044943977549987910) (lf 221195)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 954868679756546112) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 6125012668180596998164) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 136348502523956) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622125) (lf 105557948629032) (lf 35737416622125) (lf 35737416622125)) (node (lf 990910679573217428) (lf 101166881923120) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3244301) (lf 8781623037976501747732) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 10469572636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136352328261814) (lf 954857687458938924) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 7305676339897124077576) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 936842191316533274) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597575) (lf 3219847) (lf 999900283486847014) (lf 1597575)) (node (lf 2885984291) (lf 123158993305676) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 8043699250522946633782) (lf 5033746499) (lf 5033746499)) (node (lf 16712016103) (lf 7969741114352389636108) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552868493) (lf 918820090991050763) (lf 8560199086184591867974) (lf 112711552868493)) (node (lf 26941055131661) (lf 918820090991411228) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989769868) (lf 1008911878103760960) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 141303956185305) (lf 7969714097152671875092) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161191059) (lf 954865384644313146) (lf 14161191059) (lf 14161191059)) (node (lf 105564995944592) (lf 1008922871206674472) (lf 105564995944592) (lf 105564995944592)) (node (lf 1108007568621060294) (lf 7305541231908302716936) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3277079) (lf 8191075027137100775446) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638235) (lf 14630469672) (lf 103914654638235) (lf 103914654638235)) (node (lf 102816351084699) (lf 100064014286900) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 7969885227341442498568) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 8191327230915257237530) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 105562176487435) (lf 909828291207708714) (lf 10000343173)) (node (lf 11611185315) (lf 136354877866086) (lf 11611185315) (lf 11611185315)) (node (lf 1745029) (lf 1116992771602710582) (lf 1745029) (lf 1745029)) (node (lf 16040911023) (lf 891813890684928012) (lf 16040911023) (lf 16040911023))) (node (node (lf 385035) (lf 105557411561483) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 94561490010152) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 8265123241897275113548) (lf 16040714439) (lf 16040714439)) (node (lf 17181671612) (lf 8560036929110215540756) (lf 17181671612) (lf 17181671612))) (node (node (lf 117108525670533) (lf 9060728904) (lf 117108525670533) (lf 117108525670533)) (node (lf 11363716796102272647188) (lf 7084369473998944649260) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354476007636) (lf 8781316786604770230280) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244321) (lf 891813891356016662) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615890572) (lf 11543756844) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823350956087) (lf 105561572507700) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890896033) (lf 7305577262904345001996) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490121) (lf 855785095008075808) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1368199) (lf 12885426183) (lf 7969885249331675054128) (lf 1368199)) (node (lf 819750800901554310) (lf 8043555121041219354652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745161) (lf 8265060181606887161914) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 8781559983183671934988) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 94567328710700) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 126450682724392) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 114358337101832) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 7305766418486741418004) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 1008926169741606923) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 8043645201829859950636) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867210) (lf 828750301493461000) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260715) (lf 8560262110191096102934) (lf 3260715) (lf 3260715))) (node (node (lf 10671579287) (lf 116560447045686) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327662) (lf 116556688949300) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61029942616135) (lf 8191029985643268849676) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 8191327234213792120864) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3539313) (lf 972891879727890468) (lf 286739)) (node (lf 123708011454623) (lf 126456722931776) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 7822284278442500816950) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108016365720617126) (lf 936836692818788364) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1269899) (lf 16643981323) (lf 118761215950936) (lf 1269899)) (node (lf 10994520702000933650442) (lf 7822257242551085383708) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495254455082893324) (lf 7822338327135587500096) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16712130791) (lf 7305604288900155785236) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 837769590141796363) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 105561572507688) (lf 4362477613) (lf 4362477613)) (node (lf 16577716441) (lf 104465953677374) (lf 16577716441) (lf 16577716441)) (node (lf 3244303) (lf 828747003898052630) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 123155772080156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 981879285223211052) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 936845488643506184) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424567) (lf 7969786158045244817434) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3441021) (lf 936857585284857894) (lf 1335443)) (node (lf 3422904355) (lf 119860995244116) (lf 3422904355) (lf 3422904355)) (node (lf 1630403) (lf 8043735279319965663286) (lf 1630403) (lf 1630403)) (node (lf 1949866) (lf 828755799320117260) (lf 1949866) (lf 1949866))) (node (node (lf 112711552966797) (lf 981870490002604060) (lf 8191327255104513048646) (lf 112711552966797)) (node (lf 59926672416805) (lf 8043699236229295472668) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731147) (lf 954875276826345544) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315186392) (lf 6272631656766815633428) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013756563) (lf 102263037575179) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 1117012562409111592) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568620961942) (lf 5903624711100845686792) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3195163) (lf 7969732112650693017622) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 1032232) (lf 103914386186381) (lf 103914386186381)) (node (lf 846779546229620890) (lf 954865381221548084) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 193520556818464) (lf 1044949471886901256) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473729) (lf 936838893184253984) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 1105960) (lf 8560262121186212380714) (lf 11074117765)) (node (lf 25841275035683) (lf 819740897712603164) (lf 25841275035683) (lf 25841275035683)) (node (lf 56630151028807) (lf 8043645209526441345082) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449944113) (lf 7453340366678639755276) (lf 7449944113) (lf 7449944113))) (node (node (lf 647215) (lf 119852807553035) (lf 647215) (lf 647215)) (node (lf 103915728511117) (lf 954857684640038952) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329751244) (lf 1008918475173527628) (lf 123159329751244) (lf 123159329751244)) (node (lf 14093884496544902398014) (lf 7305703368091958116372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 116558232961156) (lf 1008918473160097803) (lf 116558232961156) (lf 116558232961156)) (node (lf 30239992635415) (lf 8043600165833586163756) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002698) (lf 6493929528659879837704) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309861) (lf 1044936278686892054) (lf 3309861) (lf 3309861))) (node (node (lf 4228128799) (lf 589876) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705583) (lf 136347495497780) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345375905) (lf 8191020978444014092300) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375437) (lf 972878685319921696) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9740061023700435124228) (lf 1105992) (lf 1044949474571255856) (lf 9740061023700435124228)) (node (lf 8486322024707295297670) (lf 85766739230748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50032947060803) (lf 8265096210403906191418) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 8781623033578455236620) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 1008900880973791243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 918834384642424872) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 909804098797781004) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 7453376399873705295892) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 1117015861950873696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 1008900880974020652) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 6272631650169745866760) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440941) (lf 6125039693076896153626) (lf 3440941) (lf 3440941))) (node (node (lf 14966579351) (lf 136351656640566) (lf 14966579351) (lf 14966579351)) (node (lf 860289795624386718) (lf 1035951066443415604) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563847118798886) (lf 828747003226963980) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 7305703377987562766374) (lf 1106053)) (node (lf 864779649745649808) (lf 14227767368) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197695649) (lf 9150449851752004452406) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274537) (lf 828752500785184780) (lf 7047274537) (lf 7047274537))) (node (node (lf 42334217805837) (lf 1138814) (lf 1044953873154637912) (lf 42334217805837)) (node (lf 11611234467) (lf 837755301054070812) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 8265096213702441074752) (lf 121510062301387) (lf 121510062301387)) (node (lf 16577781943) (lf 8559982885914686996500) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 981884780365135883) (lf 1204243) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 126450682888232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577667223) (lf 118761215451224) (lf 16577667223) (lf 16577667223)) (node (lf 3457297) (lf 8191048005539336503318) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 11543085096) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957843482) (lf 864791188308672564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913288357382577569822) (lf 909828288926007304) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440955) (lf 972878684917268506) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3359103) (lf 972891879862108198) (lf 1089541)) (node (lf 11476983971) (lf 14228111444) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 954863185017077814) (lf 14161600707) (lf 14161600707)) (node (lf 893005) (lf 7969759128750899150860) (lf 893005) (lf 893005))) (node (node (lf 7527046286980976582794) (lf 94567060045864) (lf 8781623067663315697738) (lf 7527046286980976582794)) (node (lf 90673421184014633310388236) (lf 954848891365916700) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027448523) (lf 1008926169741606984) (lf 14027448523) (lf 14027448523)) (node (lf 1040507) (lf 8191093040436098662420) (lf 1040507) (lf 1040507))) (node (node (lf 29139004465171) (lf 954868683447631936) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550856883) (lf 94562832252972) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 828743704423596040) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375389) (lf 936839992024809494) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638221) (lf 105564659515436) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107357) (lf 102263037575220) (lf 12685107357) (lf 12685107357)) (node (lf 123710025179345) (lf 5682263784414951669772) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162439) (lf 7969741125347505913888) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 11543085067) (lf 909828291610361904) (lf 1351813)) (node (lf 30239724199971) (lf 954848888546983964) (lf 30239724199971) (lf 30239724199971)) (node (lf 12027736546106405347334) (lf 864793391492759610) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 202317522370608) (lf 7969885229540465754124) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1302673) (lf 136348502523944) (lf 1302673) (lf 1302673)) (node (lf 846771849111306380) (lf 100059182432296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123159329751184) (lf 9150593983432754987092) (lf 123159329751184) (lf 123159329751184)) (node (lf 17248821441) (lf 8560081965106489327636) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856606773254) (lf 981901276059746388) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 7527109346167288709164) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825607806998102042) (lf 936831194992132104) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260711) (lf 7969885235038023893014) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 15033172020) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 1008918473160097844) (lf 106115691405495) (lf 106115691405495)) (node (lf 9445746397716005126304) (lf 6124994649384040972300) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375445) (lf 936853186835628064) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205152083120300038) (lf 14227767307) (lf 891817192172601406) (lf 9740205152083120300038)) (node (lf 57727649128487) (lf 1116978477548339228) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175256455500754599946) (lf 8265123232001670463546) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 6124994653782087483412) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 100059182432267) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 100064014286888) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623764) (lf 909809595953266710) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 8191264177221939052564) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 136348502573176) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925158) (lf 8043699245025388494892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 7305649318299359805448) (lf 14832853149) (lf 14832853149)) (node (lf 3178801) (lf 7305631313796454940698) (lf 3178801) (lf 3178801))) (node (node (lf 35736342749213) (lf 112162668904506) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926223028256) (lf 136347898544180) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805324288199) (lf 936833394283855884) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440993) (lf 7305676355290286866468) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 891813892429758502) (lf 1597573)) (node (lf 1008911880453079184) (lf 16643981384) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595545760) (lf 1008906378532159542) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121032777) (lf 828753600296828940) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000834017453136196747268) (lf 837755296490422279) (lf 8560181067388035842110) (lf 81000834017453136196747268)) (node (lf 12550758563) (lf 8043645193033766928412) (lf 12550758563) (lf 12550758563)) (node (lf 14832771277) (lf 8265123235300205346880) (lf 14832771277) (lf 14832771277)) (node (lf 1693419988264583272) (lf 828750302298767380) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570224147) (lf 100064014286859) (lf 5570224147) (lf 5570224147)) (node (lf 105564995961004) (lf 981896874993221672) (lf 105564995961004) (lf 105564995961004)) (node (lf 16577716423) (lf 5682227753418909384712) (lf 16577716423) (lf 16577716423)) (node (lf 3293461) (lf 828750302432985110) (lf 3293461) (lf 3293461))) (node (node (lf 1279038238836817932) (lf 12885426216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559963) (lf 981884780365135924) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321375) (lf 1071957875511640072) (lf 15101321375) (lf 15101321375)) (node (lf 3162431) (lf 7969903251635556663322) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 8560262118987189125158) (lf 1409392645)) (node (lf 1351717) (lf 14630764634) (lf 1351717) (lf 1351717)) (node (lf 1745091) (lf 8486511180285328752694) (lf 1745091) (lf 1745091)) (node (lf 8523735143) (lf 7305703363693911605260) (lf 8523735143) (lf 8523735143))) (node (node (lf 385041) (lf 100059182333959) (lf 8560289168072744091736) (lf 385041)) (node (lf 97318390292645) (lf 9150593952646429409308) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 8043735291414593568844) (lf 13893198023) (lf 13893198023)) (node (lf 208915397509228) (lf 7305658332095684329492) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 46732801122309) (lf 1116998268757737483) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 1008900880973856812) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 936830095480487944) (lf 15101272277) (lf 15101272277)) (node (lf 3490077) (lf 936845489583030294) (lf 3490077) (lf 3490077))) (node (node (lf 8117288054694580748428) (lf 119858310889516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 864795044787617948) (lf 981890277923356724) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025113761) (lf 6272559594774731063308) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293511) (lf 7305703374689027883040) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 12214919222) (lf 1071957878195994672) (lf 319495)) (node (lf 88859811120685952352403462) (lf 7084324429206577840156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 1008908577555415098) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958547) (lf 936859782563315724) (lf 958547) (lf 958547))) (node (node (lf 1433739) (lf 94561490010123) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 112155286732840) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 9150593986731289870426) (lf 5704933443) (lf 5704933443)) (node (lf 3195139) (lf 972878684514615316) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 1008922874092453972) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 837764097147093036) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 5903651732698609958920) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457321) (lf 972891878788366358) (lf 3457321) (lf 3457321))) (node (node (lf 10805829787) (lf 102266795671606) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372703) (lf 981901273039798324) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913024035) (lf 7305586270103599759372) (lf 6913024035) (lf 6913024035)) (node (lf 3539285) (lf 936859783905493024) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9195012228) (lf 14630469643) (lf 1044939579503476798) (lf 9195012228)) (node (lf 57727112224777) (lf 7527091322972686172188) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980291) (lf 9150593969139103825978) (lf 13758980291) (lf 13758980291)) (node (lf 958517) (lf 936831195797438484) (lf 958517) (lf 958517))) (node (node (lf 10035244966473436856328) (lf 112155286732811) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 12819226791) (lf 954865381221548072) (lf 12819226791) (lf 12819226791)) (node (lf 14295916693) (lf 114360216150052) (lf 14295916693) (lf 14295916693)) (node (lf 3293449) (lf 1044949472692207636) (lf 3293449) (lf 3293449))) (node (node (lf 120409073885339) (lf 10469408796) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 918828890439909420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 7010510420318724866056) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 7453223280784909303834) (lf 3375413) (lf 3375413))) (node (node (lf 53328528777233) (lf 126456320278586) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691421857) (lf 7822257256844736544822) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805726941351) (lf 6051252709085342334988) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539297) (lf 936845490522554404) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p39372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c002919aa38b016c37f8729238946ee8dd825ca483016c0ae523f8d920f4a3d1c8030f4548f606b80e9064948ee151831ca47346fc39847698fde1da291bc0ed09ad48d611982d48f831e9c3e0523388020c92374c6e901a148c602782c7245f08cc125470d8e1a0342916d21107f148ae082831ca36708c48d952298df61c1a913c11d02ad0a261c88288a40f019c903522581120a22911c2830ebe207a900c67b2401488618583f8a43f0f141fa521d90761e564168794a437016c07c81cd040a055c90cd1bf0e8d1d9e4018766a42f189c3585215821e0c92909c2f3064947560468105059a4752908c81b0f59483e1798266a41b1a7c905c6bf103220b441552098f0a1d7e405875e8de31bc43ee520785e6460a902c611240708fc2f152018d061a7a8ffc83b0fcb20b43f251fd8c4e178a8fdc6870d3e0d6413b83f4a2c70c4c1fa4793a2c61e4a40dc81d10351c4e38980d08fb320b43ec512b8cfe0cb41a247618ec244ac18b51f98a7e141a8b3c3f522ce1e4a8fbc32d068547d60f483eea3e70ccc1e68394906f20e441b916ea3e319ec19683950f2620e440b869ea3df12f407751e3899216928d4c67f2351464603281ed232146a619691e28c87017c388875701a2190c12f4763851603448d48762a3db20943b04049809201fa8f5c5b70a5947a640a87548df7205437d51d980be09d48ec51e780ba05628f2c05d02bd478e1a191550729478641c8792a3bf04442e5821ea3bb19fc1a1916d0d3d476e0239104a3b300ec0374705904e1c12367c6f50d9d475e33d86f522dd475602780b0a3a7209c3b151bba3761d528e5c215084946e602f91ca8ea3072c0ca80d101361ba638588250e051b9e3e080d10dd21c5236ec7510eb21b7437386f70f7e46e28e8c70f01a11b8e068870b0e1e1b7437186f70f7646e68dc8072a39f20543dd51cd8eb21fbc3df51cb8452096a8e4c5ed238f109c22c51c580de000c0ab51c3809201f23bcc099062e1c144138778a383024c25b80eea37b46f406851bf902a1c928dec72523772054387415f81a21c3c371872502bd1df6373877ca373001c2294721904a1c828d1c05d234546de02e803d01f246d6037918781a2461c37b51b385fe019c1b18266a363200c3995197a32e1d428d7c1d302ad46b617f837aa35720943a8472f904e1cba3dbc8250f6d46a6413870ca34f1d0c10351a581fa081406891870e85062e047818aa34704748d0c0d10e1e1b8c3928158a33f040403c519d8242059a393c72710061d5a8cdc15700de46663909197904a1bda8cac7450e37209c38d51938dce1d628c8c36502cd463e17a918d820a0c828c5c75901a21b9c389418f811e063a8c4c22904b1063e094818e8eef0c5c0688777230f2094385518580ce0bfc8c1c23104cd4606281814e90131954377c6ef101145fe34186cd22fb434434e517b803e00cc1255179809601ea869c6cd0deb20dc37a882990521afa3fbc08f031d0fa634190d287cf0fa407483e68f2314ec30f87f68de71bcc3c85155a2aa1e4a8bbc5410d6545d611c8678a2830eec2c191408de31bc441051738d0a186434e517182d6066a8b7c68322b1452e8a58792a2db20643c0c82d0f011bb640d86ed0f5a0fd28adc6bf0b5e456c415516b8d261b541c086b2a2d3444c01a51678dea1ea28b2c68b0d9d458e37a87a907ed45861fb835b22bf1ea43c5c8390f1545762d587d922b720b43fa51598d6e1b3a3c1c78307ee1bb43d65157906e455641c877ea26f0d1488ac6bf222a1e0a375c6eb105644da350c67b0d41204e40986708fb720743ed47e38fc620e439b5153825e19e28a8c7e90ffa1e6a8a7c7d7229b20e43f1514b9072205a8a4c2150bb5451e376878f06b5451639d9143903a1e0a8a0c211014a070a89fc3bb0d8d44f617d82a0a2771adc3658653106e20e440247f78d3a13662d5881b103a1fda267c4cf01b6136289cc68b078e0d6289bc6370d7d44d600d8031089144ce11982c5054144c62908519026501fe031807ea1ef10d487b512f82420522896cdad1b5e11846d2512b904a1dda894c3b5075d449e06b80db0b49449634886b48f3f20943cf512387721b1a890c0690d2a117a88fc7bd223b200c393511b88be44662fb8678a22f03840738034a22b20744175113846a19e2294c6950a5201a425f845ea2231a44357510f8d5a151a886c4c901dd442e2bd84a6a2131a3c35a510783c20862882c10900f9088606a80e30439086e11080d70435440e5b483b518a944062df84bb09ad01f6031807ca1ff043c19150fd821e43ee2098324a1f30bdc32450f7812612fc243452f8a5e19cc29450f58b9e171c36345b38b7a16cc36350f38a5614a434a90f0a1d3024c21890e8a1e312e4877c069085e117a876c4b909ad43ae0f285bf0976169203dc063021a01ea874c495096e121a873c6bf07ea20ac41687aaa1cb0ef436350e3877643862c186c6a1bf08dc15050dd856a436e35f8771101620c286cc57b0d8d155e35c858f0aae12bc36550d78c02431286ac67b0d061adc305860f0c2218f4869c69f0d9a434640b90cf907220da866c1310311432e33d86250a761a8a273c67b0d0e1a82272c4e509ce00d2864c639061e196a863c6bb06660f0c1c950c5846e0be413750c38c6e1232860c30f0c720ad234ec67b0d39) (ReplayFast.packedGroup 6 0x1b1a0a0c813028148662d482072432479a8d3c7c9234d4b7e2db84d6a5bb0c0c32452dba3ce48e40b85265a4ca1c6296cc02504954b5e15180b4a5ab08a48d591ed04b20a3c1a592d3871e0f92968c5cd0d8d4b3e26390eea59b07b48ce52cb83a604748f352c9898e03ba963c30307d54b1688e91e6a5870e3c1f883e4a5831c840ac52bf820e128405a52bd8ed20a2a3b0c089054a089c3b052bb8e0e4ae68df91e6a56f1afc95ac7b307ed4ace2198678a56301bc8cc91aea55f1aa41c2529586060fb2945c06f24f71bdc932c72123cd49863c5877ea4b71bd4365524d808e01f2925c82b24871fbc2d5477981ee01041568778a3e7044426851f1844a0ab412251d78faa20aa8e3c757223a055a8ddd0f509ad0df634c837686eb0dd433a837c8e1f019c387476185ba1d823bcc0850ef11ba604286e8a317017c8c551b780be46ea367c6b70d9d46a634391f08c870bb4321475181ea1d4288dc069223545fe045924ca2cb0b7c92d46dd80c21b7241cc1cd236d14a6294852a87ab017c1ea428981120a2241ac08b24f5165e25a859690670bac9324831895a471a417c6b723ad0fa635b83e8905b18448964827839a4a52412c069251505660e68158903b07349214815810a4982409c6bb2351204635d91f29017014c12548038d6e45fa400c6b722c901ce02d807280df016c037407580b601d2038c05b00e101de02d80768aa71ae42a9454f8d72153a0b7c08702dd096602f8258813b021404e409f810a027a145c089051505c6043817082e7021c0b9445580c21152229c06108a50266042809888e7022c239445180c2114222cc06108b1115e030845684bf017c12f425b80be096a12ec05f04b9056e02e815a82bb01740ae415780ba055a238c08b08e111d604584748137021404d43478cfe0d1a1a2c67f06890d2633f834889f719f427d44f98cfa13e227bc67d09ed0d0e33f8342851f02241474477811611da34fc67b0d3d1b2e35b86ca87271aec1c945558d7215522a8c6b90aa10e6e35d839a87331aec1cc43978d760e5a1cac6bb07291a8e33d86a289eb19f427a46cd8d6e1b32368c6b70da10a36044828c8ffb207440947fb903a20023c7c81d0f1d1d7640e875c8fe320b440847d1905a1f423b6c82d0ed91ce641687388dc32054370474d902a1d3238ec8150e391f26412924a8db7209436d47b5904a1f223d9c7b50f651e763da879c8f131ed43c447758f6a1dd23a0c7b50e811fbe3fe87fa8fd31ff43f447dd8ffa1f723eac7fd0fa91f1e3fe87c68e7f1ff439f40ff901603fa3e9c80b0fa51f1640587c48ce320e433847a78f4e1fc23a7c7ef0e9d1fb640187ec8fc3200c3f0474990061d2236fc8270dbd1d2e413874a8d7f20d435f482b90661afa408c82b0d7d1c5e41886be8dcb20bc35f4671902219c207fc71701fd005637280148dc31b8400a46df8dbe005236dc6db00294ab61c881d505ce0f4293cc05f24f146be08e805d235d4a860e592a0a41f019c90751f78cfe47da8bbc69122ed44f6048913ca2670244899510182224402243c093090d02e604680b8816b023405a50d780ce435a133c06704cd09be033826e84d7019c135426980ce09a2136c06704d90a8604882a0a1bf024486f445f80d2117a0b3c06502cd02ce04680b28163023405840b7811a02da866c08f219906260478188830f023c0c3418d811e0632955c10d23854aa60259104a18b019c86252a7860647ba3b0c76105154a962918678a54707848cec06523394a86043811b032605ba94fc4a109a54a763c2877190161dc28ecc0fb23b14a6e36b90d8837f01940f08166837b06fc36281bca5330b8407e83f3062d489e36b83b921b1462606c86488f4b075402f8351244d1e86011803108bd1d9e2d2875589d215b2399c7670e65108e3f787a487ab0bac0ea839123120f543aa88150f41106e21186c308351f363d387cc8e5b20943965297810a03dc156804101314a5608c8156a5270b5c0828324a523023c0f59288a51f019c0f0836702cd1c460f080ee81a3034438888030fda164a946c6152275467e38880d0808b0114031919ea517044c25c80eea513044c927c4bb01dd01e6012801d00f11ba6374809c951729ec1e38a8a8103012c040472585ee0c92387c05b01a2016c38788150e4a493c0ab528787e60812942c08923c94a0e3db86f6901f203c3da87b307f14a0639787b8a4ff1224269527da432082293dc42708ed46ee8dd80d0a4f30b948c45277822649ca93ac7b90f97209c3e5527381220bc4077470b80b6034438588250dee01cc002918aa4e3104c10b47bb81a21c2c3878825102a1bdc3dd8071000e1142937c36f07dd49b603382f301dd49960ea808724c949ae06d926981da0c82933c3510eb1499608e926386a247928e4c0d10e1e20543dd91c8a4c300e404e525f81b60c9292ec6fb0ec9493607d84ab2499496e07d84b10bd6493292cc0d10e1e1bec03947158e2a03422cbc6c90b2d495e36483d4a4ab0a8c19052538a06151a0acc05b02b1494606b80e90641493e1a58266a49b0a0423286e380b61b8a925c70b01a1462e8c5825aa4930f1457452478b96135a922c05b04e600f4037477b8df61dea921c0f904ea0b7c3ac518381d2038c8c1519b8392035c07486c907a60fc4192475980b647143f7875904b2)) (q (ReplayFast.packedGroup 6 0x524674c81951b75523e33d83cd07d14f669ec86bea91b44548fb548b903252263c091f6a90f1e244119480a90b19ec9059480a90714fc2ed54818c421a7aa3fc57d042a070a9c8c67b0a6e20ac37287dd272151f626e84f690f3213442e813d10f151ee27b9479868a51de3c487dea62b02340148019011e4c540de5475803200ac1255473807201baa36c32505a5514638b86ef0ca54d564048716a28f037c06983249dd712ac9aa46578e2e1bbc32b4e8d8d761fc2704ce091d193a86343946c9ca33bac0cb8e509c13514475081971c113dd68a3883c9d1b3a347ba54718c6e20aaa37c78928a551b61ad86a128d71bcc4115469812602443195467865a44daa32c5890aa1518e049808f0ea9518601c807124522052930c68706660d14930835aa8bf1a1c19983c322c1517634886b2a8b71bbc38b539ba7361b92a2cd3c909e9515e35c87f0a8ab392c0ca8fcea8a7208c34f4e8d9d1a06646f85451832606546e2544f832e3842a26cedf1f2e065c725544b85f208dc1345449a332055aa23c2f32881511602880b4a88708ec33c5441846209a293ad3d1077a02ca23bc4ab084e116493a8476a87f10cc2708448a87b044c26a46db80be089436d543b821e104c18e5439895e109c2f68458a86f17b422b5435811612b43e45433850240a2a18c2eb03ba4742a17c1e9074a061aa16c6890d9950ae08781e301dd50a61788320a84f12e4269542585e20afca11c233054120de41b8816a84313742a8541180ca5042a0fd40901de023c1d75413a8260e2aa0ec30f21cd506e32a94198dde207aa09c69103c6504aa0bc4270956118c9a1d34308a1504e10f85430da6504aa0ac6d30d22150ca09c3830d655046034852ea81f04440818dcaa6a34d4422b540d80a6053aa05d22901314c0e3f7882a843b03cc01c821d0b7e13440c89302a813024417d80eea80f43a46e4540585fe099aa01c119023a36daa00c12f0fed4ffe36f86f8a7fb1eac1fb51a180ba468292ed25d24494fee114922482df04640cb81d325721cc40b753f980ae00d29fbc227055648929fac6970cf1029e18d83b9014e0b529f9c2dd044e0a9414553f18966179c22953db897e4f6a8dec1cd237a05729f7c1e9074a0bec1f2513d874a44f29f6c3c1050e0ea2193c53f08910c7e19380d9063d4fae8a187aca7d30f5c19b83a8a7cf160c05781c6a7cb1fbc41f53e38daa1b1a0a9c123030d05360a9801b02994f8617d83eca2670bf489953df8cfa1c5a9eec54527894f6e21a845ea7b31d040cf53d78cfe1c5a9eac499099d4f4e38b86ef0cb54f4608380b4a79f014424e93cd886211229e5c32b0f120d0a9e4c7dd10554f1e2c485aca78b15cc2718506a78719ec35b87f0a3f313848fc53c189d24ed29dfc3c5072d4ef631b86e4a6db18dc9b653b58aea1a0c2408567276a18b29ddc6990a614ee634c8378a76f1b5c2e853b58c7a161c36553b386560f1c1ad53b18bc6015c2198448a75f138428353ad89024cd29d5c5990ad14ea63cb914322554e9e14c9128a74b161c2b453a3842a107a9d0c5750902159a9cfc7f50b554e762c48552a7371f6c27b53998cde0e629cbc6830d414e5617d83eaa72715d43635391903613dc33286a0891f18dc247538f868a199c350538d89c6159a9c5c17f271313a42b45387876a1b1a9c2d21107ed0836109820d01dd4e0e18782b8a70304f40cf537f87820fda9bec2990c5d4dee3f48554a6f31afc33186a0a6ef20a419691e107314dd6905869ca6e745349b1537185320ea29b7c32d07314db60458085091d4dae90586a0a6d3021c042820103394d9e40d86a0a6cb1b5c363439b86660f341cd536389ba15528fac2fb074a47d29b0c05f0f7e473c8c991d10016096a9afc08b095e1f229aec08d020603ba9adc01b04954d662ba856ca6af0144059421d822208729aac42708ca4d4e2299351a50601ca9a7c1e50222493a88fc05d1062447c0ab534d8e421c0a9a5c19901314d2617083f307a14d1e17083f30e26108c1e853458afa071a9a1d28300e14d0609481bea67f16842748566a67b079c09481868bb3158486645d38bb21b042e9533b8216020299cc1e702cd4cde0ec835102ad4cd627485710b32159a999c12303be068c0c35331830e062c0988566a65f0c8407684d2a65b06dc363532b82260c82994c5fd0cf14c9e2858678a5a306e40db92d0a64b160436353238da61b1a21bc4370cf11e961a887a50e4e0962990c5cb099d4c7e17a840126254c769598448a63306e498c931b8832104620886c6a63306dc87a8325064e03b405784d4a62f12e422f5315829e16040e15271821e49c28cbc225248a465c12c531382260c92988c38f07dd202e405930f805e0522986c40d0d8d49c60f09270a61707bc0b352fd87d60fb41db92fca6130bdc18e530785ee0c82388c0650e214c160748216a607122404d530185d2474210ec5bf04394bfe3a58244a5fb0cdc1d752fb87b603ba97cc2f503e24a22886c1f122190056103874900294a9e0f68065254d4bde103809b0e0a1d1297ac4c925b94bce1a5825ca21b0c0c88652f18e3a1c1a977c6910cf14bb61968392a5d70d2c1f24e659ca617ac73252e986861e043d583f4a5cf479c88e8014a377040c8dd52e5a3c220a2960d2c10ded4b8e1a58384a5c310bc2244813880a) (q (ReplayFast.packedGroup 6 0x23422dcc75108c616e26a1c0e701c6035401187f703120edc94f93449a5b0654ab545b980ce019402c8027002e16e47818efd1d8a3a042e585c9064e178475484951d6e03e49228843266a3bdc01e82250df255642138e95023a1b7a2dcd1f900ce019401380170b3234b473f8ec11df6178422485bb0b723ad4aac8ea51d2203e408e92c1248934b601380170b7a16dc2df8ea708921284aac8dcd037a3a4c4bac19510911d460318d43120e018c69b958708c234fc6a283571106018c02c8027002e16648fc89750b7a43a42f084491a5e34f469884890942556404584ab1a361d44696558780c63504ac185b71a7d560e0319582ab0b0ca433c435780c6019c69980e501aa0bac16f8d39246634d2116c22d045619c21a7c5ed05da47448e78459002210ac21491e506ae0d3c34e8671102d25d62df8d3e920f018c2d3890712ea560ea888d3eab031ef48e7911d23a200248f349758b4e241c07380d500d2018c4ba84d71b4955fe1dd8148aaef223435091730d461a0444386112a2525d648380e701aa135c4ba475180821d42ab8c6a308d61f1c41049758c1a039c072806700c6360cabf8dad0a7656044ba85ed0c9236c2929c5630b49241e306957124a6241aa9cc3bb0719241eabb8611120e118cab79538aafb0bac9335539920e118cabb860d01ce035403384d7206e1784807827311ad241e30695832afa14ec29a897512c2551448389770d021a6448d94932a721dfaac1c60d2afa560629d853512c21a54aa2557d81ce03540349580aaef55c407380d500d255dcabe84672afe560626b90a8aaff1834929557d81ce035403484d7215555de23184652ae2183407380d524a6135c85d557181ce0354ab8957708ca55ee26b8efeaaf31e041a4557781ce03540349576aae3039c06a80692ae255de26b8ef0aaeb15fc9d7557188c65444ab8557381c6035410f557180ce3b04308860d0bc23ad413988d72adf13643515083a106119c2319086a107420c2329096aa3b546ca8e556d837602c2ab5c0850072026c38387030df646fc3e4806f04a6055a978c19925e13ddeab58f77032e382aab5c199032637caab4c6952a25559e34186caaacb09cc4275563890218b2167c2cf063955861a882eb23791b9e3738458aabf100c10f555d878a45baaadc42708e1468e0e991a2aab3038c011818929da1fdaaabc0e501c60fec1f6484580b20d4417588452379555640c87810685554ea4e86a29abf34846978d1b032a34b2690d5531a42065c6af55538332064c68f52f181364bc40a15353802600149a9552b876e54aaaa8c6f70f6e1142a5ac693070252d2aa7c6910d614ba619592e8aa9b0c4c1fc554b80d2019c0318d812a933fbc13d9016aa8f019c0318d831fe209ec80c524384e209cc6c8480da4862032aa1c0e701c601a40329542aa8b01a403284e10a5923562f6827111a9550e29684e90b4941c698990708c1b1834aa0d41101ce038c03480650b4a1a44274852caa7f1b54a2e51c7a38e097aa9ec023002e053aa9dc0e301aa54b610f83bb0431183630685331106224c42fc6892a7518363068627110d1836306952d10be54d634894b490bf217c44188930a6621a41e39535100154b607280e300ce01941ba869306f652d419b83ea8c1b220c44985330d4a183442f838110d254b4a8988870d1254d48ac460d8c1a224aa9dc5ab0fe654e686795378c7e1b2a306c68b0c1a54d4365460d80d2019c31e860d0c7e221aa9ad243107d54b603380652a5954ce1e388012a630fd4a97c7b3108154b61e083c506fe0cdc43053e7877a4f9aa95c57702fe0702a94c7810689549e07280d5064954961d9842090b7216c8fb8860aa4715dc36355219dae34d413c8eb8aa3f51dc895551d80ce018c6be901504f63fb2a8dc27504e63feaa8cd18b2a2f004c22c551584ea213aa89c06900ce182aa88c0e701aa135aa87c07d003a099a9a4c1cf269154368cc815caa170b7c8c546dd8dba096a8b0c1d303aa4582a84c12f024a0702a83c577038d5416112950385da096aa80c04b00fd53fe88b845ea9fb131c22f54fb8bf65102a7cc0eb01b6087aa7bc6450c0949be17f926ea9eb1274a79c431090d53c608d819702e115862b087f6a9df45d413354ed876e4382a75c54d02e5495e0ee82ef24ad53a6201840f0751539e092801d0291539606a80d30862015401a54e385ca097aa70c1d902ad11e62ba8479267d4b6e0e9811d03264b6aa6fc1ad02a553761de81c3268a048c3fb53e987664fa2a6dc84910ea04f442d54d980ce09a401580eea9af0ecc36354d589c2534e34c8678a9a31b5c8914047808e01faa67c6650cce51eaa66c4e90ace4f6c29854cb8d061a72899c633226618b29e6c5e300ae4f32a64c2930c5d531e31d8097298b1c5c3e98492a9871a6429354c18d8211ec25354bf828a4d12a5ec5890a9d475e8eb90c2a9770ef405782d4a9730f1c1fb40b980a202e2a46c67f291952de34794b58daa1ac2a59d143068552c62c385aea95f19ec29d936aa95b0ab471754aba60616b2a54c54328b9529e902869ea94b18442f154a3a19e1b32a50c583094d527e74f8e8b032a370aa4ec81929371e048955499868a525e3c488230d415256046809105a9524e1958344a8ff0eec046808f28fd521e120832b290e0d0a8fcc57923f1) (ReplayFast.packedGroup 6 0x34cc6a284950bd634f441884270f7216563e5847286af14143a88e611a8634ec2d384b100c6351c69f85950942172c68d8d2f01ea0d5c2f08d309a8f39846a185050ea234ec69581db0af612c40338ee71a8e39cc250849d1d823b4c7778ef49ce7019c02c8dcb1b7a370424a8dc9011637926a3c4890af634ac0ed86ad1dce351c24a80f3010a076c25886290bc21794739806700b23794756827b109d39ce03380591d723b447588831250649126a3cd471da534ae2bd848901ca019473f84a10b9617246da8e730d8e074469595891cf134ae03280631a5603cc01c84651d06019c73b805904ea563c2f08e749a7714143a884b11a86398403380652b06119469d95111cfe3b040ed8e911b96129424e8ef51dce3b4c777c08b00b23792748d5110912351c7698e911dcf549c751c41526193a46280910e9a8f03cc01c80671d82016413a958f1d2134ee07380d52af51656042808b1a36127469e435780c6019c699822506ae019469581db00b2474438a91e90f4e165469d918b04be09c41a88d351d1e34e269dc0e701ca018c2f2863f0c92351a3a8c0690ea234ec7784e8f8802549a69dcef31cc11bc637886a290e718fc1e3942c8ea3350c73085052a223bcc2e180690b921b1c2e580e301aa009c01180171d4634ec93a84491b8e15143a888732a7221240c38097076a215273ec3b7031134ee03180691a76019473e80f903b6019c75f85a70b0e038c02c8489092a12847778dc7011612b401c8d2d1d1e3b9c998819125ed3b9e03180691a7603e40328e7d00ce3afc07280d500b20e3c1d983b5073e0c8c7738ecf06a24d1a696c0f91a593b6e3c483489a87350c7c7953c9a873e1401380171f1e112424a8e610a0a039c06a8edb09ae172c99a8d4310fa15347454f8f9f0a39842818f8e9f87172ca884f8f81ce03548fc84d69f0b39847798edc9e5f19dc33a85309d8b1bc427a4d2d823a34b2730c5051c4f161ca084e118d3e45b41a24de581f609d416f89758f92468437b800300dd0d3e1a78802920f1b5c363840f0ba922de0349595108f4204231908e8b9f01a4031912d0b73118c23290ba8a0b16e44ba8ec5108e141445b85050b9e039406a8023002e1b1c483957f064522de42385b912ea3b142e790a1116e56642ed48c58452462a45bc5b912ea3b14423908508c64284acc846500d2019c03288b721063fa481f8f6720e603e40e6881d04ea0b7c933834b2aae428a45bc5b912ea3b14423908508c642840338065118a3d0479c85e104ea3cbc483956d1bca0ab445b49078046005cac648c58b723b14423908508c656644838067118a406c7e185e101f20734800803d04e6089492286f70df21bf48f6874b0e92081c10483f120e20644033901b2ada0efc721838f032a3e3c1d0904505ca4fda462c5b91d8a211c84284632b32241c03380fb118a3edc2f081cd1fe600f413d806f0dfa1d24103820907e20fcc8168e11076a0e7cab68f85032a389a708c0e501c6019ca6f83e51f0a0d2c95848c5908e42142318ec52066122424a88c509420a8c7088fe301163982462c84704ea16e4854958b118942a613a88b69c230b7c13a8463091212547f18e111cc2178425588391c353f8e13a80fb00723f8a850c5cf0d8d4216762884700d242a47408e950bc25594806507185460912834c2e5237140ce07380d509a53fbe1399196918b0c3c4624fe79eca03ec03480671fde388401e82ad1fc72054914806e9ecb0c1413a954a8b9f039403486d70b9e35ac7b285bd262641a27b2c0692a4e41926b5c6d701ca118c46d85bd2a4e41b246dd0712171173e07380d500ce019402c80fb11b611942318d6b04ea3f6c85c8f65217e17842e784d320223f9c24484a1007a0734ac78e6c9fb71b5c07280e300ca17042de8fe31ebe20741a5835107da42826b5d03d0b7a40da46dc06900ce35ac46d90330b7a3a526b5d0850b7a420246dc2df04ea3f6c07d86d30dae01a446d8d6b25c6207246dc46711b6566e0ec926691b71b4c46d959d11ad3f6e03480651eb216f47aa4d6ba15e17047ed48479d8a25d42dc806900c642a46d2806900c620b4a08806700ca360c6ab8daf0bc235e4acd86d70da61704a938d6b1b1e09c446d88d701fa01643419201102e433c365915909660fcc4239560ab3b20dc900559b8a0a176c36395998046005c0da81488a0b009c00b85052b2f15ec224559580c63662854c0e701aa42a426955939ac256461da8186ab1f0b7c11282ad2b1d55b606a80172ad9563e374809d089e1c1c8f4825aab1b0ef40a4558b8046005cabf5589881a4c4aac3c2712a1555ae2cc8188a15316e44ba8ec52822008c00b85b321520edc2208150a92f51bca4950a98b7225d47629411092a42a42d94d6f854e0ab46b750a9888203940118017004a05441de8f09854218ca77ec17f066e0eaa762c5b91d8a25d277bd49722553bce281953c9d8b14fca9e4eb784e64012468c8d1201d3ad633383449d530d4484d4e9580d2019c8174e81a152119c8554975920e220a2dcc5b900d23bc403485b91de625d4a88475180d23a3c3a88ea292eb01a42df8ea3004e005c8fc85990892350c2508e8f0ea306f44ba8dc68b73039c06a875108ca118c2dc8f051dfe4b7c78445b98ea2241c2dc95111d023a462f08eb49d03019c76088d184e6)))) (q (q (ReplayFast.packedGroup 6 0x1c1c8f492e304b13bbe15680989d53076c0ab4e9780d20194795900b02324cda748c09f02de01a47e1876500ce40bca8a90649cff0c3c1fc4e799f8639cea888e0b8b7e50426d4c0fb00d2019c0328f572062427413a82df2b35369e16589568ecb104ca9344a389423a021e8c0e301aa55cc968821682df027c1ab806902de3f246d38fbf07a2128c06a8017016601a40738ee70afa13447ec44a380d23b9c2518fd887a301a40328f230232019c7d9803b004e005c70580f307a21d94383809901360a8c24489571f5a491437c871b028613cc224476580d20194791811900ce3ecc8df93371faa4c7c7ec43d180d2382c07980651e4604640338fb30076039407180d5004606447bb8187071e36a47ea81d905d60d4499b92670e5209cc2118fad07a20fc418e82a3057e1d947dd4da98046038c0c3838f01ca03540348401285e3eec91d876580ce01a47d9822905ca03cc91287650df601bc92282791f5a17847ee4da7813e05bc03480672a2a3eca0b7c16f1b52027c1ab806900ce01948178f5520ca04646d34e4d89e6050a6d4cda902de027c1ab806900ce0194840902f1eaa0464a9383f108023aa490d4e4782324b026d4c16f013e0d5c07c80e301aa01a403380650046005c0c88199032640bc7aa8e551f360734058818705460e3c6d491d5058640348269245044a0b9492e4da98046038c0c3838f00ca01a47aa8067205e41946c391d904ea499c37b909b23da50bc9fd904c9b4f4b048ec4da58a0211226d0c575094d361e034802305be0bac1729061285e410a6b4d1d905be461a6b0c0e301aa008c00b81af2b2202c20b7c0e501c601a4032816f039a072c0e78f471e223d446b083fb073e0faa6b0c16f039a019403481d11eb216cca88416f81ce03540b784d68dc346fc08c882704a21b826a9d22923b1349e7b280692a960b3e1398ffc82df05bc49382ce92c3046495c492781ce035494f47198b8639ca167c357026a1c649a282cf10911c6604f835701f200ec3a386fb0e8a1c1407380d50e32249c93f809a92af005c96c49278d8a01a407280671c8e38848ec8d3f1c7d1c6607280e301aa01a40338023032206647bb8e21030e47641d983b50e3105be2d3809f06ae03e407280e301aa01a40118207041206440cc83f102de3ddc0c382cf076a0e7c72683f30e330c7471f42cf81c60644011806906ae05bc7bb81890ae216cc36385c9282105be0c880d5002e1284059409f80d2018c1ab80e501aa365404f8da702de35a438c8da50b86249c07a80fd1a4e36347398ea3059d249e2e185a71cf239ca38cc06300d21c6238ec1990e3922a604482290dbd1c7607a809a82df01a4031816f0e3354446d2416f80d2018c04f8da70b9639fa04fc0e301aa009c00b85330e3213cc29a8449115205bc04f857b043105be031806900ca14cc07180231de6220c6b0956b0a5d027e04f86c7082e08842e09410813f018c03480651aa604640338d8101c6008c2078e9723ce1c8c8e9809f1ac2061c748838f074236846c382eb04520a3a04fc06300d201946a9811923ce1c8c3828027002e1124244809f0e3a349a04fc03f02de065c04f838f05460efa454c71909e6009c00b806900c6112424485390a6a01946a98119026a03940c885831152349c01f8957124e35840e281d3077a479c3918705013603dc777495780c601a469381351ad2071c07a8e78924f14cc0d386c71c4e01a40318da90b8255044b748a9804e005c224806900c61c762508da48e33018c0348533026a038c01189610e32349c38e8d61031206c49d788748e3b018c034813512c21c64693853301aa005c38e80b301623bcc4548ef500d20194297957512ae05ac49383b50d8e105c2e082209deb01a403184a31b4922a6aba88a89de7018c0348d690326212238ec533026a21d42c093ae8e33018c03480651aa6046438c8d6103a649947684719807e018c03480651aa604640338d8101ca038c01181890fee06440a187190e3a1c84383933723ce368405e81cd074a02646b48d8705460a9c777d43b1b192586299806900ca4f1429785870b3218344aec95d0a762582768c03f032e050a748c0e300463a4274bc06300d201946a980e3004607640e98da11ac23a460d3839f030d3a0e01380170af2565a73fc06300d2369273cc06300d201946a981cd0232019c6c080e501c6016473c82070e8e1d148df872f104e4cdc1a58da107f60f941c7839f2542358273cc06900c6066469380e301aa01a40318023002e06440c99593016139de0cc92f69ceb00fc07a92f09ce717243634e618d2a182a6a3c06500c6355a6a1c34b02b934fe75193129a7b0d4440e4d3b8d2a14c2422c2ad01391d462c987a70e5514161db86c6869f016407c8843111a21141a7889286af398407380d5004e005c3a883570892140c2828d3b08ca34b477f4d3b80c6009c00b84490a06039c06a8d3f1a5b0c9c2684505802e009c1ab8e611a861ab422484fd0a0a161c03480650a621a641c443579cc2008c00b918106ad34ae032806303a2076c6a44357891214143a884b11a8639842c380e501c6035403380591a7615ec69581db06ae34f42328eff1d8e125425085cb0b923be46e88eab0d8e022c0798d2d1bca558474b8ed71dda0e7c751832327ce4cc269ec4890962019c03180591a7e) (q (ReplayFast.packedGroup 6 0xef40c348b7810e022c06a8063002e358493a84991ac51d961a593ee849f039c07280d5049d0946232803b0232019c7da8fe504a2383c2f087651f5d094612885e11f5d09460338fb500760164139822504a212747738fdf1f82022c21393ff23b11d961128273010a03cc92286f70e4246ac36d91e7089a032c12d474f813e11940af8357023214040db8159004e005c224848901f200ec0338723223a1c1437e871d00de389473582730bc238622efc4dd1d89173e1398ffe8b7b0c14033827520721784aa3415f8b7a027c0af84630b9e3a0c033903702de389c85c85df0bb61d3c3b2906c8e9f019ca8a90368bbf027c2318fdb1ad5173e2de835702be027c01d8463023204d403380590e9e210c71385cf23f2166443a889310fa19f426e86b709ea1f5c8a6854f0aa212ac21381d323ce1c8c395872f0dbe1f0422c86890bbe08b43388fb7066a4a82454c199032637e22e7c16f06ae04d472b89271d06241c2e7474f9c1616f22e7c09f08ca0d5c01d846301ca019c85f903d1cda42d446d8085084e476437b86db0bc240422dece270b7a183444645bd81ce035426b815f013e1194231806900ca173c29785872ade019c81b85e111a1057e1ab813502be16f438fc0e701c601a40328027002e14bc38f8449278a16922dec09f0b7a173c0b78e830e9e223436985db00ce018c6c180e701ca17846bc862721fa19246c788d51b611d3e0af8357026a14e48fc88748b7b0d5c0af81350b7a382c07380d509a21c7e03480650a5e55d42c3860d12ba14d429c896e8b7b04d403480650a5e161c38f85bd23f216640138017124e170caac84488e3f220c306853b1119170e09a80631a4206f4424415f86ae027c09a806302be12ac6d68e571b55057e03183570b86210c6b680671b0a05bc0af83511b461c7c0318dac8e3f073403380631b0a046498f8d9105be1b8607e91a082bf210c0e6806302320164370815f01ea36b44938d288dc3019c0318d8505be0bac6c88e8f1b45170e0318e731b590c761fc85b10fde1ec212bc6730cee0dfa0b7c06302de366407380d509ae095c244835700c605bc4938d25007e01946a88119063a359c0e692bb0e390c762e58e0a84af0d5c09a80e701aa009c00b8e5882df05bc036884e84a3035400b80b51b520a8c38f874f048906de0138017094a36920b7c09f08ca019c0b781b72046424c9228d26849f0c8498984d70b8653420dbc357007605bc03781b704421784a8e422181ce039406a931309a6135c190849f29a106de04f846501ce03540348027002e420c0db908d092a34b20dbc09f08ca05bc1ab80672052476482e9245201201947a7811900d2420c01d806f00b2022c2558427036e1c8c7e18fd3104e0734370825323a106de0328f4f00ce40a407280d500b21b7c4548251049e412c0af82bf039a076418e8fd3080e41fa0b7c09f08ca039c06a80690dee1ed40b79083212606dc2e584d10912125484684ab084e11ca0b7c6f70e421be41ab806700ca06dc12b88b71e92408c08c933720f6361c0b785bb094642420b7c35700ca3d2408c88b70e361c1401d80e3004e008c00b8221089236a427985011c92050c768819102dd088607180230912126c24e8e49013606440cb816f84423e54205816e9b0f0d5c04f80651e92046403390230dee00ec844808b084e1b6c693c5e12009095e73c81b78dee1c8437c83570076027c231813500ce019402c88431a4e095c7e78f4b204a395c41381cd0232422c2558427036d349e1ab80650dee1c847e68f49108f07342e4c11923cd06de0db86de84af039c06a84d70dfa1d241ab80650b4e17242e185b70d8e095c78f8f4d03a2081c0cc81931bba3584787425786ae1bdc390811904ae3f44251c1db23cd095e7238356836f095c3e4416fa9ae061a04fc09f00d206dc0b78fc32101087690886a2813f027c03481b702de39cc42341b782de027c1ab813501ce03540348027002e1d9474881b720ce119c832906b1cb201a47798e3f01e6019c80b8489043a1be492285e11ff90876079806900ca3cf403390170076008c382809b013a17840c881971a4e3ff47c582ab1b0e410c8cb942f06a241820dbce9102de0d5c04f803b00d2035400b80fb1bbe046410e84a31de63a5413a82df23b21be438d874b0bc240341129197069636a42528245054602c40db86c7082e4aba6d4c0d5004e005c059844903223932251c06901ce035400b84a31d02134493a90f4843b377c08c80fb026a039c07180d500d2019c02c8e531d02395472b8da908ce40d485382df23b21bdc37c87210e0a4cdc84f8403043a3bd48584da981f6039c07180d500d2019c02c90311b52429416f91d908061bdc37c8705043a3bd48574e57804e005c24a90e9278a112272ace5b08ce395a729cddf0eca00ec0348e531d2a09d48ec86f90e96178480691f11ca9394e09a80e701aa009c00b8e531cb313448fc84489ca7394c2f08d269ca7125424480fb007601bc37b86f90e421c142f08fe705be39648808e529cb301a4012809b013a065c42282a3054e3a5c7be913d1fed394e03480591cb2394c77ac1db2869377e07d803b00d2019c0328f351eae09d42338f5500de3d6c37c87051de6377c8198489013a0ab42f08f2a9de7039c06a80172376128493a4779844a0b7c3bc8eef07e2) (ReplayFast.packedGroup 6 0x7c42d246db8452538a336ce511f31186609e89cf0a72276a2f7c8a9289e3de22e7c6130c422c5a2dcc5b9105917366d785b98b723a02226c0390899158609885608b7b1c9c0ae45bb844a0bac12c459389c615a20a9c1eb02a511ce341917d0d9511c61f783ed07660eba230c5f329f91136079940b00dd0f9609885650fed0b3eaa48275059d0f462609252874304a48c8435788fe18b21a7c12106c2059a128c6950c09093e14c82d0845b18fc366883d0f1e1fec1ac866d0bdd08861798268836f48e40b9416f8586057e02880b0813f0864a68821680b317b4a81401780ca005c033815f013e0d5c02c84631e723d7c11095151e8101660328063026a35642308d571aba249c1108d1d1a9e1c7ca08806500c616fc2d98d490bc206646a58849055a0ef442a401782be05bc116825100b2019407380d5004e005c0db84d11e4a11244ae8d1e836f039c06a84d7036e01944b78f24836f038c06a80650b06127c10c8f2480b308b4032815f02de027c1ab8067069e00ec232824f091201640db95111e6e378c773871d1aa63cfa0dbc6c10aea556424f848900ce019479b8f631bc63c4c24d85e1010a1c7408d8f5d11aa3cb202cc24f036e039c06a84d7091203e403280e701c6019c02c8f37093a3b9c7ae8f3f011612ac21382df23b21bdc3da87c908e207442a485a51ec1093e07c84650076019407380d500ce009c00b84d11e6e3d8c22485010bc23b9c7968f3f04e6089492286f90e0a1d2c127824525ae378a1cfc583038d0d3e031815f00ca08b4a888d5684a305bc116953b00ca018c0af809f06ae039c06a82511a92355c26889270912125468e8d55007e12ac213871d0e061ed42394251aa761b14032806700761194a888f631e6e178479682731e4a03e492286f70df21c1412891ab00ca019c79b822505be096c226824f1bc63584789808702361b6a127c1991ddd08b60af816f013e0d5c116834f0e32119401d85b70b960394071806700ca0e8406580bd07a2072c0e781d11ed63c5c7a98f3b049e17841cf83fb07ca3d0c798834b04ea465a1e8c0bd00ca038c03380231e363ca479389270d5a093c2f081d703ba375478e8f191e1a3c8413a839f030e06443bc43a1807616dc2e5806500ce01641d08f1b1e4e249c12784b11baa3c7404280f304ea0b7c8da43a18b6e03e41e883a100ca019c02c8927092a375c6f38de1049e12c40458d691bb50f4607c803b0b4e39dc24483a1804e005c193434f845a0194031815f0e32249c1d08d1d00ca018c0af822d013e172c2db8d5b1a5612c46a48357007e03d40cc806300ca019c6a68059049e353c16f870d0e0a3bbc04c8d4b0546255a116c15f1a8e3a0c0af806502de08b4128cee71e7d08b60af806500ce545479b415f82be14cc0b7822d0c221ab4446957102be05bc11686ad0a6601a403282511106151cabb84fd10421fbc2d583890b0e4eea128c5a704a203e41ab815f02de08b435681cd0232479c8df874704120fc41c6425182be05bc11686ad0c2214cc034806704a20d3c44685e10d2a183c42786a30c7a207c3e286ef08d6196413a827b1f550d3e0b7815f045a3f0c2f0834f0c22039442790fd0b7a173caa3434f82de08b40af85e11f861ab4308853301ca019c031846b1b0635e43e2881f21fa1a8c6c7827111ad09460b7815f04a23f0c11686ad0c2214cc07280e301aa009444688870d0a1a7440c882110461e043f787b3069e3a0c2e686c7081e085c1e88869077a0edc42a82a110b60fe415282ad1c6909460af816f045a1ab43088533013e0d5c09a8027002e223444386850d3a206440f88210fb21f143f7846b069e3a0c8fc832704a221d424a933510fa113e26e84f4869f14cc2d88882845b057c116854102de057c11686a5069e14cc034806510ea150c441860d0b0e14c426d84f50fb21fd42d8422d90860d3c0af853306ae046404f8027002e223433d874f0892151c6c386a1103e205c3e288930d6e34b4a898887089a113c30c846b007608b40ed81d92b3908b62d3806700b2479c391872b0f4e1b7c2dd8fc3092a16dc7dc8feb1fc208b42a585928b7701a4033806520723f9411685bb09b614c2696c88d0e9e361c0af85330a8e3a0c35088190f020d3c34a85e3110e368c30c87190d8e17347f2474f869e057c2998d2d110655dc2e1c8210fde16c21a7c15f1ada169c2e18547088235b40af85330b8655dc41087ef103e1f14446867b0b4e151c27e81cd013e039c06a806900ce019426885ab0b0e12c429895690d32221c44986190d6e11ac1a790388b8735b42d3835703ea057c299816f00d2019401380170d4a1aac30685870a8214c422488750bc6136c27484f52ab21f7c3c48da30d8e127c0db874f0b85368e11f835729b60edc42d4d6d82be220c2a18357110607340af85330232027c4468d2d10ea479c39587a71b0e35b435084b10bbe164a6c3c6810d0a544c4434d6d82be0d5c4468843039a14cc08c809f00d2019c350881f102e1f14867889322b21b2c31e84b305de18248d0888701f2179c2354d6b89b613d2696c8db06ad34a601f8e769a430894ac34d1f8a021b1a4b7c6c712bb105cab948db826a47e246ac703084e1b6a468d3030b6122de2b181888dc3073437043a1810e021404480e501c6018c0118025116e347c69183a10542))) (q (ReplayFast.packedGroup 6 0x4762986c01d00661122981c665206146568ca8789068619ac333936aa5ef1374a3252f1861e422a971c5370a72286a96cc639215d4b5e34586cca5a30c3415a422d8d1608b2620cc410a6a3082960c32b0d0e0d62951d2a321e52f969608c96979b0c2c1fa4bcb97962f3c5f8853517c92f2e5e68da30a762f2a5e6cbcd0a722f82960c53b190d4aee6188539183d4ae65218a1f0a6a28d2437c01710dd0086047802124dd4ad65c3830d16554abe92983a8a5431a0c343868518894a7e7078678a4ff078c0e052758c3e188456e4da58cf63692937c3ab075a02449295265811e02441d6525d81a6037410f9314a4a70cf419f8034a477023c04681c4a473087c0e151378cfe44da916c1c1038a040c10f519590464de20a1c143232a081a914c6832931486630f86a2a3e3189c35a51d98d32216a8eac329068546f6a9886cca37709041a151b9a83648028d4cf49078e54c2854c2872151465e09e8ddea30343043b887af07e945f629d861f1c7d45b61209004a2ab187c3fd4fb38d0e3eca838c6b920e1453e3f887ab07f144b619e86789e8313847a0511f85c61dda72cce590cc619aca4c510f840216b286fc533278942fe33f873b0e82450c35f866b068942ee12380349e8315047a050b18ce642c272cc67b1cb142d633d936aa163098c30750af8cf64dd2854c3c10759429e19b94d4a14b04d40cf50a3826a524a72ccfb30dca199c72c4ac39f661a1456150a1866e0f841d4509f840252e284ec67f1fcd426e1e390e6a1230c2c873508d866e1a4c33c508b8dda1a7a844c3c725d1405e1829016a10b04f49c850838f12419a838c4dd206141ae8a190678cce0d0a832c2011e454186a3c84fa9bcf08fc6f3504d83ea4dfa825c6851745410e35b86831f6540f619b90358d2e0dea819c4e9298515962b28678a06319f4a2c4f8b9f16139a816c2410691405e0fa83f8a02308044eb500b8a6e3eca802c32b0685255e2bb83b712ad3b6e76d86be9fd70ecc9f14491812e12427f3d3cb0d7d3f8e1d9833707ae0eaa7f0d0db05753f7e29b8fdd827a3ca27edc04f01653f661958fbe9fab080495b4fd3860a0b427e8c5371e53533c7944f23878e3c8a7e4c66f09f13f0e8b6869c9f830f041fa4fbf847e0d0a7ddc16927113ee627881850ad13ede3c387890fba1afc33484f89f6b375427c4fb38cfe4daa7d7d3c909f53eb695a88409f5730bc1e38cd29f370cdc1f183a89f1f44a41d481e903113e2e19595549be702140438dfd1be63c8404380851112512c2f68dea9f0b1a5433c4f7d812613942838431028a00d27bbc0eb07d93dae33291589ecb1e5c34193669ec70ee49f14f61a66617527afc017128d251600b89449ebb005c4984f5b82d64dba7acc2fb03d20faa7abc7e5273d3d56018801f029d3d4e8fb947709e93d4601787f69e9f07d41fb4f4d89d600d27a5d22d0d413d2634583c70d993d1e34a85269e871a543074f418d22149a79fd15525d93cf635d8f3b8cfe519a79cc3c52402452c9764f37a25645b49004e739ce620f279ad1570d993cc630f869c9e5b18fc30988029e57079c09481889e531a846ebc8190f021f646eb4f278a6651ea792c11109ad3c8e3c194929ca31adc7284eb58fe21b9440c91431d6a1a7a790c6271e31378e6f184f69e3f04f41a44f1da79213e278dc6892a6d3c6634786049e2f450c1a44f018c9a3c02789c13d13293c4621c80310d2214c4959833702cd3c3e26e94bc9dc304f47704f0d806a0cfc2e6c4ed0cf116e62dc85cc9df3137477c93629dff14cc2974ef9a29e13d277ac1290a613bce09e89849ddf058c772c4ed02653b86100949327d60fe2768d1430fcd3a5e0ef84209d2b14dc27d4e9186360b62747c0e9043d3a0e9b7915523ed20de41b86a09d031f7c3c494929cf34e142734e779db23b943648ee09ce7206c9004e6b8f2e39668a183449caf19ec33e8be49cab18fca164e5383be03ba728c7f110324802726c05d2379391e09e898e9c7f1adc3f88819299523f600b88fc9c6b0c4c9e94e2785e20c92707c6950c51382e09e8de6914b005c4524de789f6378ea3b83489bbf08040cd4ddd827a08047534ddba43a1b326ebc4f71bab19bc1a24db18d764dda6d5c67d027a4f626d4c6b70d064daa6d2d20b0d45368e29b89da9b0f08044684d6d8afa53726b4c1d12431358635d91a89a5303d46944d5d80be50c26adc0f9040d35660ed911e8f4b0bac3d24845808221126abc1d729d5355625994369aa70bd4a154d4f807e4d2a144c2e70511353625588348b2f07742cb483180c220c21f4c67b07d125762bb895c90eb15cc43a48438472210a1e8c1eb07a122de0f588b682df04140b7471d807e1c726a5c1ed24dd35261e388009a8f07c494a4d2d820e49d2695c5772715347e0949338904f0174413481581e620522b0c1eb0ac1347636994a88bb307ac2ec4b1785f2437a4b7c5ed0db925760bf856a92af05fc493c5690cee0eba46bc08701124dba46ac4c911270bf4077488d8d6e1c5a443c6b70d7225b2441c67f0d761c5a43ec81b0d3d21d60bf859290d308c4133485b866e0dda42ac1f5060a1092424c2f304d91eee3dd8001001a4d0a421c35f04d520b6118826a8ff7196ca0c86a28f6b03ec36e47a78cee0dea3bcc40328251d3e15292988dbb4d4c36e471f8992) (q (ReplayFast.packedGroup 6 0x425683e90950d924262610c11d0dc1307e0bc8568983b307460f85371841575631d8b24a987151ca6155d38d2e5636adb867898ab563462a55d1878a2feaae7c03b00e1565608c81cd234153fe21794feaa372bdc58283c3161d49261208e8295f32be49248aea9ae756546b9951b1fd95736120828298b714ec62d55cb848247daae4c37b025a19e2ae3c1f10a5d5716595844f1661570e06c80d707d557061b0852cab7f1a642e655bd8c6648bc2f1536b8cf64a849b555b7867256da95fc051257d56ee1b08678ab7303ac22f45178a2e4c9aad6c4e926b95656ad69594804f009c31755b7867600d257cc3c7079a2be2adac30104d156ce50b85371435504634194109bcb017c6f24c5598aa0f3460b55b182fa15b2ad7c3c522b248741cb55ad84f609c46be55ab9b3a417413a9028ab531a64276833b0cf1569e2c084e5006a0514283559b8b0e39ca65eccbd2b3628daad2cc7523ee2f9aad1d4c30d3219dc1bb4ddb878a376c1cb55a18c6e36c633f8db09883310461a559f8a6e2ffa5f2cbe51916326c29a8ca497cb2f9429c8537191132f665e8cdb0a6a3392acdc5390a6e32eaac3cf492b0e1b32accc3c50725565e1e18a02ab2b4054a8d8d88ab270d0495947bb80c21eeaac8c055029d563e62683cd181d56361e39587878a301aac1cc3718ea431c64e556d82ca4eeaab4cca10b123292ab2c57d2645550e31b8c62aa2704940938678a8cf078c1f553abaaca405413c8d88a6bb15dc2b3522d865a0cac6014f5fa91648024bbd4671e91009e4bb85e3048e015c3198431004e130c04983bd1ebe15dcaa186c70db24d7432480e501d200d40be86910cf20494916535d8aee1a3c32395130cf200d40929509025e07142b481e526b94de618995329ebf10c42618093077a121ca7a858329760bdc19280d5021e00d49f38123038525de2f08f5e928f05940f949458cf204ac2964931878a3952491c3132ae124462c49378804f18cc261809312363d7c12382492ad224440138431090e248c34b86472a26560a491c4310986121caa1857d2755009e31984c31ebe246cab489110492091c31e861112ee19242f983bd0afa4c8c0498027128a248c24295829247251434b80932b0e121a013c093004e1214ac18017128e24c4ab68922ab0715f41de820d006a560c0be958b8146070a013c6970126121c0139587887255e46b6c20d01de028c6b655838afa03bc0bc859b006a55fe2788568aaf714e45f355798b3e05942984977877a15f49918976aaef55e440355718c6e4f4aab6c3c507d155a605794bb09020bdc19280d7042635b27afc3bd05ae0b4405187249223246c1de857d264618cc2618093048e09244888431090e3d7caa1c4c3012619cc278803501ca544c3244f5faa86191c34a8f5eaacb09dc1408d7c9ebf15f433c951306820834a8449118986024c7af84852aca19cc278803500ce01a407280170c9225144a3891112460f3486a5565890a15f426180932a86191c2f8867906825424011820caa8715f426193ab81261924072803502fa4eaa7afc4c3090e00c421c83410cf217c431449278c6e521248dc3bd053218bc48d8f5f02fe15dc49383ad060607c497e4f5f853218bc31984c31ebe53ca89dc31326a93d7e48d82990c66024c31783bd015e160c22294bb08fe0b5c17b8247064a0354087803502f6070a739ce732acd25de323862892a3167c2e9491b853218bc31984c3012618f41de93e92aca55a433a956b2ada55c40bf8577124e550c1d68f630b0e443497a95130c22246c2998f5e923725dc4a8891b0d1644eaab8d56d053218cc31784c32aca0ef49f48093090e009c97d83ad02ee03bc18c82d5036206947b1956f8712106a89dc637227555b614c86330c5e130cab295690cea024c1de80af088a52ec23f82d724a643e42f095129ebf559431e83bd02fe15dc49383ad0b0e443497a95130c2211cc7af52fb87b24beaaa1d565077a05fc2bb8927075a550c886556b8afa5342ab4c093077a44a41d4817702fe0f640778027090e53b420494baaacb0ef4051831b05a955864de85391371556634a8606aaaf14b49858526aaab05fc2b6554b81b2035c1f655498b0e3522aa3c6970c0d55061e383f4aa7b0e0c358553b8b3234aaa9cd52f0d991bd61e386f51ca9132e26684cb01dd54de2c08506aa4f0caca8a8fb2aa3b02540e355158a66537428355118cde154241bc683106d540e195868b0ff953be3b687aaa9d713ac7c254e38b1228f2a51d14d284141ae83586e4a6ff4dfc3bf4805a9462012670cc39078e3382a6fc0ab073d537609a9136a9b715049d754cb8cca1542a54c7f10f5639faa3ccd4928cf455c80254658cfe1b3c3339136901f203c32d5459861e4324a27d40b07e950ee12a9038a86f04240e35431a7d60d12964c069259150b6295852d098a1692a15c30129dd504e02b824aa8231a8486886cca8171bbc3d753ff8222087c9fdc0eb09a94fde1898b60a7c318845854da98cf636a29e5c30f061a2c2a9e4c30d0ca94e4626d8f84a717188418687fa8caf0c3c32b537fa29a15429bcc53526ef4574227537586262b4205ac0b526cf01440e2535386c60ea29a5c3af27c20eaa9a1c30f0ca94ce63f8883b0da14cde2748678a62b090459744d989b21a8205ac1c1038a040c05a51d987ae) (ReplayFast.packedGroup 6 0x4a046ab56fb89d215bab4cc03300620d029acc03109de4d64b4c8566867f0ed416182f5075e07a4077418580620a6419f937d0c6644a42618185090d5be614c83b5049e5bde16b96f5820a02caa9cc3c52a72576ab79c331026e0d12b78c3c52cb6576a96ec4c325b95bbe2c393a0addb2724b75c9e7027a2602b74c1e327715b9e08c815a845708941158342adcb1a1ca379004adc705fc7f156e1a5064d32b6fc2150ba95b7614c93e8adb712849ab56d983b21722b6bc68727095b5608281c6ada71a5c1bf56d1a41257322ecc3a70bb219e27e9c3c3218e0fd41438fd2a1cf1aec8735325877a4c92b67c1530acd5b3614a9128a01b35e4231900cad971ae43725655ab7e00d24aec48112b951ae1e686870c365954a3592009c8707ac72156c989d24aeab2ac2552ca90cbe1978344ad8f016c07d82dd233d0096019802b004a00741db92ae8ef73fdc13d877aad8b138cb4256c38ae61b1ab60c5892acd5afe0cc803f01ea026431d871c828704640e68142ad7b15c42be8188ad774ebc02a912ead7301548fc56b7879a0ccc1c945658aca0ebab52c687290137be33e867f13a532ae65596a51bdd4bfe1568013000e4bfc3a9563f8246049c2b44deb81220bf4b1f4cab833237ba629c199032637aa12ec2eb04b930566558c53079a30524b7c4b312dd5ad62098724a2cf431c1e19166a9971624867914d29961b2aa97d52f29713a6e2e881110ba93a4e33e87f09c0f381c6de4e879b9a3a4c0ca8ea69c0f3a1c0ca8e9a9bdf381c0c98deead4b065c7b95651aca2196a7fec63927a53fde01e96a49c370a0403b4d71807a01c26b7c0951c3635bc6b884631ff935be1538d6f08c63fdab59c2752c955ac6136826906d245d2b57c03901315ab61dd81c2ad57510c15056a9898253ca782c46308ca3c123bdc77b062d5a9ea898148ad4b09ec03756a3807201c2b50c0d701d6134ab4fc09713895a7629990b4ad370ccc1ca569983d6061aa32c6b728c937b604480871bd91d866e08dbb0ec236faac9c0330062564a93ec1cd24fa055ab4bc1950082026ab4ac3bd2ac95a4e11b82f904cd5a46084821ead1f4d84229968d801a004c8c555319caa0c4ca98568b942629141008994ad130bdc92f90f8ad0f12d42d5568589024d62b41c30104d95a061d985690ada130421892fb24dd59163699644acff0a1c318567d8cee19d4295567b938214dc4de56798c7e184ca4748038c7a200ab3bc4850acd59d6276852c9ca319ec7285673a2a215423dac2df0f693dd63458f7510014cb60ef8186837306e499656718356062292cc05b24b159be8ba826aacdb17ec877411b8076046c0c980f902e258bc038566b83b61722927c10d00c607c4927566981220be4077534d8956109c2284d5b8236072c0b8440b8b5207446ad43ff88160ffc36348278e3a4d344135667820e12dc24c80b3003e121ab2dd65b0f55164e2b98592accb03ec03951d78c6e475a914c32d2451598e8ab912aacc30f0cb2b565f876e0eaab2ec46d0c59596e3ca9656acb304f4a49411f823e046427b5657865a0e52b2ac33306b1594e0b48810a27f160489f5651a8321a7ab27c33307860d629b8c3b526e146e6310830d0c7246e2b26c6012b6959163489644aaab15dcaaa424f876a093a422c0f71089353e07a8d4eac2715c4b09557f8aee55fab03c6b72c0d466e177919aa3f719ec8fd5161839645829a3c1cf268d4c660839318a5ab0b9496a558180ba56028e6c5ed2872473412e564b8eae1bf4037800504b5592604391a29f5f19f47d7564786360c64077414b80aa44d40a556458a861abab21c13d2255590602a8448ac7f04448f7563da2e245168a2912aa70b4e1434f5431a862576ab1dc58910013a460518e90ac73014402a81bcac6f57bc1905239811e023491c5635811e024c2b6563382c614b4af0852aab7f56dcadf56318cee4ee2099c6730cea04ca97ec675285900861db808f0122037406f92fd00414d762bb935cac5f1cbc37c562d877608549a2562b8b0e1752b14c3c513bd4d769ae856d267e07ac0775627896e1342620c6970c15307660e8c40ac4b4e540f181e90385588e12385e29d1f0364747562183be1fdab0fc1c70386048ca0655ddabba32b2b0ed01d04e6364ab0dc03502f649bab0cd3fb0b49585e34c92b2ac2b1664b0981a70ba9584e2cc9388ac232b7429d8ae4ac1f0cb4afd55d984825762b06c2a507e9582e2cc85d4ac131aec5db56078d721aec63e56058cce4562b01c6950b9958060478091075d57fe1e295d8abcf4c545f554ad8d86071a7fad041295a3fd27a8cf51054148e606980dd2471411604995e69ff316941e88e4383e20eaa70dce1b208a390c15590009c37386c15282ad1c6d386e70d82a71ff157f61e383c5168957ee1e28394abf30e341bb55f787862e9aafad5b72be555fe0be957eabe713a4a6955f18ece15aaaf7c2f105ee18baaf6c2f1054157ae06c82a0a7f7035c9fd55bd8bc6015cade5413846a504aaf4c1e90fed4d6e017935aabcf10c401a55e5890e13042974c5b98b6317c29c8c6e98b714dc62d4e3f8cf638fa95dc439090d307695d853b18391e0e3c183429caf19fc72b55e385fe09a2af0c4c508bd577e34593b2abbb32141e18c46abb70f141fb55d9979a4fac8fb55d7890a18b284cc3911339))))) (q (q (q (ReplayFast.packedGroup 6 0xf0468d82312b0202246dd803d00b6072407c806f236a1bf437f87490efa1d3c6e095892482373c6e881ef03e636d2ac4c1c90b5212c46e382090c020fc4b4455819b7609fc13d919b9ba249046e04e4d8fda1ef241cc4b3096a371c2868dce8f77466c6e040798696035c07482672d2608c46df8dbb01120ba43dd95ab00f2346a3ddc34b2d2636fc174808901d2099c1188dbb003a09b406b807d1a3607cc41c8dd1096617ec6e344fd83e6374468d80f91b8a072407580d701d2016c3dd834b10d2099cb49826d1b8636ec00e8033047236fc2fd85f90bea09ec33c8dc71ba63704259975f0df635c42318dcd1b9613f498995890892105486c84d68f7707cc6e88d1b01f23714074870f1b7609ec6e092411ba60bbc3dd8dc70bf609a4a258dbf2c5202246e784b51c99490606b80e90bea4c1c192944b2ead1eee0e482ef0966560472680890ec300346df84590bca512a387c1f30bc237420f9cd1b01f2371407480e301ba07cc6e98761248209fc6dd8dc3046221a4a2387bb06d20d7c1a585e51b8e19e4232870f1b9e07ac6db91af0e5644743e086fd27f201c4278800708a65c866e584ab280d49063b081f31ba6346c07c8dc5039203a402d92410696481c6dd803d2d06099cb49806f0c02088c6df86f70df6371c173975f23da12c46e781eb2e4236da920cd1b01f20724bb98dbb007a4904037577383e6374c68d80f91b8a1eec6e384650e1e01dc6e786f703d656fe39091c5a35e36da3b0c1f31ba6346c07c8dc5039203ac0748dc107e60a04775834b238a108c3be934925320e3c1518b170c9236fc30083911b8e1d846db870f03d6373a775cd1b050237141f982e101f221a46dd803d0ef60a946df90d7218a371c2f2862b1dd637220f9d7731a3603e40f98db703d65e1407480e301ba56fc13f8dbb1b8608c4434836906be19e409893f8ab7f373c25a95bf0696481c6dd88392f075a4c0448dbeab7f37146e780f903924714211919a8f7703a430094408e1f03e40e480d701d2119425887bb05c20b9c6e08dbf057e0c820f9d7850392346c04381f31b8e179c25984650dc6047413f82311b7507ce0fa815502d207ccb14978501d2346c08e84af1b925e0c21a80e901c651a443480572b7e411208ec11d010e0724074870eaf0b03a468d80bf05d20bbc1718dbf1b8a370411b81ed03d236d46db977f2f0736ec01e827f25625e061a58266aeff481c1f19424ab57078c0f88db92b56373abbec2dd2ef75dac6e0574dae9a36fabbcd6931b7d5dde3de911d02b95dd68bc8dcaaee7193c6e0577183b201741a891c723a247948f4800f04bd471e004800b238d5dbe16d82f305ea36f46e2822906a25db612f8727235d0dbe6da836f1b895dae0898dcaa483466492052c382ce36d2912c2dd054a1dec9619224a683076c0eb81d11b6a36dc9a08db8a387470c6dd57698022004c8f3872704b55d9e3de87bf223a464c8f3810b801e096a031c063021603babb2c4631b9616dc6e65763871e06440c35761839e0b843e4575f81120b9c8e8527785be0b946e092771b7d5d761398dc306ce36f29fcd2b327f15d6e2888dccaeb30a946df575787720b5a927c4b1249e373abaac4131b855d4e1b38dc2aea301d413c827f1b7a5d3e4348dbaae9b5a4cba5c3631b85231604488c4ae9336fc9f78db6ae8f09c413a8dbb1a365d169558dcaae8717b425991cf23d2114c0098058a49f12ac6e48dcb0126493aba0cdb50a42373a1d0c3a11b85499e9338db4ae7f1de46e1573d84f636eab9dc1ed02ce144400d8dcd08c65ce66e5807b80f6346a3bcd7391b7206fc0948db703aa3714a078778ae73072c68f8db6ae6f4ea4b2b55fd859a4afaad9c5f10cf1527e1de80a3038d4b8e5e693eb23754ae695c8cabab66320e971853b146131164c5898f0a6e264a60accab293d301660a8c83078631125aacc15078e0f1460245138a26142433c4b47abfa2d1c5aa83cd16d557f6afe8b5307862d7ab14c5190a3e45d2acbd5f12b2e284aaf8d62913e1577662a95dcab3f3154b9b83c52be20f1cacf5737ab1e14dc60983cd18a15cd664e8ca70a6e32b2b99c0f9040944a61da9128ae6314dc5e08537027a2a82b97cc9b154604f45e2572dae2a28da292c5250cf15caeadb93b8ae530594b93c6990a555c964de897d027a26c260fc577183d5c8e6558e9eae430e44147571f803e117aa30c0f328c15c7602a8150ae3726644d2813d12f55c66a25944705ad5c5e1c693b8ab5712d441c5129a25207a41d453aba75656aab14d62913c15c5678989dcabe30f141e38c02aa4326a44cf820112f552462d295f101dd3b1ea9094911a8a09d47635713825e061aa48d49104ee34caae8c3c72ba15c4661b8c7507863272b87c6910a821abab86c63b05755c2e24d85592d513f2609e8fc9226d439e1e290e6ae1308048b8570789c23e128a5c13d226d3a1e273914b218d17be2f78e86ae0b19ec8a7552faa5e3522af8c0e101ba024c04795f0a4731b043619238ae07023404886c305ad524613c82811d7150c615582a71d6150761d996009ee345442aa4f6d8c72507274cc32d2861381674e8e05032e3dc2742d4911d0937fe6ff8f6d032e3a62b80c3372c015bfe048808f066e44a2700c1971c013f9e11f8fe6adfb138429f852ca503065410348319062) (ReplayFast.packedGroup 6 0x4aac6e385ed1aaa1164009842b0852097c1a9834d2a02370c3388d1b102e118c232869d1b9a37443568a46a55700c498b8dcaa51f1a5493bc12d24e304ac33c5131825604a425a84b31b9e44c46e35241aea64902301c6030cf149566e58113021a370468d84651c3547bead491ef05b649060178266a3df008c6de8dcb238b0bb46e98005097a49da8d1d3111aad0e860ed81d703ba36d46db83a11b8942c619c90b127e9462e25984af1b96371c6e480931049069e6e281dd039e373c6dc810f1b8a07646da81d51b6e04a40e78db9000a1de4209927106c2087c0d383a90b321fda03ac2f100e943f613a9664a133044c04047bb85ee47ba3d2c271255636ea321c0f900e117e631e8dc321fa0bc431745bda51e370a2ddc2e905150f4e6e0836d9ba207be3278dd283db0d442de825c8393464c36d4005800a372a08ec2eb2ee1038e2f08dba81bb02240458ac91b7d01e6258811d1b8d001600285f91a35001606e8dc503c607b40f48db91b6a500c002806da23a0562002c0051ba203746e281f11b9e07a40f18db901f2038c6e3811d1b6e021c0368dbd00be072437e92451b7601e48cf411d896a12b46e983d31b9101e60368dbd01d20b9416f807881c703746e281e91b6e021c0f18db901f207c46e781ed1b6a500c0368dbd039203a425884a31bca468c88e8dc105ca1bf46df924500ea36ea06ec0051ba201b46de81c901d6035c07482eb01ba36d40f381ef03c236dc6e78db9010e03e40718dc106da16ec3a1811c8b7701b46de805f039250d43e48dc9096a12c46e98dc707a710d4230436d87e24c4a071c0dd1b6a07846dc80f900da36f40e480eb01ae09d41f980e3023b08242d384d681c703746da81e11b7203e40f38db7010e07bc6e7806d1b7a0bac02f81c90e861d243e4964b096217943dd8dc681bb01b46de8351039205740368dbd06a20bac0e480eb01d21ca488e84232326037413982751b7637046e1932b262643f415f83f11b7236fc1e980f9011208a436d86430bca43e46e940dd80da36f41a881c901d255f42dd927901f636ec03ccdbf1b8201d615f932a800b01b46de827901ba03e46dc81e103be078c6da8db71b8a0d4403c87a50e52447400291930dfa01d42f2825c81bb47140368dbd04f2072406e8dc70bd61194b4782eb1b8a0db48cc807681bb49046e4808b00da36f413c90991b9e47140e480e301ba49546e6811d248a01bc6dd8037000a10bc87886950a12179433c918b2a16494c1728dc1284a36fa08ec08b00da36f402f81c901d6035c37b86fd0df61c8439694350e92357417282df1b8a078c0f681e9023a36e46da8db709ae500c2a685a702e6459c104525580da36f413c90991b9e119c03b86f70df61c846ae836d1b89490607580d721f547160368dbd04f203ac06b80c12132373c256919b9b9243ee24a84d2a13301b46de81c903de07c46da957d1b892b263158dc88f7712b49ed8dc88e1f03f407d8db92552346a1b6c1c903da07a49588db4847303ec7fb407580ea11940f9cdcb02c343c46e3407983c2077c03c411d83da07a403cd1c51b6901b603c806d1a365d4ca87406d823a01e40f08db901f2079c6db81ed1b8a01b406b80e900de1bdc37f91ed0efa05841339693044608c46df8dbb0e9e0a2492a8dc082c35d4c03c411d80f203a407180dd007a36ec118826904ce1a5c1b6816127f101e60368db50472374c2fc8d1b03e601e408e41f39b6a01b40e480e91a36047407c81f31b9a057488e86fd00ee01bc2338463007a37446e394fb1b7508e6ac080d7003a01f411c8db503e649046e64239846208dc6df823900da035c6dc81df03c636dc1d88dc51b860e44b5a8dbf1b76370416982a5159104766dc81e31b8a07946e781df1b6e03a438782672b020d2c6e991af096a0bbc394811d084603ec3dd470f9b72078c6e281df1b6e01b411c8237213236fa0f9cd1b00da03e43878dd32b0208c411b8dbb1b7e00f403786f70dfe1c843be90fb1b8a07cc3a7919aa1f7072487d52b1a806479a387cd1b01f201b40e4883900f24ac40008003007a47946dd82e305d21c3c6e0977f1b7d4ac6036807901f20724958806f00125122958c05b00da072407c8079256246d46db82ef03d23712a87c0d701d2543a036c5f900d943ee8f381e9280517e606b808089fb12cc6e9406d81d2346c036944104da36ec13d975d1b8236d427e93131b9501b687d8dd11a36016c0e480d701d217d42fd85f91ba6371c259806d1b6a07b40f381e11b8a36dc6dc82ef010e03e438691d32b12099cb4982231b7e0a24151830d06423702ac4c0e301ba098cbae836d02c24fe46dd406da1f637442fa8dd30bf6371c2598d1b00da346c06b80e904ce08c46dd827b1b820c9427ecd1b1b8609ec6e08413080213f46dc406d9b8e374c2f281c90696057439587c108ae1164036800d0022479417782e92e9a371287dcd1b01ae03a413f82811b76370c6e0886906ce0d8c6da81f321f636e2ac0c0e904d217d46e8964d1b8e099c1a585e50392540468d84652b02373c25897531b6a5ddc22b558183de07c40f28db503e636e2945c1ed2b8d490668d81c9046236ec01e9581248237140f181ed03d236e46da940301f24a2a920cd1b0462560411b8dbf04720f049208db903be36dc84cc3b12131490611b8dbf05ce)) (q (ReplayFast.packedGroup 6 0x371c1108dbd0bda07546da8117004600a4002837300b203c4387828901de372c6e08351097612dc6e28dc31b9e372420092d31061016603d8dc7096608846de85ed03aa36d40e9808700ba47bc389871523261f042928dc12e8e0162292c1d51b6a08846de83d31b860d446e28373000a44621e9c07b0e62371a1b9c07b1b8e12cc1108dbd0bda07546da81d3010e47bc08b834b23ca0a2603d8dc703aa36d408b80230052001407880ef1b9612ec25b8dcf1ab23722110c02f07a60a2438782211b810a260b483d3051200bc1b9870a851301ec6e381d5005e12cc6e98301051209ba1e9c02f07a60bfcba5826687a707540b48133005e0f4c3878dcb1b82483c179909926260cec1bc8d1b082603e46dc43d387a637442fa852500f6371c6e9873189661c2e0ea8db5010e074c302c11723de4792292c34b0e690f4e0b4807b1b8e07546da80230052001430883d306020d4c29284a901de372ca079255022604346dc86f71b821c848d7834b1dd514960ea807b02d218441e9830106a636d40e9808700ba47bc8cf911d0a4a46ba1e9c1330c0901ee3b48d1b2556179403d834b03aa36d48f78031004600a41e98dbd06a237146e18731017a076c0e681d31b9e36e46db84c5080604bc09893ef1aa636fc6e0822904ea096c8d586f700ee446c286870b1ba11cc60ea8db500f60f4c6de8dc306a237143b48d1b0e624aac2f2834b23de001441a8e4d1b82446620083ec9c9b07546da87691a364aac2f291ef022e1c3c13a92c52c9520d617a82fb1b8236fc387827511890f4e955807b069600bc30085fb241e0f4a3b4c01b00fd1cc600d87312e711cd6b49862e8e631cc425492ab00f60d2c0ea8db5005200bc002873501b21da46e8828104f237049368dbc8ed317ec6de835104ea37146e087791b951cd600282671b7a09e413a8dd11b8217cc8c58dd28e631cc406080cd255617940ea8db523de045c03b91e7223a592c6de86010bf6374c6e888390e151cc606681d51b6a045c93d46db9b8a50246df467183aa36d40118029000a4be40898dc524da0d446de407b80f6056e25c8dca80f7006c6e5807b0ce2370401884ed08be07546da811702b614346e781db02ae447438785e503aa36d48f796b31b7a180c300812f1ba636dc25a964882b719c46e0870f0062117c2f291ef1b9a056c88e86fd2d6636f42fd8dd108ce386a338cdcb004600a400281130f7649cc317415b83aa36d408b815a8bf31c9c36d4525805e5e02215d1ef022e00bc8f28373869609aa144c33b1dc9097e39a84230ed21cc48f4822906a20a2412c830b25590756095812d03aa14946e341d584be0dcc6e983011b7a0bf46df91ef05ee370402f81291b6e0c0c6e283910e1e04ac0ea8087025a045c21581732362467c25892a51b9d10ae12f83731ba60c046de82f71b8247bc02f870f03aa04a46db80870a9210acb90870c8857097c1b98dd3060604a417e8db71b8a36fc1c8830108550dce0ea825f025236dc043812d025647bc1b98dc105e20bcc6df8dbd0ce21d4c41a85e520d24cec68d82791ba217e488c8dc68bf336f402f84b30e1a03e42fc483584be0dcc6e082f31b7a04a46db82f51b8a0bc46df839102560ec441a8dc70bda27fa41ac25f01da1e82338c1291b6e097c1b98dc105ea37141788dbf07220bcc215cdbd045247bc338437386e636f46e1812b025a00bc1b38f8504d50dceba3870f03aa097c07681291b6e021c01883731b9e12d42158d1b0f9a371c41a85e508bd20d638780d91a42470a3e6c70f0bda3484ba28dba8857075402f81291b6e021c8f791d1239e1c4c8c9842b1b8e17b402cd51700b110ae0ea81291b6e021c8f7825f01da04b409580310856446c6e885150e17119c6e6442b8e1617948774373a2621c3c00d973903aa017c0948db7010e47bc8e885211b8e0dccba141d584be03b406c81291b6e47bc0118029017a075c0e581d51b9e36e46e2910d2552354c17f8dd31a3637046de82750a42371c4b7837388c65d6a12fc25f1b8e04b4095852484bf097c6e987cd0052008c002842b01de03c49208dbd025236dc04391ef0bda12cca078db903964d84a8c425f885619240028129025604b412f8dc506e637242f29329106a371a1b9c62b06e619e241ac7cd0052008c002842b01de03c412f8dc5248236f40948db723de045c25588351b9e39340e591a3a81e36e2726c087236e5a3c1a5973a906b017c04381d7236e467c1a591b123451f360148023000a10ac077825f1b8a49046de97471b82370c1b284012a950dce1b98470885710ac1a98dd30f9a346c07d80f91b8217e62fc8db88f9b372c9548db901fa42646e04779a63e370a215c25f1b8a10ac6e183650ef110ae21584b71b9510ae0948db7010e47bc25492411b7a017c38a87cd0c5a12a426384c90986371c6e788351b91097e9208dbd00be04a46db808723de075412f8353085612a426384c909861c546e38dcf1b921f3441ac54d106910ae096812b1f0a10aa338d1d3051d018e002827704f237040318d1a8857192412f4353804600a400280f101de0d3625e8dca84bf04a46db92411b7a008c01480051ba6097c07880ef1b9612e425d84b71b8e373c6e4854d287239342cb425f9ba604a46db81d5248236f402f808723de33a4675928f22621c4c8e89193239e) (q (ReplayFast.packedGroup 6 0x371c03b9283269a2b220eac00500ce17d4b3494411b7e4fcc6dd415d885e1182060c4bd02260bdc05e8d3f1b8502f6269857b09ad018e6da94690e1e37046e5800500d607244128dc708ca030405e80bf02ba373c94484bb00ce36f403185eb2ed25d9c229415d9b6a51a43878dc11b96001403581c9104a371c23280c1017a057406e845700ce17ac6de415d88ca1ef43e0911d0e020574251834b00065d420e4cd1b0e1e370417b82f305e2374c6de8dbf0bd209e4834875b0f8207246e384651aa9072668d870f1b820bcc6de827905ee374c2f482f11b7e41a43ab87ed0f460bd46e281c9004600140b385210696373c36492570b2e0f541c7854902e507266da870f1b820bcc6de82f51b8a09e417b8dd30bd202f40f640dd800a03c46e594690e1e37043dd8dd3104a03bc6e384b701ba109c6e441b78f6e4d320b9c7f71b6d037623293f0819f0744a1a407b82261eea02ccdb91a3601ec02c8dc1069a01a46e384ab1b92030406780671b7a370c06a84a906a23fbc6dd8da71dce16cc24b84d480f751a400280dd05ee4a2202cc05901820334011800500ce01a46de8dc7103a34f413a84ab002e0d2c6e28dc900ee351c37e83f100f60fbc3a494031b6e0e3c10485a702e503766dc8d1b1b82016406080cd095203746de81b71b8a0fcc0e4834b03aa169c2db927d0412192400187470c0217d437d8dc71e0a190a0eac4a9000a1694af9835f1b8507266e283f31a36016406080cf1dd621a46e88dbb0bea1dec8629758836f36e468d80dd1b7a01640db81c907a237242558dc70c0258a413441c9800a0164a018db702e60e3cba583ee836f055425480050b6e132c97a86010bfe371c2558dc92d9214b206ec059018203340678005103a34f41a58dc51a8e0fbc1f8838f01ba500c6db81730b4e082497a87490bca5aca0b9c0cd0e3e15240db815881bb008c1d1807b1b9212ac6e385190a3e19e203dc3d12c5a22da02cc301060636f469e8dc4804700140148023006207546da807b1b8e01646db80dd095212cc25884ab1ba6373c6e48dcb0ac6121c87583d11b72132c18082f7060636f46e08dc522f234f468d40dd80b236dc0ea8db523de045c0118029000a05cc6e781c90442374c06e84c901de372ca0792911b721b846e0422182e6373c0e480591b6e008c1108dc12522372a110c07b1b8e09bc6de85ed02e6373c0e4822103aa36d48f7802300525d1c09981cd1b724d3c6e541c984de36f403d8dc703aa36d48f7828903920d4c6e985ed2ee2371417a82fb1b8236fcba390691b961d6c3e09439280d0726076826f1b7a05cc6e7807b1b8e07546da8117017a1c3c6e58dc10ce20bdc17881571ba636fc39485ed03910d4e1378dbd03aa36d48f7811706060bf46e28dbf03b20d44942428984de36f40b98dcf00b236dc0ea8db523de045c2b18dc901160a241a98dd3060637140ec926286a701646db81731b9e158c6e4854904de36f403d8dc70bda11da144c0ed02e6373c0ea8db5022e02f43878dcb1b8219c40ab87230f960a22137c26f00b236dc098812f1f090a2602c8db700f6371c2a485631a9a3722137c26f05e6370438781d51b6a0bfc6e281d905f236fc044842a84df01646db81310062006c0118029005e099cae982688443008c014800501e203bc25d8dca82e700bc0b98dbd04420bfcbc081731b7a088417f81d51b6a076c03d8dc700b236dc098812f23de045c0178ea90e561f0414491e5001a11642f2826f06e219e2144c02f051108860b98dbd005e08841a9870f1b820bcc144c2890bca09a21a9cdc506a601ec6e3811703aa36d41108ea90e561f048df81731b7a076c02c8db7025e01748f7802f23ca5d7c0068dbf08b20be42f293b904dd0d4e03d8dc7022e07546da82211d521cac3e091bf02e636f40ed805d23de0d4c8f2975f0ec10d4e02c8db702621c3c6e082f32d621794144422182e636f41a581d500f6161c02c8db7026200bc69d826a82e707546da817306a20dcc6e241738442370403d8dc702e6374c2f6835303aa36d40ed91ef022e0a248e391e486e708846e0807b1b8e05cc6e985ed06a600141a591191b850d4e0ea8db5022e0bc417a8dbf1b8a0d442fc8ea8869b1de46e2417381ba08846e082f706a605ca110c01b04425ce212fc5ed2e8e04ca110c70f03aa36d40ed807b1b8e47bc13a81330bda374c06e817383aa36d48f781db022e4682099d3612d1a116202cc1731b8a00a41b98dc10266008c002834d01de01646e982211b7a07540b4807b1b8e36d4018801b07a612ac9278dc9281e346c6dc881d069618ac12f43d382e6371401483731b8204cc011800503aa05a4018801b07a60d2c1f792531dc90f4e04381d51b6a074c1b98dc10e1e18120b9c37302e637021b9c0591ba6008c014800505ee0d34bb580ee869b01641a68dd284bf0fbc929847082e704cc38782211b7a07546da883303aa36d40118029000a12a40778dcb021a503c68d8d3d1b7104ce38780591ba608846de81d502d204cc6da81d300f6371c8f78117000a0c0c17e8dc51b7e0d441c8825f0e1605cc25885491b9e372c8f184ed23d501661108dbd03aa36d40e9808700f6371c8f785ed096601641b98dc10e1e1f341e98d1b06a220d46e2437380b201ec6e382211b7a17b40ea8db505e25dbc6df405980f6) (ReplayFast.packedGroup 6 0x12a403180771b7a0b7c38797751a3609d401b80e31b8a502431740bd817a373c03180771b7a0b7c38797751a3609d401b80e31b8a001c6e3806928d2443205ec06300ee36f416f870f2eea346c13a803701c637140038dc700d2001425a84ad1b96374c6e48303238100de0038dc700d25dd468d806300ee36f413a8023000a059c1a5851d0a2a14846e68dcf096a12b46e58dd31b92005ca3484352382119c17e8dbf24f246ac37b90fd006e56dc9fa90f0800f02f40668006817b008c00281a706964b0c00381a7017a3714bba8d1b00c601dc6de827505be372c032870f0dba00140ed81cd1b9e36e46e197652abd069e6e597751a36018c38780771b7a0b7c13a806507a6005c6e991cd1b92056e25b90fa80cb17b40ad4007834e01940db84ab096237240038dce836f372c03180771b7a0b7cbba8d1b04ea1c3c099825f02b717ac00b8dd2800f372c25d97751a3600148e080072eca056a003cdcb00c601dc6de82df2eea346c13a870f12de374c00b82fd0bd636fc834875b23561f0437b8455000e43f20d3cdcb00c601dc6de82df2eea346c13a870f1b6a370c0d385e5036e374c00b946908ca0f4c2588dcf00b216fc0e48dc5221a100cab941c984ea0d4412e87572356447437b94e1000643f20dbc06300ee36f416f870f036d069e03180771b7a0b7c38781a71ba606de259825e834f36d46e5806300ee36f416f97751a3609d400b84bd0bd6119444487b522fe45946e48dcf00b216fc0adc49509a102f60ec815a80ef01dc17c83010c5d01e6236863480ef019c031870f2eea346c02d80051b9647046e4808b00f2371c03b84ab084e0a0413d80171b76370c6e99441236621a41b382e30bca37146da81d90dcd01e66e58067000a12e415440779b96019c00280771b9e12ec15440779b96018cbba8d1b0046001403b8465002e374c03c82e3084e12ac045870f2eea346c02d91d1239e1164171870f2eea346c02d935f0dee1794a208ff71b7501de255808b1b96019c031870f2eea346c03b80171ba60b8c1a986e324b2179401e94411b7501e61a681db258501de03197751a360014a3480ef097a374c2f382e3074245fa031c0631b9501ce1a892c280c73704002806300e612e40349273002e18ba039c0791b9601cc05e807681cf02f4a6884d680e7039c6e580792336371c0318dcb002e374c259807900e65dd468d8427034e03e46dc81b708a61ee48e98325063e0bc41518dbf045216ea0dbd7751a36118c26b85cb1b99069e04580631b96005c6e982ed1b8e12ccbba8d1b00b61de4192831f1b860bc415181a71b7e1c4c11492bc82b70d2cb9f8db481cf484c6de40799b8e03b40ad832500c601e46de8dcb2eea346cbaa8db901f212a407680e701c2016c0028017251212dc8e28dd31b9e37240e8808b239101e693486c500c63744b8c85f500f2372a0adc0ed064a01de7518dc280e701cc6de85e500ee1c946e985ed03e501de0398dbd0bca01dc98383211ba60bc42f68dc727b618ca03bc06300e636f418c80771b950396261863281bb18f431640778bca001400b8dd30bda371c25c8825005a117a039c5e505e6511ca258dcb26265d5c1904063aeea346ca3480630bca0e8c03b8dbd04de511c2388dbb007a056c6e385e708ca374c03984c30dee06dc6e4407780c651a400285e90bd6374c6e382f72591018e6e1807700c603949194063aeea346c0338dbd04f201940318dc505d6038a03bd4692eea346c011807704f209fc6de8dbb1b86481c118836906be4fe203bc3731ba651a430897751a3600141ea83ef1b7a182406e927301de36fc0e482f5011241a46e291e923561bdc03b97751a36119c6e6850d107235746e743ef87aa0dcca348611000a49b422e825087ab51a400283ef1b7a09bc17994471b7611c421583d488e35dd468d802301f2018c2de8db888af45d4134442baeea346c232803d09524d421f7c3731ba651a4bba8d1b000a0bb406e80ef039243bc6e384b307a5037617694692eea346c00280ed095203741e983d59b8e20946e543d388ca1b7206ed7751a36008c002806301ba1efc8c992f302cd0dcea34837287475dd468d827904fe36f4a238dba86e7001403d8dca86e30b8c8e841ed83da061a1b7c1d11b710d4e9a0834d83b607741b7426f800a5dac93641ed871e4d220eac03d01e2190c0398db904f6043c6e0416184ea1c3c37d807681c736d40ec92668183118c0b04079896e18b200bc017021a346c0608dc11ba212f403c8dbd04ea0b7c38780e30bca17846dd822504b646ac37b8ff681c7005c25e918880f303642fa8648802f12f46e8800503aa03046e082df1ba2038c6e180171b721c3c25e81ed1b9a1ab426b86290b6e17942f98dcf1b8e01e40e8813283db37446e180c11b82038c0408d1b002e36e438784bd04de01dc37f877d03da213c25e8005055351a407741ed8c7a33a4675830305fa37146df929905525142071c4bd000a038c6de82750f4a346a00bc4bd000a4aa40888d1b002e09d40eacdbd01c70c042fa94d8802f0a246e681110e1e12f400b80e31b7e1bdc8f681ed1b7a0c040ea4289822212f492340e3a552346c25e826f00e600f4071426f88c6371c110c5f321dd07b60118005235649e41a581bf1b6a0d446e2830308064b5200bd2a91a3600146f58069002e)))) (q (q (ReplayFast.packedGroup 6 0x4fa41eb812928960dfa12cc3bd038107ce3418a3e83df0c34ae641eda89e19520ecce7d07510756018801f029107262fd93da836f56d431741a78dae0eec9d141738d2645ac993837880cb019c0324171827a547c27d41618c76025c7f041338566042e94e834281cb18f431740e3a2ae200206ad11522d9033631c86be81971ccc0b840c184f611aa05ec2990c6501ce240863280db1adc31f935480c7048cb38405981fa0dc201bd5f12b2e0f1c1e689f280471b04a56401780a24112009c0e50c91002e04683b70015003608282c32851002e055961a800f11ec3164005893a5112001c005069600dc6de8003000e5df4bbc4005806e36f40068db52eea346c0608003000e03c401180050026370408a82e305ba0b840058dd31b7e37146e38017046e119470d80592b7e1bda02cc3a5285e44f43fb8577293d00de6e1800700060b7c6e082eb1b8a1004aa5800d1b6a5dd468d800701e200dc6dd92450dee1c8400180cb1a8500de00182eb1b8a0b7c6e0840105ca00dc6df400b80060b846e282dd1b7e0b8c6e982df1b7a5d2c86b4003800e002ca0780028017004c6e097751a3609d40318dbc8007002cbba8013000e045402c8dc91b7201cc6e3800d1b6a346c05e8dbd00061bdc39091ab27b61794085815880b300346da9775095e12b402c40039b7202f46de800d1b6a5dd468d8013000e04546e0800b00e6371c078806f000643c42f2806d2d6502f6066800701b25d3cbba8d1b00263704066800701e203640028ff70dee1bfc8f6877d01aa36fc3a780bd1b8903560098dc1019a002c0398dc7218a435c2fd836c80c7004c6e0800b2eea346c031973c819b002c1a580cd1b7a00346da80072eea346c6e5940f022636e440e8dc0819b0d2c066800d1b6a001c07897751a3603546dd8dcb02263704a868ff681ab001c06c80731b8e53ec6e8823104d2004c6e0860103dd01ce0068db5000e5dd425984b11b96503c02ccdd300b2373a031c231000e0364bba8d1b04d2004c6e082811ba253ec2fa84fd1b8d002e00580631b7a01ccba580072eea346c8c28dbb04f65dea060d40f000d01ce0998072817b089c91240738016018c6de8073001a36d400380f12eea346c02d91b5000600f48f28dbb06960302039c00d1b6a001c07880d92eea346c01180050112022c04380c5000200246df8dc91b6e01bc11b83a5285e1bdc89e87f70e42157c0ab949f07fe4baa031c063001600346da800701e25dd468d805b19d233ac0398dc1017a0fc406a86f70dfa1bfc07187490efa36e418b81cd2e6618e43e4808727b10356031800701e25dd468d806f0266000406a40e38806370a05ec063001600346da8007017a038c06a4133800e00346da80e3839a468a06ac0731b8200346da97751bca346a05ec00d1b6a001c07897751a36022404380c51b7e36dc3b2875880e7018c005800d1b6a001c07897751a36043c6dc81cd0eb2370c1a5840100e60224043974880e700346da8007021e36e40e680f12eea346c02d897480c7001cbba80631a35002e003977b00e65dd468d800b04f609d406a8dbb046236f2005c00701e25dd468d805b001a36d46e281d9001647448f491bf017a36f41a880e3001e538205ec0732eea346c05e803d1b760306118800701b2099a05ec00d1b6a37140ec97751a36016c00380f1236a002e0398dc5001a36d400380d9011200040058dbf017a36ec11980d501821bdc8d580e310d236f2071c35104b1035600380d92eea346c13a82671b79030600380f12eea01bc68d40bd80e600346da8dc52eea346c13d80bd1b7a0d4446040bdaf0601ce0398dc480ef055c8cc8ff680e7001cbbd8073010e36dc004834b001a36d40ec80072eea346c0118005281e36e41f9815724361ca40c8842303d901ce1a5800d1b6a076400380f12eea346c02d87c923a21d0c8df800d1b6a076400380f12eea346c02d8023000a372ca0781131b7237048d783f3268e36dcbb1973280cb08c49fc406384ea5dea01bc2bf063d004ebb58006801b001cbb5800d1b8e14546e68dc1006e36f416f97751a3609d400380f100c6372c00980c10e921794b254063aeea346c6e080371b7a05843a38dcb002700346e385211b9e14546e68dc1000e03c40888db903a216a41048dc307e20fcc6e283652a9500366e080371b7a0b7cbba8d1b04ea018c37b87b7235600346e5806504b6004c22a400d80c61bdc6e080371b7a0b7cbba8d1b08c6372c6e680650a2200346e74063804600140b397751a36370401b8dbd000e035406980230d32018c6e7851b0a22373423181d51b76038c88993f880c70b7cbba8d1b04ea001c258806303a2468a031c00701e204cc0328dca806f008c002975302cd003625887b7000e03c4bba8d1b00b61164006940f06de1f22003cdcb000e371c0db80bd1b92001c6e384b9000a01a403981a7281236fc03b8dbd045200dc03182df2eea346c13a802320d21d4c8e987cb051e0e3c269848908ea15240b6817280e702f46e4808b000e371c25c803700d2018c03b8dbd05be5dd468d82750e1e00140e488c500e61b6a0e4c0071b8e06de2f290f080e700dc03180771b7a0b7cbba8d1b04ea1c3c0118005236e0d2c03941a79b8a07640ee974081c7008c002816706c2370a05ec0071b8e12e487d4037800a001c6e38069017a) (q (ReplayFast.packedGroup 6 0x3aa61dc86c30d2a1e946f5c38517ca41f2649c4e91fc2324a287c3b5077a18dc27e86c5181a143c2a48c130b0e11dc7db8c6a88ef0f0c19984771a91304e27493890ace4cf445bc52b0a5e10d425f91208a1f30341e186c5076a0ef431b83b90a1e304c5ee8a711bd608042c394b927121eac0b488b698270ee41da83bd0c6e303428784e92dde0f0c2748c131d525a6a609c79b0f3a1fbc4208d4914f208042d7450f8d8a13a46098fbb17e61a2c9d0968500e6161c0b4850e98271b143618bd72c26166474d85d503be085a606c3b9076a0ef431b84fd182630342748fe1a7423ede23c84e90b461204b42862d22661ca4b8995b30bc53aa60b49684981b30b46068c25173629fc7548bfc98271b143618c13185a30346128b9b14fe2ff4614813d0b3217540fa8e9898271b147dd8c031742304c62186c3078a3edc34886af0c4e30fca988af49f7711f4294d3350b3214a27dbd3ad18622a1460e81709d5304f47544f8fa67a14aa635ccc515662f746358c2d027a0cac1e183450efe1e048f087ab2cc20fdc0b482012c26333a7b0c5871f7537ae6a4882510762f5c3ca96532c2536f60fa960a86f7180c1bd4ce987720e32287c2872b5d0bae34896bb0a590b9e17582e7202513f636186c5076a0ef42208637077213f49e28e1b19d258fc2c395a91bd513f61dc863708821b0c36283b5077a0da427485490a6636f42c385a30a1e19e4b898a07145a13f47908a2a9bd7281c4f28a2d131220945134dbd8d8a4e246de83b5077a3a4421f844709d23d842988679025e37aa7b0c6c5077a0ed436183690c6e13a4b1a86750d2a1a644378f61005e0ee41c3844104d618a42f182cb2a024eac4d14f61887e111c01a8f612c453df61de84472d4d14a62749389267a14a27b0c5e1052e08f4b41862e86d313a434894db2e1e1504223843f06d244bc31385292bc214b27a8c35d07cd3d36b31955c9e5b064caed4347a8ee0d1a790c3c5106d3c460f497129e0b2ecc5e0955d17e53baeb5081869dcf584c2cc932d0bad3b96b458e9e9d53080474c4e918a224cf49c44e7d8d8a0ef4726d63f19d1386eb0985991ec137b60b493a49bd701a482282350476178c6f2c4610c5d1c9eb4d839325961c9c8344dd3a9322eda211c4230ad93746097818c9b9f0f344004ceb839633aa6e6c6392685307e0ee8c1e84bb0cec12e411b8396046a23ec47d26b1372e04496c69b9303d4b4b4dc787763a426a3c57d1a8d350e35b8d429b8b09d4a194dc38956556a3f6c5790fd91ee636b87b89b83044c9844dbf81e65a8a6adc1931ab5019e0339668803300b400c4dbd8ae64e321a9c1a306a536ee0428dec831f079c0c74db9820e5b6a6dbc6b7213936d62608ff89b4f0edcb0d4da189d24d726aec33b2b91356633f91948caf18e432b4d558c764e2a6a9c4351e21353633e8fb69a8f1b0cb0a4d438cfe540a010c5811ef9006600c802091271a64abc45058aee1412387c4b90e1d1d463a885c8898f18b431984c7112534fe1d9926e9a7b040c9ab4d3b8cf619fc5f54d1b80a645a2675c0f5250133a602a8148991b0a9cb574c1f85de48fa564c3a501ae0364af48f510246527a204c1e928110ff61fe84088f4f19cc3d3497585fe09b218ec20106391ffe0d78da089a313443ff496fa7ca443a462c63f28a122de3ca969a909f0f3479648398c7e1c5241ac68f1e42182c419c5e3060221a2418c77105792096100952e903b512c1d4480f8c6e194a402c2630479069e1c081a68fdb151428347cda8361a7a3dfc57d22911bb637694808f471a0ca4087a310451ef6b0f82d88f7718e472847b98afa5b7a3dac68f0f4b189c35747a38f6655023bcc64d07e91da631c86e48ecb4844aed47638c4e52d23b0c63925a11d6e09e84fa833704f40cd475399c605ac562474b897a135a198c337025e4cb2121c271044a017c1568041010a1d4c97f87050e961b7c94b884504860cc431b8137226d1d6634a852c8eaf327409e8aa48e9f4d7424180ef0e67168c60f4731812e436c15e472b8d225b2433c47298c6618b438fc2fd0c911c5640286528e2702243b1470f8b9647ca385c5d12546175210fc10f043d1bd629681212aad1b8e14f823c829f01542819135029d1b7619683468db715048b546718c6e234231ac67d273518168af83588bff1a1c2fcc67b241916f6100880e8abf157c4dc459b89d24e822cbc6b70de9157e29a89bc8a4b19fc35b87f1105e410c3d585a907ed032e97695fb01964fca27ec9fb2d8a27da26ac32d0d6e1b14a8a44d18f66576a23bcf75107621043c087950f6611dc89544a98d160f1c195867f0d6e1fc435f86cf226e1e343d5879d0b124ecc23bd5db25b657ea23ad48b272d11ce29d9396881310243634471888a57d222ec5f52d0511568b78453907610ae3ca87e52a220e52211c187031a07ac2b34403812a0a9c7fa43ef81b24c121eac99107a728cc09e89d887471b5ca6b43a187860f34646404d838601340e0437380a6013c0e24371824e3d321b7c59d0ba612e4297436d876a0a640c2891b1f1d0da6b67875486a7048c0ef818886a35a2c10d8fce869b183c305863d0c2211ca17ccc55188d0bde31982d7098653d2178c59b183d0aa601982a105fa0d5a147c5212b5909be35d90b484cf0a641da82d684bf18dc728425d9fc6) (ReplayFast.packedGroup 6 0x60427486c50ace0ef41da933d0a6210d425f852b01c620dc30881c90662394429983b5140618440718d2e86630ee41da84e922360ef47a8833102d2032c0718deb17e229dc5e28bf7176a08041e286b719f64ada6f5c5330cfe37ac6f6c67f0d6e20a48f08a112c1e28026f5cac519ca32b464282010d762342697c6bb1b4920de41b8180813b03d404e4d2994ee36a453c41c9886a12fc99e81c922363c441ba44778d92492a0c0c4e9077a0ed499e85310a560ee423b80e901ae06042cd851306820074a219113016651b217ccd29180e0be4b2b4d299a522044b308cac9a533214881909f1529312e6d48fb3181119861e1969a88ef13a41de83b508ed11f6972965686d30f141e18a8881970ef41da80cb0d2213a4b0985990a863e3a065c6c30d8a0ed41de847d06d2038c1dc80cb0cc22ea45368bb7175e2ecc35b8e9304021eac1fc831315b119861dc83b5077a038c23e80cb0d861b141b4866118ea0ef41da86c30d8a0da407186b70d2213a40aa9585226d198606589830cc2312c62b8c510d6e34a46244bc18c7e203a330c6c50196260c33f84e90cc220ac3ee8fc88cc304f485f86b70cd632041a282011bbe1e1c0b487ef296215a2065c6c30d8a0da4065897f0d762f043308e930f5634bc5ee8bd11a522fca697d0112bb5198635d8be717c20f1410095db256e1eac3d4865d0cc21e5486791591ec257ea5e0cbbb17822ef45dc8d299d261fd433e85351f5e16c40cc94c481970da40654c2b953214d455040cb8a920cb433f86bb0196452c61540cb93160cb433f86bb291a20a435f91371a5247843d9813907aa3c4c3448985078a1b3c90f95db03a2032a694d48d047e47f2649ce930f5625fc4eb89dd15622732615cf3b0d7e1ecc4c5972d141228c4558c2012bb5183633f94aa89fb3aac69782811d3911f634884e9077a0ed49d096850b4611deb89867888e304f479d4221878a54c2071c4770b46038c1de83b50442183423b85990b0e0ed41de80e30d3213f431b84e907721b14361875508e22ac4a2e86af0c4e57cc9ed95c088e31b141de83b501c621bc274963508fa11c260bca23142a14d45134ab1843605341c692b915623e5c7e781931dbd2ac65468a9b14e22acc558832d0d063c84a4c8c63027a2a32306c4770b3213f42a386c5076a0ef423b85990b0e13a43068c17006600c400f90450845305e1dc84770b320ef42c3860d0d8a14cc071863709d258d423889a3144e2624503875786260c7223bc0e30d3213a43629635077a0ed49c48567267a4eec034843508ee5334a69875723f911de23b84e90d8a159c07183bd076a4e2499e93bb077220dc0e4838d06e920de27486c50ace0ef41da9389267a4eec21a80692c6a534c2f18757849256da301cf652c1d16b6301837e88ef038c1da86c527120ef40f48221ae2657ca071c0e30a6613f41de83b5077208843ab883708ee0f0c1e28a892e2204f479482f90a86053410d968b07063a7a23bc3b9076a0ef431b84fd01c6088441b875707ce1b1474885330d8616b40fa84770b4e584c99a85990a86175c0b48387029a595c7a28ed90f2e5cb40e68d29103639149cb8c17093230aa609ccd904022ada23bc5ad07720ef4b4585ad106e1d5c1dc83b5077a13f4071822109d215243628c130402324cb2b81690ad2161c23b898099270ef43ab8981182f1e543d5879d10821de47a44c13865a15244f584770b0e07449c481692cc21e5c3ce91430f1e21041a295df1e921d4625a87508b5b0ee41da83bd09fa038c1108837065a1d5c29984e90a921b141fb87ab0f621e043ca87ef068a595c0b496130ad2161c2d68c13027a2b0423b8a849827336423b8c30906f20dc4e447658eca4e5a41bc3b9076a0ef427e80e3044214cc609883713b9304e0718c130a86276a609c3bd0772086c4eb83bd12fe038c3ab820107720ed41de84fd04420f0c1f383831f8d1d5e1dc8757139920de34583cd0d8a20dc350858710324e243ca96528eaf0ee41da83bd09fa038c110853309d21b143ab83b913c20ee41da83bd09fa038c1108c171926150c6568c551825324e3628c17271205a41de84fd07720ed4071822107ce324c64e8aa51e265a2c6e9d1450335324e1de83b9079a1a2c408879d10821b3431e8c929b7b04f45044c93829a0e0c6358e76982f0ef427e814d07720ed4071822107ce16641c18c17079a3b64635cef31411305e10d8c9d1e263b92609c3b909fa0ef4b978c17065a1b149c481691cd65a6a3abc75714fa3f7460747578d0e1a8477b8819102e1d5c3ca90cf079a20446f6880084431b14748822113e5143e3568eaa8443088428789ca981b2a5c63a8fdf1909143e501815513be27f4832898284430f9c2998543070e08845ca8bff180e0d560aa8f288443272c0a6832b02aa39ec76c8355078e374c6424155930604f44fc40e389fa18dc1de83b507721b143618c0d01c605541108c6b175a318c546813d20ca3c8c6de8c66844311e427484812d0a558c3949133267a1d6411085e282ab13a4625847909024e84b4287290b465c4c7c240e3981a0ed41dc86c5077a13f431b850f192605541e68c8f17762a6c609813d0b0e038c895415589fa0ed41dc86c5077a0f9c2878c0d0c6e324c1e68fbb1d5211e423e833309d2117c6f586910a4e14b42c381551ee9))) (q (ReplayFast.packedGroup 6 0xa8c07180cb02a6584c2cc819d039214cc36186c50302284c35b8e570dca450c6d4833083930ef436286c31d3617540ef809e833b054c0ce85330d861b141da81812c2605a41de80e3039211cc1bd972d0c060552239c1c9033a14cc0718e5906f736a44ee41c9877a032c36186c5076a054c0c09613267a16641dc80e309d207242398699277653341c6814d267a0decb8981e906ea180417c8e7688e705341f3838718aa3b6417cca35132604f44ed419d876a054c1de9613267a166499a84e9116d060629f8e1b23f1054e1dc83b5077a032c07184e90d8a054c340869907ce060417c847d0d6e14940ce860d08e61354a938a7a89ab13546d444738d6e19ec1f394af2ba211ca306c67b1b5214ec5378473078e0f145ca419d88fa0ee41da83bd01c6032c0a9869903020be433d8681033a36a45d48b970a660f3436793c50b0e39f20cec6b709d21b140ce952717f1149623e83b9076a0ef407180cb02a61a640c082f90d02149423e83b9076a0ef407180cb02a61a6417c86950c19149636286b709d20674a938c0288fb0ee41da83bd01c6032c0a9869903020be4340847d17e60674640447d82a61a641dc83b5077a1b1427480e30196060417c959708f9067635d832d033a09ba254d5f7176d11f633d83e708fa29e42398bc688fb12a462b847d183112a633d83e708e62a5c544847d8d76549a239cfd5070e343a17cc2f9158a33945fb8cad190a311c100867f08f90be65218c550d6e0f9c17c847314221adc7ea84a888e729dc7ea8bc485f30e1c686418182a61a6434a868101960ee41da83bd01c60a8c23981811cae197417c896f157a14924b7caa309532a542548a868a4b1adc292853726d514962928a9c85f31adc36287f110521eac8f0896f157a1b3c2c3938902d20be4b2b936b0a6e313255ec6b718aa567c9b5496f8d6e1fc43d58fd515623154acf8c4a8cbb1adc72b865d12de3f5462a959f1b5125be53b8d290a6e29ca32ecbc51b5214dc5de447387720ed41de80e30196054c34086950d3206042398bf10c1b2fbc5d99679174111ce0a986990772032c1da83bd01c61a0434a81810d6e48b42398a93229631ba239c1530d320ed491683b901960ef407186810d2a060435b847322962afc55e8a8528d6296a239c1530d320ee406583b5077a038c34086950302335c66a8c3128d62c9a0c0c18117e62b046408cd9245a1aec8a541818392395c0c086bb181a2eda0c0c181154a2f1c8428c9c8303060453c900b156d0606100936b256e14dcb88415387720ed41de80e30302054c239972d0c1911ce5db8be70d76324a0a9c1810d8a13a40a985690b0e032c1dc83b5077a038c239865d0a665a2c522867b29561aec501465da78a04d44ee860d9e7a280a23ec6bb07864ada239c587158a33945fb8cad190a080433f832d0d7652ac0cec53329ba4f120c0c15301960ee41da80e303020674508847309d2280426a89da88e71adc36284e90ad2161c06583b9076a0ef407182a30c1a0f14239865d0cfe45645f8896f14ed11ce35b8a430fe21fd48878992833b1adc36284e90ad2032c1dc83bd01c60a8c72b86e522860674198c331220506761da83bd01c6032c2c3819d0d6e264c72b820122b5067672b86b70dca450c66b8bf118fe590c55f41818d6e1b1427481530ad2161c071867b033a1fc49cf83b9030211cc0ce8537141111ce0c083b9076a27cc0718473026a4f142998da888e706041dc89cd065a1adc0719136833b0ee450681818d8a13a40a985690b0e0ed4071882f1ca20f140c086211605060627486c5076a054c2b480e30b0e19ec35b87f1103220bc23983c513e9054e1dc83b5077a038c0b481810b0e054c23e867b033a1adc3f887f510762b0c2688c13208614cc9e28c5a98273c14536910f0a6614dc9e28bae9587038c23e867b07720ed41de819d0d6e06042c381530fe220ec6098ac31e0a36a42998537278a2ef2609caa11b5214cc29b93c515392b0e0ce847d01c61adc341969d07720ed407183bd0302054c23e819d02d2161c2b18ac30cf61adc3f8883b2ace1a0c9e290b50c7a14dc626967f1b612b0e35b8c51065a452c6d490df192d20deaae921d2c1d06761da8a0308fa19ec1da83bd0302054c2c380cb0772038c35d819d194e20dc299968b295520de653867b0fe21fd49e297350b550676071847d0cf60ed41de86bb0fe21fd40c081530b0e06745f98a79221e14cc29b93c517cd067635d847d0cf60ef40c085870772038c0ce85332d1652ac522419d8d76038c1da83bd08fa523411f867b105247840b49657078236c4143832d0302168cb898153267a13a429693c5033a2b041b48ab70a6e16b4561419d8cf620ac39f83bd2296304c0ce9705012a0c14169447d877a0ed40c081530b0e05a406583b901c611f45628ce517ee32b464282010cfe1aeca55882b0a661cfc9e2819b19b511f61da83bd0302054c2c3816901960ee407182a308f913461e286b710521b3c8f086672bf511f635b8837278a14cc306847d1bda2f1223ec47d17e229dc887820109a111f61e286b70cfe11f2306cc7f22062a545da82010c1920de35b8e570fe21b94414882b1076450c8f0873f106e31fc8818a95176a465c6394837866211c61e296052bf50cc6b97912b178907265628bf7190a336c35d84708303) (q (ReplayFast.packedGroup 6 0x7542ce95b7223501b61da88610cfe184431389ff00da18dc4fb847f279e11ec31790f92b52111485d82d2891718b4a6484cb091511f65d7853917550dee7808ed2858b33a404e85330d8a1b0c162859f02ca1754b3e96e8858b0ef426a86c30d8a0ee41de809d0a6613dc1da80cb031605342ab8e8b1dba0ed41de89830aae05342df8e9f032a36e400141c987720ed40e4865d0dbe1b0c36283bd01960274299837b23f204d4b5c82a3058a0d143bf878923c2208c3b287d708fa2a8a3ebc3450f12208c3c3873f0efe45349008aa5194645c40b581f50baa161c2a886651c211d9662b920122051b7e194832b065a53545fc447d994232b40b5965708fa3152162d4690c221b0c36283b90196027429981c923f25ae427084412c46178c21f8f5d006a0b14ad4870b2d5218ca336c1f31c2119761dc83bd0d8a027429981c906f62f145e3865d0c3e2ee232ec25f08822eea1bdd1f92d721384348837b2c8910de34896450c3214bcb3e84370c4e4c5a30cc5d503c213da0e4c3b914120274299866d0d8a1b0c2ea85d101960ef41da83b9141605340e484f703c2078c297967d13e61b7c32e816b0c325c5c1c38e8a8dbf1a44b228d1d086e4c5c2fd96d307051b3e0b5813d1ba51a06323862c8cdb032c1de83b50772161c5058a09130a27cc26e816b0aa21f9c8a19643139918360b5860c8cbb2a8c29c8a988c6305ac26e860da6fe44aa292c16b09ba59ccb4d445582d61152245d0f7257614b217fd63105fe1e9a0acc0df2b6e0562237c13d18e50f3e5ca8a7b027a2ffa1b4cbb7152e04f463a432f974e0826544813d186d07f60718a8a833b021c2a684ad01a1038e1b480e31549056634c91ad2e55038e1e68a7c813f03cca39409d8b4e032c1de83b50546038c0ce86b7013e5ae48fc8149026a045c090812303fa33e478a805d1f420f3c87491791b7218342c38f9f1aca37e47bc808b01f200e40ac81cd0e4646fc3828747013a082424584d10d7e272c4fd878908de0cbc36f41fd813e47e41de96b90292049409080e303fa032c1dc86c50d86149430697070ba216748fc96b90292048427090ef05d65bf434c8387211d183687583ce8a4b47e4b5c81490d8a1b0c2ea85250a3e544a292c5db1b7247e4b5c81490242138417596fd0d320e1ca2a42c9945e04f44ea409f876a032c1de82c90b3e062c0a681fd01c60ee436286c3013e570c1f59395042e0c0c2ed85ef2cce18c204fc3b501960ef4164859f031605340ce81fd01c60ee436286c30a4a176c04f81030cda3bec2ab83c51b7a27322abc155139514961da80cb077a062c0a690eb1b7217ba164c3bd029a07f407183b90d8a1b0c0e485d10baa13dc0f182c91b7219b2164c3b9076a038c0ce81c90d861b142e883bd0baa0fbc27b80eb03c2078c06581fd0aae59f4297814d006e0d2c34c837f0a4a0b2478181971cda599c31642c981960ef43648f071ed2065c08c96e71cde1c8cb3382c90e5e42dc82883911aad155eb3e852f1f4e3e6436480371f521a641bf85258c0219220cec1fd01c6032c1de83b507721b1436189dd033a07242ea84f703c2078cb3e8a3f140605ac7cc959729aa0d5451b419d93ba07f407180cb077a0ed436286c30546167c0c5819d0bb614941968557147e05acb0390e922f236e47cf8d65115217bc6fc80550292045c0908f1502b21c8c3828815091644da2abc52501c606741da80cb077a167c0c581fd1ef205ac51f4525876a280a0cec0cb076a0ef44ee81fd01c60ee43618a030b3e0fbc1f585bf03161674509819d029a5cb477d419d83ea1384b5c91f9029204d489781250a4a3e640b5819d25de338a292d1f9026a0cb41e1963d187a1a641bf96fd2cda5c3c67181f3293107f61de81fd12fd0dee17596bb06f513de74d82170ba907f607180cb077a0ed41dc86c50d8607f226ad6b923f211f6ad4814888e71a44a8943cf89c243ca1aad71502d907f64c68983132a26140fe86912c8a0d54b5d84e129b60bacb5c837b8a5607540a484c5024a446a1aad645078a0cb41aa81f52bb61ea486786271caa26421aac3c50baa161c1aa87ab243e0c4c4bd4355931613743ca87e50726153c198c287044f11b431941fd930a264c3b28f2102a707d4b1540e381960ef41da85430a7e038c0a981fd044e0cc434186a1103226344c583358fb2113a00ac0fd00290cc655d82f9156a05b454a42278d6e29dc5368683216a1a841e2882328221ecc326921e83fb054c07185430a7e032c1de83b50546089c4ea89cb13b60f140b584550b22163c34183c510b21d94350941103fa20643ca95fb072e0cd41748712844f089c17c813d02aa180c0b58a2e844f089c51a922913f1089e7948a3d140251f4196816b0fae4784afd41538a7e150c0a989dd146e04f47948a4a833b0fdc3d587ad0f02206c9c74153877a29e42a183bd0a7e032c1da8153156d060630f8da482a726340a983551529054e0b6815305f105b6a8f947c82a73c4c7944015872a0e4c0b682270029038e29f854301960ef41dc80e3130a14fc5e381531fba32720a9c5431959038e1dc83bd076a0a8c4e68a11130a1adc72b86831416219c50489f302d6137409e84f727361f5c3ef90cf229a47843a087890aaa15442ab965722e24e0436e8591079e122c02080f50dd1032e1de83b50772) (ReplayFast.packedGroup 6 0x205c42387950f161c8c03690c680830f0c1998687026a00541de86c5054614cc9d780410f2a431cb4d806907ee517c3d692cb0f1e1c8c036c35923a60b94114828a80d30f0c02087952d361a6c0c98c4480830f0c19986bb0d0e19ec3c687ab103247ec1ac835b07ea1a7c309865125ca1c9a00ac0cb077a0ed404e81c90eca581c00a807900d204d48fc8e5700da010409f432f8e42211a020c53307860e5436286c30fe201040fa85d50b0e18c4a9940418d0e0f0c0209538827f04d48fc806d027e09f6b8a8ab6827f04d48fc813f07860ccc27b813d0f1a1eac40c91fb165504fe1e185330d8a1b0c09f8a7917da2f9c0b585252d36161c3ca85d50f563d3a09fc3c30a66169c1ca87952d3604fc539853914dd054e2618486827f0ccc343916102d6064ca9c952f0ea2517a036c13523f20be2034c015039201e41e183330d861b141da809d0a6601a43b280cb077a04fc03683450efe1e04867878b23c21eac863969b11ae1d4c3458e992b0e3524aef921f096a0ba4610406d97ee2fac53b816b10221e6c3ce873f108201b40a98d48827f00540e4807901961b0c362809d0a660ef409f827d065d0e5636286c30f5620ec1fb81532ab90cbe34383c32dae1a7c0fa8819102e17543ca90cf0b0e5a6caae8a7902d62fb213ec1c9002a01e493a813f8d0e0f0c1999261068a38443bf87890f021e2c8f088230f564b048fd86130e4d01e600a83b50d861b1404e853300d21d940e48079065e1a1c09f827d176e0cac708861f18c109f68fc84e10e16161c1e3916f2b3a20ec3c0861f29262eaa09fc1c9002a0ed41de83b900d201e4065827d029a04fa197cc85176a3c8ca4981f50efe1754867954884fb0f1c254971118fa1374a4981a18f0e1f7427c413f8eca0ed403c83b900d20f9c1c28ed880f30ed40e4809d0eca00540659607077a04d48fc83691cae0f1c345813f00f21b341f4883b10821fc43d986512a8101e61e380790b0e54cc327959c80f314cc36286c30baa01e40fa92b6827f2ed42378a9480f314cc36286c30baa07d4020c64b2dad00563b280690392027406583bd076a0ee400a8041026a47e41e74041839201a41da83b9077a032c04e8765002a2e5460386c30d8a14cc60486830cfe581c1ca85d503ea04fc02085d1256e192c366404181960ed403483b9077a02740e48765002a300436186c50a6630245ca8c07072a0cbc2c8858f0baa07d402083f90f5601e43d64041876a2e54603867f1812581c02088230d7e19449004041876a30245ca8c07077a29ecb0387410f1206841a480411032480413e8ae880830ed4486804107920a8c07b86e9172a19fc375432f827e559c2ea81f5065e1eac40c83f90c9e4802197c63d0f021f941a2866f065d0e560e48069076a0ee41de80cb013a1d9400a8b95180e30046048587027e559c21688190f0237541ca442d876a3024341948115d10e5631e85870fca0cbeb2e854e827f20ec41e80798f02206c1a4920524010056b03832f078a01e42c3813f002a3d345438c3b02d61544b074015878a04fc2d3813523f2005209fcb9f14d611545d24015802a04f41ca8c35032620da00ac32d1cae0f14541889d11362a1c54086832aba137409c813f107620f442087fd0f021e543f287b30686153caed921f085a005203cc3c50d861b1429996070baa07d403c813523f2395c4e48395150e174434195390c964ada1cac13d185e05acb784079878a3a645cf8a6b174a05ac8b886830e6e433c8a691e10d9a0e549df863d0cde0a1c03c8554865f30f45448ba7065e05ac196912b0efe478401b8394865f04d48fc832e89ef0ccc3c08795068a5a6c09a816b23f213da3b2c069077250522a8c79b0f3a1fa44208f6b0aa11b7e189921e8da3167cb9446318ca256722e8c3f72422480227bccd3027a2fb226acab70a722aaa160c64f243d01b65f5917114ed01a6034809d0a66032c1de83b90d8a1b0c03684d50582174427b8587132a28fc51b863113b917461de972c85830ef40e4806900da135416082f90ba2161c1e2916f10821ecc90f959d0ca220ba32ec16b059117461de809d0a660ee436286c309ed0b0603481c9077a0ee4065809d00da14cc36286c30582161c27bc5d509ee05940f1967d2e2d0b061e285d10582276a2e8c3c522561dfc3c090cf0f561b4490f864d28c90b064bf845513a901b604e8533077a1b1403696b923f21974014814880db032c1de86c30d8a0ee404e85330582161c034806d13ba5cb44ca8a3f0c6228da036c3bd0d861b141dc809d0a660b042c3964500d201b40e4448b8c4e591221bc2870c5d01b631383c500da0dec4bd89991356590c8ab8f1a86f70f141899531243e0f544ec82c5a9361eaa036ca332a622692034c3b514060ed44e583b5077a1b0c16286c5013a14cca34865d0aae0ee4160859d00da01a436186c50a660b042ce96450c4e1ca2160c4370ba101a6065862b05821adc1de82c50d8a027429994690cba053468e86990b3e1b7c3b28677065214b489b806909160dea3b2c2c51a3a1b7c1dc83b50b3e4e54b22869906fe189ca2546df8d321b7a036c06d0c651b7e28d95ba886b10d46f2465dac8a1a6427096b923f2551432e406d83920b14b229469013a14cc34c83bd076a1b14430899d062601b427096b923f21976b5d852b05d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8465282eb192e0686b21813d09ba06820b6c16d01960ee4505416d8d8a0ee41de804100d205b41aa82a30856440c0b58c9b19521ae4036867f191618542378db128a213e614380e488571b141dc83bd00d205b41758a0886ab2a8c1758a9c82db00541dc83bd00da0ed40b689f3185605ac36796430b52528c3bf416d87720ed41de806d13e63bcc0b6406d877227341da8069002a01b41aa899887f3273c4eb853513a50d561898354866b1ae435d8bb085d713842a094db05d60cd40ea95e086ab272c4eb89d904020fe43d490cf1262277219ac69109c2150429242cb885e5702034c041002a032c03482cb17e22fac19a858917ed0cd60208069076a0b2c5da833501962fac0b583b9178a00545f8820106aa10ac9fe4355976a2f141e28bf68597005402083bd019601a419a83b905460b2c8818ca102d60d54b978c9b09f250843f387db17ca51f227cd5691959066e3cb879b0fb61cfc3f4947d033616a4a1043558772010403482a30596440c19a80cb194205ac00a8ca5195a0d54237c63708823242216d15127390d561dc82a322061aec33f8db110520a1c07294ca85970cd4065804100d228f41da8a0102d60054521820103935bc452540698d2a1b0c23784f9085a0cd416583bd07721b1403481c9026a04f4a6d8a0883933d740b68a0910da536cb8381d500aa0494a73803480d30b2c19a84f9085a00541de83b900d244ac0b5877f0f0e478439f960f2d1645c2034c335085a00543628135027a536c51886c5026a536c2168335027a0b2c27c816b0cfe1ae400a80cb077a0ed41dc820103920d5403489e689f310b419a82cb002a0ef41da83b90d8a1b0c27c89f30a9e04d409e94db13f1153e4fe867f0d720804313970f029a086c75581c98392361a292d6bb0a5513f617196870eed13e634a86c308dd10b61dc89cd002a275c19a86c3085a1a54237c5330f4910b63ab899880d301a410d8f791ee61ab47bd435587861e4c33042cb81960ee450583b9002a0ef436180cb066a086c51c89a70402189c8fe970f0596053402482c909f90cd606583bd131a00541de898f077a01044c983bd076a25fc19a898b0d2a1b147be94da866b10b41aa83350fe90d561aa842d8a6a261a1aac5ab0b120d5454b4387a93a432a0aac6871c2101061c3842d065a0104065912b0efe45348f0815508de384433281f3066305ac9b783310aa911be30f846e89ef14e43514155870e0104216846f002a0ef427b81551e6e2b0227bc387008210b48958789104611bc29d921888df0e1c216804101960ef423784f7130e44ac3c087ab0f0e1cfc5589709197113de1dc8a0488df00541dc8c89002a10b4065846f09ee05ac65b44f7802a0ef4554446f870e0104216912b0efe4784b078015197510b62378387076a005421680cb18ee1ae40208c5f0c3e12a431b844118cd12a633d8eb488df0e1c1da8015085a01046378c5b1e51115621795e0885b0ee41da89f3076a0ef44c1838700820804216845507f23d2c3d586672a51115672c86510402170c351442d876a14ec4fa43d3aba231821c3c06d002a032c1dc8041076a272c4ea89d7139a05ac6ef873f0f622ac44ee41c98ca20c72036c3bd12fd01a60c6813100620e1a020c04100da032c1de81c900d20b2453a41c980da01044e94069802a01b44eb80690d360ee46d189cd039227721adc667290101061dc83b5077a032c00a869b008201a4036835a870f1a646e8818b1e5603ac0f5956d03d216b422f435b91fa10fc220844706b651a41e4435b84362e845cf838714d62e5c100816b1ee63f349fd818a80db01041dc806d06b610fc223886d1eba27841e4d5b729a90d6e1dc806d06b628221cac2870c650d6e1dc80cb077a01b409e8a9f002a5cc41ad823f0bc618442ef86a286b70ee41de806d027a0054b98806908ea2a92145c6850c361a7a114c2012a99087631485e28393162479041558c4a296a09fd65b07ed01b609a869b002a1b140368533275e4ae2036c3bd027e22940aa8041019626344c0898700da262c4bd85df219501b634c884d00d904fe09a804100d2055409e80cb039221bc10083b9002a0ef410d869b076a087409f838d1f9e151c270843f2e0e111c6e88f732e4605ac04695d313d104fe44583d3027e27b210ec5c322e507264378871142e04fc4f1415580d2005406583bd1472263c0b58603148904fe34c806d89c2111c21f958c80d30ed4065806900da04fc35c89fa827f27d430f8da5013b18dc22089f680db01a41dc83b5077a27cc065801500da2ecc5368bb1175e080426e84f50fb21fd49e38bb680db0ed41de8069019601b409e8a9109ba29443108ec50d4501b61da83b913e601a41da83bd151e0054637820115fe188410e954c80d30ed41de81350d8a14cc9d7801500d205545d740698a6e2a4c09e8bb280830ed41de804113061b141dc83b5077a01044f9834b026a00542ab89fd275e080429980371cf101061dc83bd002a0104034973101961a1c35088190fb201b409e844f177d01b61de83b9089e2a7a034c0cb07720ef402086bb0d0e04d41da809d216a18dc0368068813b1b141dc869b002a14cc9d78be480db1a1c35088190f2a0d2c03680372d3501e6874862c80db05ac5054069953a110454d404186661a1c15183c30082139c73c8ea11032) (ReplayFast.packedGroup 6 0x390a602c1830ad92d565aa8c0498a7381c6298e011edd3686343904a987f30fc29b8c329af313acaab4d6d988614dc61b4d658776082c9458420995b32b41684d57827a41826a6c32b229534fe34a84e12d7210fc3bb4d2f9b3211948404d298d061b32332c6651a3719a427a4d0f8ae2108a686c43f15890bcea2582f2825b04b41bc4d09809e014c0e346138c42184a65cc4ed19712dee31c863716f533ee009862e99d318846744cf9824e5642674c61f1341184e3098ae685e709a417982d08b9f187c2e74813abaa2b521fdc3fb10250f8e21f97070672111c1f14ce5887a312266dccb90291298609e8a60836f512c0db4cd5898618ba40ec6c3103932ee35d8c7499731a64b194a6194c218ec5534cb783d24b1a656cfdb05a932a622383c8994f504c2f14c73826a31cc4524ca58ae21b1a649d63108ad1cce27487329923082c20f4c89ab5a4cf4b7d4c8589c619e21f1c4e517dd0da635d836887c30f841f180ee9903005416b4c7f8a72273a26cc6830b121362620c51d188131de0f880ee98e74134a954c618b3240ca398c63b0e61317e8fb93eb243d317631b96ca98af098c6204c558c9e0fd2628c6b721a5312e1ef80ee98932b0c3504c47860a5942622c389212d192e328864b2351114e1e6963b0b1205ac2294c358b32153a615c57b0bb5302e05785830385164e1e690cf23c220042c3969b02d2164a1e9c6450c8e03ba1d0c3d318160f4c1d08c48897f1914a7b84bf0c590f4e1e983c32ba2308a10bc0db01d6085a528ca51038930863fb96ac98334014a49823f026a304e9f3901710c12a261de8a88981b4a4c1684aa583d249fa437caa5130d02de08280b6905321bc414476590de1d922abc86f0aad1d4e43787528d0321bc340463190de18c2350c86f0d411dde4378776879321bc1e44c0790de346a5fcc86f1a7d0566437815888df21bc23744c790de131a3a7c86f0e9d1026437840886e321bc1b8400b90de002a5fbc86f2381005e437801697e321bc9fc407b90de01ea19fc86f067d2fbe43795d297cb21bca484bbb90de3c325dcc86f255d2ede4379646976b21bcb404bb390de369a5d5c86f1b412ea64379044974b21bcafa4b9590de4bea562c86f2b4d132e43784ca958721bcadb4ac190de35b255fc86f24a52af6437926e804321bc0104ab590de5022558c86f283d0836437820c955721bc8864aa990de4be2077c86f01dd00d6437803489cb21bc2724aa5827a273a551c2010ce12a86998856a95330fd4143830529752a5e53b8da48ccb40c433290b4952b0eec2c193e295271dc43b04a8b87823db2544c0af05ad2a1e09591908faf478403645c1876a1f5a026c4e310de15c41db817f2aaa141424285c1009a49ba53ed5ef245529ee264876694f315c49914a778d6e2882537c1f52a5529b643786312cee00d2535c30f15951bb618986ec94b739fca058dcc94a358840e3407781f601da0c5c3a5031527b60878e26931f098caa3496f9e62187ca0c880e921b1b5c1dd91ca879718dc3fd43599b0635e41388d8e845b095430b822c84a70ccc12983cb06b123f62be83bb26c9235675c8d3504e63ac2454c6872ca122961db8efc91371524243488b8b325332433c3c32c1a431a0aac32b02a921861de80af05b121662819590906f09ec6c2482f8422562a414c6770c621ff614f83ae8fbf01549b347d785324e9c1d6833703e24a549be43a78cf20e9cb5542518cea19dc305942b04a11e96316863305fa5aaa3cbcd0927a51e4e6a683450cd619bc78e4777a25a3c323b2d51309fe346a3abc2310bc51d463a88e848ea7023c72947519bfe06640c98de88e4f1b5c2ea4725897e5b22152c2a51c2d1c2e00a82d8868f1d6c09e83468dd71aec31b948c8dd302140458df48d9f0224042808b1c651a86b0b96548d0319e4318c4f109de00d230ccad3061e2c32302d31301da0d52301c5710da613a434885990c3214aa2efc6810e51170e25293568b5b02f4261937c8b23356cb17806e8abf0a5c3174405880a570a1d8c67f027a3b6a0ecc1d90761155e04888d481cf044c98384bd01ce1c920fec0d701d6135a071c1fd01c62a5a2a8c3b30751139e27390d11e91153e274852a8a1f50c4001446f87ce494c9a5437b86f606f2037c03b01f201ba215c31f20b10deea83818e85bb022416e91d086ab044c26b42eb8abe2e0a142c089010a38c20e4d209050905b67d68e5482bf19d4303413f82be129a065c23f23ed01b631b882880d305a409f4041852e08f200ac3bd008201a44c98015008201a4521804100d20ed450080690082032c51e806d02da05ac1008041039201a60b6806d00d200541de83b507721b14175835508560dec237850f13f1149630283f68a1f0ee41da83bd002a01a4036816d0d8a0bac1aa842b06f611bc100816b2de228da237c2010d9e04f4100821b029a3a7c09e8201133a27fc4fa85350c3a143c6ee437b82da0ed41de86c500d20bac4bd898306f62652215c0cb077a263436283bd00d20bac0658a2f06aa05b40658015077a0ed4034806d077204f410086c505d6086c0a68e9f085614d475386ad1d5628ec30e89a6885704f41008c5d1d3232e21aac0cb002a0ef41da806900da28e436282eb13fa263c0d08a3082db01b40348041002a032c1de83b507721b140b68c51193e)) (q (ReplayFast.packedGroup 6 0x558c2f8832709d21e92193d469157e314c3404243a002178c74e8a5d063e1a6c1c29469294a090c9869135064e14cc2728d73009611243188ba91f2e10bc31e8f47266a161c7398cbc89cb2b34530866310250c9e2f19001048644d40a5930d01723a7452e831f0d360e14a3494a5064e35cc040804b220a03643188ba91d263e5c2f883a70ade15b460a8c7d14be2acc54d8da4864f1a8c40c87d9159a39ea121c5e31d3a0c7c34d83851fc2090a158d6c30a521b62121ca5d0ae610fc8009469294a2b341218b331a7e14cc29442438d36529456683850486096e2678d111b49090e1218447087e0c9a121c69b2002178c74e844701720c7c1c285e5200e344c81282b120b6392c11284e50486096a567c695177529762f18e9d0d360e1418f94a514ba11047f0904319a6412c29c8acf20662bc2825cacb208b1eec58d50438cf61a8c40c881b0fb23de452b8b2b0c722b3a819c6390bfd405e8088e5089cb10fc2f19469157e314c27295b294bb178c74e869b070a0c7ca528a5d1fc354046b94a5d8cf62b34728831f164a2b5452e9017298d314e19e8fe09657113c3ad8ae294af29642278a5694c31a6c34f88190f021f645308e5118a62c7629c8b2a902739444094a61963a40cc29c8a611f692cce34d8c531ca214ec5994e7b8cca39ea819cadf0c762b1a58ecacf0c762c72669ccd3203714e453b50178d72341c9e58ad090fb198c43e50119f5218e431b853916d9402e24095630e523d3c09fc4bd027d3fce27a8fa91c7e3fca68dcd1b0fe140062f18ff98d3618a2606d0c3101e037623680dc85630f9c05c94a51a26401c725907d168e0ac46d24261a89609846064ff7852e009a79dc5f321ee18b2651c0a301520f4c7cb4c7d8b0e156406e8e7287433cec1d04c3d90461ecc40c8795187a31f47e98ca29fe732748648b869fc3178c74e86e29fb7512c9a94fcfa89633ea7e6d44b036e098467d4803900618ba7e4cda914412ace559863b14d13f1e36b8ca49f77113c1e683c709ea313c26d93b495ff2bfc57d8b011d7b14e4227481395ee204c2ff4eb39d7a34e41398eb29f6f58748014faf8c5e18b415080ed29e53eb631c863716ad3b9613c901a9b1b133c7724b69852e0bda30ccb690c31037e048808d01a6037ca364d81a19a3cac2954bcd859e36041388d8c96d30c4c5b442b5856a53bc5e642b7861a0ada7cfc6391f3d3ea631c863716e93e9ea8e82bc8d0b369434285f896d30c345b445bd862616f26aac26b1d3a1d5a54dc3131a0d297e54d8d5514bd3e8635c86bb16b53e7e18687cc9f3318e431b89ba959b18e431b8acc9d0f132c8854a8f852e3cf21b8c03506e204842954a8195022a3c7438a9c9d5f143c7574f978c5e0244aeb8034987f132439446858d0a1a1c61f4f8f8a762912670cce1193d3df627496ee99c71adc35c8ce29ef7113c5bb4f798dca19946694f778a762de211ec23d1d2511e623c84810e513dd621e80349ee718f4ab143ed841a4d120f4c3a907da0ea40f483ae9edf4f6c967862c9ed715c42944f699eda2842791cf2313253bf60758eb48bab3bf42ea4f658b3229b27b0c17f0aee13bc242856c9ebb03b47bb4f5189d64bba154c2a91e093d3e06c80db0c913d360248d2e9e971adc92d4f458c722e1a669c6b70d72334a79ed6f705a13ceeaee85391e5b5c44794d58f078a0f1c5ff42fd8c660bf43164f23948608045084f218da61aca78ec0310ae612142114f158bea18ba789c6b90d7631ea41cc68910713c46241933e9e1b4a8434f45b9a59e16e2782c47f0c653c0ea348ec49d53578422f8ea90a553c0622d82509dfb12ec2694ef783d614ba779c5db0ba6167cb5e4d5f879a26523a8c7511abd3b9697085b89db7144c3054ed384aa2642762d60329d600d275cd3db29fa18b275ad4f30e5134c669882711a653aaeab089c49d5303ac8ce4ea7935a14ec4d44c539632394458d425baa0a096c16f90748ea31d441398c529d4332cc8474e9dad2611743174e9b8af25342749cba90c650f2e4c983cb13113a2e087963685fb0bf41504d7ba41e50142104837906e490c6bd8275200120de80d88371fe5125e24b96269d0b360c231902e9cfb157433c4e7b9c7e2caa73cc4b906a939be089932e9a5f34bc8494cb39b32118c8404caf8c4e52da406c80d0cb51b9e6578c5d196510a603084290dcd39b6b078f2d225539ae31c85f89cb3394461b85391845395e60d853b1851395629b85b09ca718dc40785b10b56196cb4382e303a24692721c0451af92a965d98aa5006938c6022933b05b1389e31496229c3719347284e17850e5ada708d16d1611381e9f38e0190c227b45444dff8db24c92023c081008a011ca1b4bc384aa2f0a552c17b154a11ba6fcc097092533e6808897e905f0ee441746038a86180a646c0f319191efe36b87be89ff13fc67c418b83d2062a374c0870dd137d633f8e8c85ef0bdc3174173870205ca6f9c05b23692ed6b1a8bb49bdb1b4ca9e433f811a0cfa6f5c67b22f920d631388348e9f13a43a74403860a100a6f4c0fd2ec11dee07d877a9bbf1aeca464dd59be636ea5dcd2651771374e50485391409374631e896e9b7b19e495984ff2c8136a629c8a369af300c422d8d789b4f08542be962d02465ab26d1c571074530160f492948307060c602856b0cee) (q (ReplayFast.packedGroup 6 0x17e43ec87950f0218dc23e9659089e2aba23eccc52d6e318a1e5c03d294a1a1c34d85e3016e4c3474e847d20220f2c20884938bf2394458e8a7688fb5294343869f10321f6405b82430d0e1a7c1228818866b5294343869f10321e5405b803d0cf6124c1dc85291f8e0bdc19a847d09fa3a3219ac03d07720bdc2948335294a1a1c34f88190f2a13f46d2475b97a6113c5ea44fd8c6e1d6a249c03d016e529434f8819070e124c80894851ca255ec53b44938e0e0912208c3891fc10f2e182926b0f9a18f4317862d2bda368ca7943878fb21f445708add149a2b7c29c8b2b0c6e3f1c00a83ca84b718dc32d40b7816e104401e94a504b60e1c72b83b90cf618dc27e853b14ee124a27ec6371ca2310a249c71727a61f4c249438784b602dc01e8411294a1a1c34f88190f2a13f41dc84471e7a0a1c14c884f0a7622ea12dc0b7007a0ee42238f3d2d261044267879704b652943518819103e20843c087c50fde20c44098c29183629fc14c8bfd070e22a48fb4813906202dc01e83b9088e3cf4b4984110f2e204c12d47fb88d61fec13d82751fe1204ea5286a310321e541dc84471e7a0a1c409829911773164b5b8cb09027529435188190f02401440f87c5099e11ac13d8273204640dc4099018915316c4235819904f609cc71296f52031213e143829918ce5adc6674831a94a1a8c40c87d1016e00f41dc88308f2f096c01e80b7077210443cb8b9b17422e64865853b10321f44a5288318c6e1fec249c30509251e5e05b803d0772111c79e94a50d0e1a7c40c879509fa1d6e1438299175a5adc5ee44fd816e1a1c01e8637294a1a7c40c87d10772311c249c2d9012a124a264c63d26f9096e05b84fd0546104401e83f1294a132429d86a304b6207c4108aef1182293c45f86ef0fde18dc2d885ab101e196c0fc81ff096a447a264ca77162218dc264425ba94a1a1c34f881f0dde02dc12d84fd082200f43ad83050636196ca5286870d3e20843f788190f02133c27994930c6e2954b7985b11cea4d5c73488131c911d6ea5286870d3e20843f7881f0dde20643c0825b0822133c05b84fd007a0ee416c82d1012a0114143875b0f2e2954465865b0ca6524c09d8fb30b6203f4b4382e319ce07e46f94797a94a1a1c34f88190fa2124a3adc8210fde20643ca87810656524c31b8a55049e16c457e8193073113f620894a50cf62bd459086870d3e20642948b030c6e3a3212dc411016e0a8c01e83f1294a584457288bb117a2b745268ad715be1a8c34388210fde16c40fc81ff0d4620843f786370ff613f44b740c190621e1205bc4110eb6030418294a50cf602dc29d8a7704b655c460d425b8a7629dc0cb85fe816f1044267825b0eb6030405b8305294a1e5c4278b5118522a1412080971c31213e29986870d3e20643c0916d0e9a29823cbc56f11522e823add4a508223e64267875b0f2d20563438fc322d9204e2808ea28183096c20894a5102620540608797109e2982531d46f22d92986530853b14ee17fc5a44a6196a21a1ca4b85ff026a1ae49e28b88909f1044267830d04823ffa3cbc4cf1a2e3692060c4cf294a19ec0608797061a2cdc29d8b3e902b10440cb825b0bc6111c74e881300fe20da409c411099e52947cc875b8a661a6c6d283891a211d3631b863916f10306a5286a30e0e207c3e284cf152e369433194a52ca2030467f47078c6e18e459c456f8c6e2f5a264cda50bfe2bd429d8aec84b75294208825a89531f441e5425b959a1a6c1c4825b1d4e29dc2ff8aec84b72b3412d44118af200f436b9123095214cc2bc803d0dae132473784110bb5132634d83892a0252942f18e9d1ae62b3472889ae895315e401e86d71d3612a47458e6f290512a6a52803d1d361a6c2f1857907463e64a808e9d071235cc7288da50d762c121e5cadf158e37e452643a18c6e2ff21c9cbdd17362eb44278bd88413394410484a8848b1f643e8867b0fe238fc33484f5170e2adc6fc8cc484873ea431b863914c61d6c59c41978c6e18e47bb8b6c81c730541e5403d8d36178c12182a3032e122422083851d3a005471883930562038c1f383a1200640746c98fb7044a00f4122874d0e0e20547228db920f50e4e00a93ad0db24e4a071c69b0486065c1c285e3002a38c474e8445088251a4a5282b105ee2da41f3828720023b1419486a31032038c3ca87d91f6e0e4c57f40e384860ac440b90cf10321f640cb84411e5a038c227875b187a3eec5cf444d8902558c2ba80bd0e5213240758aa085630ed414c82f6832f090c2f194690d3615bc1588e9d070a14a41f382a3261a052c89a83a1068218a434a8ec50cf2012c02884e91f6e063476c8e451f22364c0cb844c8563090c00a856f0a6614a42f194690d36111c21f8f3d052e00d421f88130ae60ac252ec2970abe18cc32284868adf090c29485e30d362974274856f14bf4c3489a8341253d15be121801514ba1a6c2f19469088e10fcb618f3d052e00d42b786d894bb1a6c1c282430a52297489a818d002a2da41a0814b05ee0a1c2f19469294a18a43518ec50d2a206402886790fb20b6426d89ed09ea30545404a5d848600545b4869b0bc651a4223843f006a204e2b784e10c521b6479d97070d8e04ac28087588adf47e470795128a535be4272c05104cd090e2f1900114ba090c21e84450902) (ReplayFast.packedGroup 6 0x18a489a94d32da65af42fa80eb2d9218b201ec03d048a52940c9826f05d60cd499294690d3619ec36c839305e2206420c86bb0fe218dc6148c1b0a7613641e58c2685e3300c5fd82f10a761a8a19ac1f90cf60cd435d920b0725106612f8c2c872748043518c430a76308a19acc03181237ac5fd42f184be2ff2175d469076e246c629846e84df00f4122858111fa0bc40c9869b04de236ca528af715d23cdc56b4245a94a064c1228419007a0cd448d960705d6480434188190fb20e4c6128c27185214dc2274419848a00f434d857708320cd436c90e4866b064c12294a50669106601e8193048a51a4a5283cb066b07e472882eb9ada30b412f86a2848b064c01e94a50d3623f419a824508320ef417b82eb050e11f2122c193007a529434d891b04890cd601e88fd0832009c1439469032e064ca52833508fb2bac5748ad71e722bda19ac3350833529401e81930d36091612281f91ca22bda1c9c6370bf1064e01e8419294a1a1c34f891b03260e4a20cd4a50d0e1a7c0c98acd1ca21062237c581088e10fc56280350a0605ec05a439390321e541c982590833097c592439384be2bf21b4c4471a190c9e199839885e3111c21f9469076e314c552850315890966a4784f92d6d065e47e857d076e05fc7b087df157a20a4178846e832709640c98687007a529434d867b0bc63a74314826f2902206440d878122da0c9c79d83690726065c20c853b04be2db220cd6cb17110e4e1c9825f16ee13645bf43938d2a2dbc5bc8dd10c1d0c9e34d803d04b2178c3148447087e51a42c084e3064e14cc2838ac5028a3e1411d86950c5e0574aab43278d3600f412c826f28d20c9c99283cb0db10c9e0c98687290220643c0916d10421fbc40f87c5102e096434d803d04de133c2f186291d3a5294193825f16fe2db43fd94970b2616c409a8a6f1f590c9e223843f0d2a2e44193859316b90da62f1869b0c52111c21f94690b020ef49928e3114ba1b6401a83692a125c1a137c8fd0725096612c826f007a0ef434d891b05ee0a1c17584190d0e520440c87952c0e316cb5b94850c6e11f429b8cce88335294343869d10321f643ca8259007a09bc1de82f7050e246c20c96b70d0e581ca428637199a113c23e441990321f6412f8c65089e318a208c3bd037a0b0c21042eb8afa0baa1e5c7330795096601e826f0bc63a74a528687077a548c34f833510321e042bb81930d361b646e3808106d21044851825888235c0c0bc83cb9b8e15dc1de8f110e9e2edc14982d086d3106420b8d72866b00f42bb869b05d7534419a426f8d36178c74e826f05d60e1418f8d73226a4c3402580812bd63a4a175c26f0d3600f412281930d0e52941e5836914c63e8417585370e9a52121e5c3bb0d0e15dc34f88190f021e543ec916d07962dd45bc8b5716fe3a5409a881102d202d21e5c68704be1a7a137c69b007a09140c994a5079609bc1b443cb8d0e521cb3d43698d0e1a7440a88190fb2097c7bd8b7484df0edc2bb8f6102fe590405a424591fa09ba0c9c03d0d36064c12283931bfe0da21c9c5e3088e10fc74e946908220c7caf78325077a3fdc10980a3297e00d2122c69b03261a1ca528393048a1a7c40c87d917961a6c2f1803d09ea136c33483cb1236297a1e5d4a50e0e36921c9c69b066a00f21b4c69b04dd0cd61c285e31d3a09bc1de891b1c6218a489a930d068235cc01395ef13da003419293451b7a53942f8862c84df178c74e831f0821064ea3485e30d0e00f4a52869b032609142c0843f088e18a41378533158a4ebc27086952886379437a426fa94a1a1c01e88fd0326091434f84cf0bc63a74137881f0f8a529412f87fb179109bea5286870d3e205c47e856f0e0e246c12f8bdd175a13642c98bd4848b2f4c12f9480832700f447e8687294a0914a4088190fb2064a12fc81f0dde20643e88c0c848b00f427988fd294a15bc29b87071b8e0912129c6370eb5091638386870d3e20643ec891b28d218dc1c9875b0e9e191ca644243827a533c6eb869c841319a46d241f98c7218dc5a541939ca2199429b8bf2816f32fc6318f5b155900f60c9803d016e1a6c60e94a50d46207c3e281f910321f642548529048a18dc6d286650d762ffa0fcc4cf0bc63a74a528ad717362e6431b87fa807b07e405b8193007a529412183b90a523f1cb0382090c6e309460d8539048b309453f817117f9090e0ff90111cb107fe35188190fb2090c12241f9832652945cd825f174d064e34d85e30c5202dc89a930d066a0f2c294834103f232ac34394a50d3e14a441087ef10321f643ca878103261a1c34f88190f02524c2fc8e5106d1064e31b949303264e4427a4193998233146318aad1022064c2d841f98d360cd405b8bcb079614a426794a50d0e1a7c40f87c50bc618a42f28e9d03f207fca5287fb152d07fe1378ad883f31a6c5e586870d3e20843f788170f16207c3e288190fb215bc31b8bd315be29c447f8bc9175a395423485ab09ea094c0ff81f9085312c421443cb816e178c74e94a50d0e1a7c40c881f0f8a0cd41e58781095259ec808916d092512a605b87d90486529412243cb8d362f2ca528707152e133c3fd84a8866b529405b803d066a0f2c1dc85291f8e0bdc14396070d0e1a7c40c84fd0bf21e543c0863708fa596429c8aa689fb581c343869f1032)))) (q (q (ReplayFast.packedGroup 6 0x4fe06d847b027e18b232ec16503ca58c49dd4173866e0f5c0b9460f8b021f7a1efc3bb07be32422f7c6b71975177e19b93708b8b1adc46245b589021e922d6d3a10902141a191c32321fe5b5219cc29709c908de1078339046e01022c9c3570069161614b8a888ae70f4c003456fa21618b431980a50aad15663fb96388a0f30fc316447f88fe00d227ec0af077a160c7008a8910c24f9c0e18293052e4c4c091832529ca5282249c3b7092513962bb957f016d10462748410898f3d3c3a544a986ae18bc14f80348927160c240956312ba05fc0c18a7a891b20843f7881f0dde20643e8936d1ca5116e22d8bb2800b56440028022866b05ac97b424f9c5217b472d40ad876a0a6412782671e0a02340568abf17723d7419a447d82d63582237cf731e91116e14f8bb8886b17fc61b40ddad820374a5e4433890202f2053c29926e216b40538b94883331b4b2c8a908823558c9d0863d2b3507a614c937d0c8e07a21f1c53f07c5101e19e86e287db206441187810f2a1ecc73643e38b32085a1d3c67b0f561eb443e87f08727152487b43878d6e1b921aecc7f13a5064e99a93db03250136026887486a3138c78e434d806232e20ebc637249506760eb819c816f02dc536433f81da177a0cdc13d0335062e564818a866b041419f42178ae639349e24209861a1cc20a5c687186d038e33388070f0246ea06fcce91ca102de04780930ad502d61dd9522807b00f405a9001041202dc223843f01be2b0cb8340b7842e4004104930d226a02d406f85e3007a529434d80b70a66038c79d838d2b223f2495c834d00f253cc316863d0bea39cc1f485870782568a071c53301be178c34b869b09d2564495c93352c26318461a86d1086a4cf41498334816f02d434d9001042e082489a80df0bc600f41c6959101c602dc0a5834d877a3cec89a857d14a202a49e780a3287e18b444983d2816f082400a94a50412038c35188190fb21e5440d80b6866b15dc1de8ca3038e485416c40e3a002082489a9591261a02d406f869b002a038c2bb80272a461ccc78882930db2328c1f640e3841244d4ac8869b016a0e3410b85e3007a529419a83052bde0c9406b810f020a061c071433589d20054a52869b05b24f3c3168d0f084605742a394c318fa0d42175c3bd2a45085e8008209007a1a5c19b84e52639082601e9001041251a41f14209a94a0824ab087bb1f91082605a94a5007a085c3518819103e1f6437782091fe5085e7d48707159a1a8c40c87810f2a1f6427a84db0cde534c8dd83371f5a0bac10b82f18c6e2dfa130c26105e50bae31c863716c50b3e40780dd09190b2e33d825310321a74331930284a71f6468d4217ab320f14143880280f3085c2ce85d3097a01e205bc5290cf60bdc7bc825305960a1c05b41938d3215c40c98e9118c10b2e27d844f04fb0b244c6426f859e2f346bb424584c60dfa107c339100907fe76280350cee116c29841d5a3f25ae4270853f03aa336a0dcc2150afa369c61041938ae2222a05ac03d28d202d4073c43f195102d634d80e7257202d20b7cac316d21a8205ac0b501ce052e34d8547099e423a05ad13501ce178c01e869b0a8e564405a83b90c521a5c0a581931d460b64054816e8327246c34b83b9226a178c360857705ee3cec0c9840108260b0c208837b1dee1fda0c9c3b905b202a40dc826e829700f42f1869b016a18a434b83b901ce151c0a58ea305b201440b7c449263a10cc165414b816a039c01e85e30d3618a434b91352b22151ca5286c10b0a1a8c0a5841306364d5c0b794d306c251a429587590ab2168c263416f90321f642c284db0aba13d42f7825f1559052e1dc82ea816b44d401e9591261a400434b814b02de0eec05a86c7082e071ca22805101b211247498433074d05bea5281fe829700f480086970bc6039ca52869b0d821b140a58577048a0cdc1eb8fe30cf206a426d8421060a49aca79862d0c7a1a8c40c881f0fb21bbc27a8fa90ca9052e34b85470b0a052caf984e906c21e94b85852a82970cdc73e8fe281cf00f40c6816f0a6623f436b94690bc600f4a52827d032614a41dc94d1069a3f1c99d831b05ee3fe479d814b1f92039c10790f50b6a101c1e9867b240239dc659881b10de1b9a073c6970dae107c07383df156a183c6a5836e84fb00f434d816f0a6651a42f194a50c521a5c13e83b929a20bc47e3841306363cec073862d0c1e5c2c1b38efe81cf039c4a883d284fb405c7e4416f82de00f40c6c44728d210fc1e4416f8326529434d83350dae23f41a6831b07723f1c17b816f060a51a4a6885290bc6052c3149135031a09f420380e284fb1b5c20f820f0b8a16d41e98edf289a425413e434d87720b6469e8424866b00f447e819307723f1c17b82870a52178ca52869b0c5238c434b82f102de1004209831b066a1a8c40c87950fb20e1c57f8a57065a554c32e8398866b44d40c685e30d3618a479d960728d200f4a5286a31b4a20643ca87d904a60cd41af94d309b613d405bc637016d0cd634b814d0c1e1d441e98995069a161c4a342f1877223f436b82eb85b234f4028826f88420d7498e419391fa1b5c2f1869b03261b141d98245226a584c7758ee683273f1c0c9869b0bc60916314930d1f5e191432394f31e11064e36b86c71f8e00f447e869b066e0f5c7f18f2b0bc6) (q (ReplayFast.packedGroup 6 0x10bc89080d10a1a145428490271e6612d40e88df30dc235cc08b91130f49034606d842f2242044c80a82e3021a35f40838e1f007202140888fb101a2148479982dd095e408424a90e90b32133a16ec1cd085e03c40698df30dc235cc08b82dd0f4903460868d7d02223ec48128113202a0b8c02d81071c3e021407880d7204e16a425a81d1234e03440c881950a9236047c047ff946208044c5456b8902558c28387290ad612f43ff86c695d72b942f14ae9848257fa346c68d078e18fc8de4417882e0702572c481067d17060bf82990b812a261e1806890df18c4ad8803486730ef416c82d101520ce2430c0a905b102de7dc8073053e111405b47bb80e60a5c9da84450c61161634986d1266d15ce4378a1680cf0ef403393e71816048c2c240678ae61614a8980670f76160c1de86c70d221b622c2c43d088a51a45368585006915ce21e83bd0b061eec36380670ae61b623ddd4690b060ef43638067015e43d401394c1052608322b9c3bd0b0602bc0e294690ae604c409792ee8ae7019c5368e0080cf160c05783bd0d8e51a42b984410bc6019cb0f931b0422082ca5d829301de11eca60888b0c5915ce2229469077a15cc9f38c0b0246178454482971ee915ce2c1931b0bc22182033d469015e160c1de84410bc6587c98d8211041652ec3dd857300ce5562570c91b014d2a66af78cac92af18e43c945c18b82255a034c069026a44ac3bf878123c21eac54c92ec80d3160c05783bd27ce07140fa80688f2719f43c94adf87720a649be80bd09863d3c87c8cac818318e4186916d0482030256cc67f0dc92b5e1208760959b1adc84d4aad90fa480441187b31c360fd2414c0f9234d1eeea3483d28f2f40dc83682751b5915762fa83012881143e5918bdb04822df2273c4e70c9a55021ebc4bb18ed095e2878eae83df0074987418981124c02050ce85206d002e2228aac800b0ecc9f4829f066e001441491d903121b1c20b8fe307ae1a641bf87971e56507433c86a100a213fc01140058d2e0cdc33c84ff1fc60cdc34b80050c5a1e5cb6e83d700163cac1bf85f52b79002e7f18337000a18b40c493e9053e50741d9817707a608440e380a10d4100160c483b30d8e11b43cb86971fc605a419b96dd07ae05cc36b867909b600147958257049a002c674855d1032207c3f2875f0aaa2b340f787bb17112b362aa81ef1ca25c1c31c86e7167a3f445c041ef971e2cc40f78bec8abb480435197071979002eb8382f9147a15543f39143138a276c81689ac800b3f8c19b86970cf204c49f4829d2dba002c0b9817717ee535400244878a8e423a002c6d72572151c0028417211d002e9f487970d2e0a7c19b941d1fc60f5c1d980d701b619e495992bb219a002c22d821100aa0e7a0c4c1891fc615740d4c33729a506261d983d71fc65b7436093e9053a05cc0c494ed11fa44fc0d48421060a0c84935943d159a00f4674917b090e18b431e92b90d46207c3778658959b4ae42a391272172290c12ed4e3149506261d983d71fc65b743608acd066e50740c490cd003600c45f7869904b92b369288e9686670cb41998ad6959310f401e402d805a3c047624ab78cf641aca424ab38d1e47c2557c63927912ab621e8bb2903b1afc84185f883d33cfc89540a7888a0ed4219829926fa02f47828bb9157e4b749d380a7225207a48668bee8a47150c29146b38d6647c440e4aa78d1e485a158c91b05320ac40398528954b086c74f4aa189c215043489537153710fc75486f4952f185c18682552da245b2071c6391f3e038c9e44a859eda4fb486e4a818c423e7a53fc6212dc929ee18990888ce7403480742458cee19cc12241b5836a0efa538c7b30f121e747364a6f8b665862536c249048e00d2531c3830d260e32530c6b72e5a33ca52fca4b079a2802030c061011612ac8e84a5d8a5a14bc274912694af09c46c54a5588862fba2b7c519223511362b78492873315d4226900a872b1e2c27c90dc83370cb40b58a55033611b41ca839892bb0c4c62f456f876e15dc240895d030616cc2b7433f8c660cfca114a55827a05ac36e8ed126c5293e270843f088e1dda526c23f1bbd1c9e4d285371351148e2cc85710e4d147e28d852322250b7628f85192225013e0278d2d0b65037640c88170fca433c06e40f781ee0b724f6c441007925be1868313136d254657c951a856b0c2c15a494781da497a465ced31301200e0e388030389231613b8d9085a75a4c42482d2917f4acc24348bba9f23c92454d2bb0e51224e3498f20911712f432444b1a03e12c4813487d99d20fa243ad72d0c7e0f52427c997061e267a418c4c10b491ef61de87bc9053512caf183a8904318dc3a54269887a11146244163ac4600d412485e282b3058c3fd815904d108de1238236902b16248ae947c902715d47b148059106201c3e982ce9007077c10f47fb8d323572096c12d0cf10cee19d8eee8fbf18545e047cd8c7238fa2dac4e90b69108e2ba848108451e9602b80348f2f0cdcaf9475b8c72185c31f875a8f1718e43add45b27911d662c4885e8e9b18fc94641b7846206da3a5c6150b890d466428351088e2b0a399c5e300ae1a82373c6392e491b8e58b8f148da310f42228ac28d8b1adc35d8b5e8d3b0f748c646658d26324c1ba450f8006143c1568ec8868f26944bd83471331) (ReplayFast.packedGroup 6 0x4a40f3808f0072027c16d80ef097a40ac17182ef05d2405480e901326260e94a1783bb001a0dea068c46708ca03dc81240cf9afa03e401c8ebb00b600fc0ad9021001e12b40e8808b0a9a16446ad91b10e5a467c3a182db040a0fc404cc30926264052046c08d1f02023c04c81e7033a056c810800f00723aec04f805b007603e403886f70f6e033c16d80ef0972147a04cc0391d763ccc0698d7d007603e4038832f0ded0236007815b204200e475d854d0236067201fc0391d7606440cc8db91c3d003e0ad902100723aec81381cd001e12ac257901f204640ac01f80d31afa00ec32186f70e4214840a8403f811a4092007d023007e40ac0e69025001e02361b5819c801f00fc815800f203a073c0ad9021011600e475d80d31afa00ec07c8643011a1be437e82e105ce1c143a490150132387c16192bf204502660e780391d7606648118d4f02460814151901507e2370201fc00f203a073c0ad9021011600e475d82ef0132387c01f80f5204603440ce808d80b60232068c0391d76026470f80f5001e407417781cf039a4094813815b2042022ca808d7d00b6118c8e8901f12c2034204cc1cd204a0264721809f08c6408c80f81418942509a04cc00f203a0bbc0e7815b2042022c01c8ebb008a35f402d803b01f202368c38642801f408c0ce902703e2027c81184bb156a404c0e6902502b6408404580391d7603e4007846306d6407c815852105d25654799400f81f200e475d803b204e07c404f902309762ad480986430df21c140078e1f0332026464682a3202a0bd4995400f8df21c6c37b91ed0df603e401c8ebb0076016c0f8809f09762ad480983c1011a4afc6dc8aab07ae2aa4151819120560b6c80a85bb03120a349f9800f039605020e6d023204e027c25d92de836700e475d803b096e12e48109417203d048601c8ebb0a2a04820adc09f02b6408a0cac08500723aec04f811903b646842e482db0e461d4c382871d1f6105464238f32824f1524874412381fa4a1a090d66b1e65045e2a694f0809f08e48124039a046045c80f804f204a45e46be8463204645e46be80391b72387c02a8dbf0dee1bf439087e1024e13cc0a8812102460c1c7994127809e40940ca85a70a79045e08b803920465c742208450822f045c70f80391b72408a08bc42f02423ccc0918f8103a6049c0928117009e40940ca85a723ce46fc88e87470dfa33ac7d891db1afa36fc2339023205212e488d404f832a073401cc0391c3e06cc7d881ab1f02072c0dd8191032a027c81184a1284e013c0ced1791af9013e80f85a701f2081c3a387490df6013c7f68d7108c6102a027d2bf094257f4163804f202a404c2588dca8073408c1068f81035a06747d884731afa065401c840b8e32409201cc08f01e606442d3809f0072509c80f84631b7e1be437e87050e92081c20581cf204e407425d84091552404c6469014807300e40798489013616cc38490270e92102a106c19d1f6211cc6be803901e602540ca857d0322169c04f816919d6070c3a286c30e0a026c2449023029e17520cec4731afa06540d18f812c26408c079805b0b4e16fc2e590e9204e40948108239033a153480f82db110212e41064473813e4932228c4b9013e134a153c2db01dd00463db872108a200448f341958b6e17dc80f82a7024e048409191351e663e0424481d30ff64b2c39191bf223a1c143a38473204a14bc29685870d22307465e8bcb0bfa35f48ed8fb12046128470f8dc9032a03d4a3c82048bfb1bf42318dbf2046128470f4473854e11cc2a345f7854e17dcb8e81252c063dba2fbc2a700aa10bc22480670b6e4d6ca8985e30bee3dba2dbd591054f408c15384ce8a3f4d3480f42a7813e0a9c876901e854f140c81284a1092a387c8109179054d0c1e9658f80854f35f411cc46303ef109c25595511b7d073629f814c821b048442c40f78a2a407a069c09f010103462908f32813f408c0898107021a405470f8d7d01a208e404f8aef1fd90346068902b021a35f40888fb1020e387c089901501e2034c37b86f90df61c1415381cd06d640941838ebb0a3e03dc878842f02ba17f42f1850903ed03de6be805b010a407c25884650a0637a407b9029203a404c2f08fed108a4a5c2448191032a44d4a178f808a3f35f41b590250b6e147c80f84652052133c24488450bc23fb228fc36b0a1a40921b5c46708c640a40ae901e839b07440e68aed204e3ccc81284630a42407a153c113202a041c70f810d1afa0344815836b054e340468183170c2212ce31b9450854f5184153862b20250dae81096e1203e0344815810d1afa044c80a89a102ba371218bd3ab13410c1e37e87490df21c1437b805b1a02340c0cc8d4f2d7e081c1028c8d060e404c315924b019e4082156c3a5202507dea898c0681a3044c80a82e3021a35f402d81071c3e00e404281111f6203c4068901f09661e9481284630c861bdc37c86ff1bd21f24382877d203a07440e581cd204e3e04799836b1fda4a5c15681f71ae60c5a1b5c12901a64c2c34c836b0a3e2fc2577c5e11b891e960888fb10f4a2bb60e881cd204e144479947a581a2407c2598113202a0b8c0868d7d020e387c01c808501e237cc0868d7d022640546e282dd8bc235ca068c113202a0b8c0868d7d020e387c01c808502223ec407880db01a6))) (q (ReplayFast.packedGroup 6 0x8be35c86bf0f3a1344afd93bf0b1e08bc38942a78d861b04191428f8cfe18e4415428d84ea0032144c23f056109f607c82b0849f0c341878b0e8473172c45d421992de213a107c29f041d085e5358b0682c710f40b141c9861a09040e491ba841b3b743568efa840f08fc4f64205849e39c20f3c67f03a507764be8751132d074e06a89db03ce074a06ac20513ae03540ee89dc840b1a4406a854109c2277442e81e713a218dc4e781f713b21a243a685870b123d0429589d527b60a3c10b41f78c4e2acc35786d5088e10fc5f7838283cf110406a40ef8626439a06ac0d506ba0fe44ed8205040d035607789d1139e081431b8def13ba266410680d503ee1d2c4ec40d593ba275c07789d10c6e37bc35b89cd01aa2a8c189897f03ce20320fbc0ef03ee1d8c04f420d840a07dc103c20709162762103c0ef13a218dc6f785c513b908164e78623133107de4ed927513ba276c34180ef13a218dc35b90ae839f15ac1cc40ef839e03bc6f789dd07f215ecb2286d30c22189c4ec89990c7e1b1c4ee86b7002a1e2c4d840ef839e274c42e820515c226c431c81f70aea03bc7f589cc840b073c4e989dd13960814033801512fe03444eb820713aa204c07789cc840f0cd42c48f56840b073c34889d3136216d431c81f7a0e227520e7c9db03ee073c4ee8683139e3cc440c87d913a64eb422789d483ef273c4ee868313ae1e442c385890b3627520f3c5870b1234ac4ea41e1a96a35ea0eec85d0d22138422096452d72274421f86110c4e1ddc31b89d9139620e41e680e7139107562bd938682c3514427c816083a7274431b89cf13ba187c72841cf88820d720e6c3cf0691072e09e87928367281c51689d112ee27920cec0531015066602b85e2832b0f344f7418998662ca45f1916d170905be83e907708c6364a0adc689237905462bd8141802a1b1a094c63b0dc9048e515969f132504861ed952482371a64afc411787a64df207dc67d0cfe2e7207cc0bd048e09240c284850069037626e80dc81ef1c1c72840f5ad72138421d8bef03a903ce12a800c81ab273406a89ca81df4eb44ee84e92d0a05a49d0858701de1e6c41f87b108e2272c249843319f239fc4d840efa75a13a49d0858713ae1fbc1fc85aa81ab37bc35d86bf0f66266436f89dc81a7192c2e8409999d20262068c6d321b1033e4048882813f47f441a805725c102360b5881080f7335c0468c9719b233a403d8c6f078a2ab204cc87d2402208c3d9877880f701ec5c185df19b20f04264887c811b01ec5c1808d2dba31ba046c07b17060ee466b8ce912be023431b8cc1088a33645f092011ebe205c11f90cf15921eec0b7407b813e026464b800500f631ba04fcc3117c2027c31c8b27017f19fc06a4099964e026404fc6b719b10266187809917c2026e31c867f04820e5204cc623196902366748e5119b101ee31c8be11bbe09045934071878e46f2037d0f11ffd018600a8507098253cc2d18bb701de0a4c656405ba07242f42f690aa809f40ec2f590ac807f444c2f1403b9b0a23146d9403986c257ca007c9971eda267a006c15b001e0034008c15d0c5900360698d7d001e00347d8815b204200e475d809f2052408c25c80111e66050470f80f30076119c812850d0e1e409c24484ad03b604840ca87231f021cbc08b403b80723aec08c946901a635f40ad809f1b7e1bdc39091e72db2076c80e9027155618b2008c00f21e212e4a3480391d76034c6be803b001a3ec40ad90210116027c0f085210e22409c16d84ad002240740ee955900f640549d580fb1be50046a34809f254e5562007d02322f2408c0088191001a3ec400781e1203e00e475d809f1afa00ec01f8463204a172c8ef82892a5a0fc48158061009e387c02d8489093e026c28881c507fe1c0c8138d1f203a1e7c1a58c1e80b700347d890231afa00fc80f846300b5013e2e5804e80c303cc70f804f8942133a01fc0391d76408c008815b2042407c0068fb103ee4d3470f87c10e02573c07d931920290046811800f001a3ec400885cb0b7e171c813803f02b6408401c8ebb1a3e4ebc99a8f810a9a09f201fc00d1f6200442df80390b96224c2e38ebb275e568c34c972d05f20f0443e90d510e900460068fb1001e078404f8218801f00e475d800f1e6604640ad9021203e109c25590230022409c25185950e45004600691011f61003e8118489203e00347d880111c3e003c0ad9021009e00349908fb080233ccc811848902b6408480f84ab001a3ec401c8ebb1b7206947c081d3007e40548bc8d7d007603ec008805ba6424092008c46300e2004437b403fa63236e2007d2a91af90036811800f03a200e475d803f001a3ccc42391bf223a1d1c37e805b05b602fc10283f122f235f404c806e80b7003c0068f3300723aec08c815b204212b40e8808b23421b8407c9015267635f2006c08d007e056c810800f095a074404591791afa016c07c80cf1f02023c0f380d1205203d48128515001a407c2a484271e56063c07b882900c2169c8e784590bca18a435394ed099d03de047809f05b603bc25e902b05de0ba4156901c81eb03e402d815b2042003c25681d10116027c2d481b3054e20a2006c515203e45e40678f8103ea00340ad902122f235f407c805b007e003c25681d1011620a438685a70f96370c24484ce801b) (q (ReplayFast.packedGroup 6 0x20ec42090cf13060c3c3c087b3136a01b460c89f68073037434885070d6a161c50181e713fa16244fd854f0d5e1b049c480391a3d141e06e869103ce27f450185070b0e16244fd854f09d214262938c890c4e4f6a283c07103ae141c5019379031a277a283c1e713fa280c06e89f90a6a217c31389fe839f2bac31381ce83cf079c50186b709a2037428389b50c721c5c37796450c4e27fc0eb863f155d141e283857b01ba1b4c0a0450793ee079c50186b709a218dc167c7170fa61bbc167450196d200d2269c4d10cb60c340eb44d183ae1046311807081bb280467480dd13ee18dc208881914024f0c50144119406480450040dd940233a422089f91406280490084d113fa037420889fa89a3280c500920110321f6422089f9275a27ec75e80708983199c25bcce90d3d12c634383b0895f0c4c12d43b1a286206ca53900486b7450c7ec407183a601c450f8871076218dc31c8a1513722b844fa8067130e110450b8fdf03420d6c50d43b180e2287c53b83b1047e33a41eb43b1a94a01c450f8e5114410d6e9d68a188413450c40d835b0685033e1208dde80e301c410489e3070228840b989f50762074c6ef94b50c22189c0eb8a1d1f9a18fc0068271019d0ec60e986370c7228544dc806710263d8c2bf84b7130d082651081d314ee075c10489b906f718e405f420980e221c410483cd13ea00b448d8ae115bd08267b181d70696074c36a822d143a1a3c31391fd0d5e08fc28088350a1214348029645013e4e843bf8a1b1432433cb1d4071940a074c104832b14420f1c0eb831325c626e41e3868b00e20fd431e87ab26fa18bc3ca8e1713e9082625784b1137218e40e9867f14ee0dec4fa83b703ae261c1208209076228542208a16895f281425889b9061e18e44f1869303a629dc510837b13ea0cdc0eb908d0982074c33f887114ee189c8fe84bf033256f48bd935b00ca48bc2b2955925762ee450c863d01a20f042578a1a86f70dec51044c1943a185c04d44b7942e068450c44b193c6075c0e98a05144221c4258823f12ba27d457083f8896347f41588a1d044227d2016c627005912be2c49338879f0f3496b43479ea23ae2199c83704de118c6bf8a571ae90c5602a96a6860f1adc3f8883b0f561b943c783c7159a0fdc18a830683ef536c360917683af003c42981d709c21104b5c89a3135e10fc31b81f7135a1a44b2286110c4e26ac3bb8839133a0f34073899a83ef003c21f89af0882268c4d091f910a600f430f9201103e1d9437786950fbe26aa0ebc9a503ae26b40fb80df135d07de00788530c6e18e426089a3132e25ec9d689a703a60684570899c83af269433e800f0da6075c31b8639134605444cb41d7801e591431389ab0c220cca007c4af03ee269433e81d70c22189c4d5800f134618dc199400f895e003c0fb81d7068e26a435386270c2214cc4d2867d079e18e44cb80152726269cb8d8815135d0f3e19989aa868f130425781d70c4e26ac0fb8611134a19f4199c5c5135d075e007853303ee269425781d706661304033869120e2269c24985b4866726bc0eb843d001e14cc0fb8853079e18e44cb85e3088a588c570823f189226741998346879f1adc4bd800f0a6607dc4d2867d13520f3c6c3899e879f07dc4d284af296a266c6a681d283af075c007853303ee178c11f83cf0cd60d1a1e7c5e3047e075c4bd89a30c6e26a4007853303ee269433e84af1b0e267ca5a899b03a60cac1a341d7934607dc4d289a1135219f49d889af0d6e24444d3857703ae161c1e7856683af26a40fb89a513461adc00785330cfa075a23bce0b03a5003e4d789a9095e26840fb89a50a6a1a4433e86b70962189c35786d5033254044cf84b712f6130400780671b19003e4cf86b7132e003c23b8656898318dc31c89a300ce265a25bc1910402361c18e821b0ca23fa2258c9a10d2226ac42f85870b12269c274852727b6159c2ba8821134507de2578853134212dc4d786910a82138422089a3099e18dc68a81f7096112de25b89ae8977039c55044b7895e268422089a30a6618dc270869110a6074c0fb867f09631d2c4d544af895e3a9c4d044af935a12bc0e989ed047e12c44d186371ab112c622084af935a1c9c25789a3007a08fc31b89ad1ab2074a257c9af135a1c9c4d49397102e433c26c93c1134d11ce2b8847284fb51a413e44ab8d0e2a02251c45d10650b4e41682d28923078c32e448b8c761242003c645000d07fe34a81fe84a719f41294473a8c63d92238c35f1fb5116631c9382805b588c0cc8acf1d8a0cdc01641818c720602228c3bb2ac9109ea6d86c12e1d102e31b83d687f30cdc07c836c87af19ec40e43cf88da475a10bcb19042e2b741e783b900ce294c2208b131fbe4a6c58a43cf96322b2c67483ce87a73f9c2f143cfa08a2c6210bcb191636085c1e7920110362b2c33d8a770ed10f3e6748b18842f2c646748add16322c6c9008b07042e294c1f68afb11922b8210bcb1b00ce2b2c58c821719d218e4341965086d71a1c84483c7047e0daa1bdc9b9140a2ba44d0436ba94a422a19ac3b707510cbe34182e2864719fc3b482411e2d0c266749200860f0cac7a48d491b6e44e425a81d11a410bbe0b58f71277d0ba62648f4885cf1ae43b442e38d3e206440f876d0dde0b6e86084f91b990ab6270843b17dd) (ReplayFast.packedGroup 6 0x11e09584e12a6e1604a6d91f9031a023c00a891b00ce06542678267048e29b42f0812f008e0e24b83851304d634bc18b4267802a1c2c16881a523ea55ba0cac58129b647e40c680150712133c98d83fd038e0b3406e803d20f60654525412b8b02536c0954257a2262da2050c673014209c41398d8e824348d416c4029805600a409041dd80660a5c0a441c9806a2afcb664153a8863202049c599158102460498633012210ec01a4093812611fa0a4c62f02a618ca095d1f9002a1b643634121806a49740a440e18a2e4ee2059c6951af102c6b49884905a101be06c92368023075c175801080c30f34116401180221b5434886af01621784030806f002a153c070806100de1b54348953f002a45ac059842124ee4642059c015020606fc883801b01a202ca070c69101c20f548b58061008a11740e996eb04aa15cc6dc8f6f014101be030813522d601bc1ea972503a62a5cb75406faaea02e2030c6d50d221abc308916b00de0c14030812101c20f54b9281d303ba0a1c09581e12b961e143af95cd152e0724465412baa7e10042a883292cfa46ec2c3877f219e3c6cb96412180c254fc0378401081a1a448b58d1f02420eb41d586770256555c2959428824301bc8b580610d22095c348916b24a217340b34061aa7e01bc200840d08ba1a448b58c8100c2048412b829504ce19e400d844509d23bf40b3429588ba0102133c69122d651a47b795930ab200d2090cd1f052a0eac33b812b2aae1314a7f406184ce320418d946900c2048411d804082431a448b594691ede564c2844061a2d6007400d844506820d1c030852e80df1c2c348916b00de0a1c09080e103bb5c940e9824115261e148b696ea839304f44f3412180de117436a86912a7e45ac09081c9037e4644a9241c9a2d654fc348845d00de0484048802f003600c45dd4121826a095c2e68d1f037e059c8c880e901ae01c40f096ab010214743a8858f066501be22e81350daa1a44357953f22d601bc68f812104ae078416981bf02ce035c0e98071010207240ee42d38d22173212bc67702565a641b8955682430ecc1d78a87075901be36a86910d5e0384b92857303a6072412081e1024219dc296830d00dd0486348953f0daa0ecca748121075e19e40f7c4e9219907261208611065a0c340e48e1500d601bc6b740e189c21152058c691002254fc8b580e1218a210c1358975105a09b4424801d005e00cc0f7855101b203a4076816708be14b429784db09d2161c05882d304ae074c0f0897d0c1a26fa058c0b1002a0b42070c011062a0384275841322d61a4428f95010a7a54fc206854f8daa04142e186c6882745aca9f86910a3e54042a784eb08261564aab859109d2232c3a88f2b1ded1646aab84e9219a1d44465455989da25122a7d16b0d22147ca80853d09d71b5434885e10d5d0386275801101c114ae06b80db0f42059a262c01b003e0dc6adc816681c31b5434886af2a7e45ac877842f01c2036c07584c506e215640b3852b2cfa153c86685e10a7a1034209840107563acc0f0858f0ea2170c9f1458f9abe26022acc4ed24e214aa1b8c1ef00aa0dc218ac6910022156487883151d811566a80869122d6147c6998ec31d7e148e23180708a3f147c0a644eb810201fc06d971e80230bac008445189d21c94af24011802245ac36a8aa1077611445209523143a28cc5248911147511461dd82150f7e2a543dc859d0a4629ba175c6d50f6900462f2916b0d222a8417584eb152a00447aa86f50ab257848ce852a80231b541dd952308a245ac2f286912cde2a842c7801108ab14b422a852a80231b54357916b1a3e06f402280108b1f45ac2f28aa10416163c89a81668b1f082c348942c8ab31b54075925108be3592275c5e50daa1a4435783bb21c213a48b58aa11aaa23f4a80801085d745ac2f2953f0daa1a445508067261a0bac2c784131236164445484eb09da03ac2ac91168b1f1794348806722d62a8498683bb292a163c2c8c91b0cf25a641a08eb9025659d22c7c4eb09da29b44308034802301c4267801104aa279c4f489eb122227c2008c0710bca02849ed80108aff1adc3ad445d8daa1a44357916b08ba4314317456b8a9a03ca2b2d577155d15364ba8849083914f646a8d3104f609d4756452793420c349fb45219d6e366228fc4e10de91426b3a80348a0f25f44db82011381134e3ff8a0888ef18bc67d8f4f1531079e7828bb9180a18ba0f0c0dd0d22027604e81e713fa11dc4fb863703a619fc06e8627007214cc50186b709a2075c9e9945111a20c34189863d03ea26d44f986072c46005436a81e088ef11dc03389b5088227e433e8a030d6e18e4a2d84d288ef027406e8627088227e401c85331306178c11f8476813b27fc01c8a0301ba150403889f90cfa027441089f6813b079c4fe8a03013a16247be89fa813b280c01c853303ce217c4fe40399406037401c89f30daa45ac4ef868b0a0e14244fc80710a3e1abc31389ff013a1d3228fc69101b9142606e803913e61b54888850703ce27f450180dd0c4e01c44ff853510bd141e06e803913e61b540f389fd1406161c2c489fb0d2213a42a785090d5d00e6283803903ae0c4c0e9867f14061adc26888652ae24f4c4fb8639087a178cad48a6d136900e601c81d30cfe079c4fe8a030d6e277c6a488252a66))))) (q (q (q (ReplayFast.packedGroup 6 0x19c2bb8001077a01f40e186e9010e021424191f31bed01f60458113000202140618e0d266602f403e40c383ea011c00080c302270f4403e40c38116021404180891c660a4c5d585770f7a044c72f40bd8ac6020c042808b011200047198293175615dca4f93ff1cbd01f60be80470aee0004041807d0e9e0a4c05e407dab5a15dc78884e9000243940be8047010a02f414b872b00fa527c9ff8341028a0d84724407d8aee3c44ad6872b02fa13a48728179010a4ccc03e83410226030c0a2d7270d563922061c085069e392205ec3bd05ae0b54a068802815f05149b640a98fa62232051c92f12da25949b187eb0f3a009e46b890a800302bc15180bb0186031406380870116022400080271236028c49e894f12ce27f431b93bf045e1e6c32f937a8147021c04580850112050c3e7848f035a24ca013c087011625b44aa936d008e1f3c9b98964800300042bb8027077a021c04580891f3a3e1c161862b2a463e347d2864f1f2a1aa47d14027a7aa1d52000c027000205e405180a90c5a18cc14b855709c9000601381a5035602bc1518191010e022c0428089017a063c00081430f9e123c4998955035b24944a6842d277d050e043808923c2050c49c896d277e24aa0a1d1e1229a021c0458089273a15549cc892e800302ec00080c3018a031c043808b127a253c4b9896713fa18dc117867d19fa33dc0a18cf4817b02f4013c02707a202a405781ad09ca120c11a872a835b0f4405781ad07a2073e0c790f70d223cbc29888bf01d60f920d6c0af03ba02a4041817702f6354c01a4027835a020c05480af004e178c14b84310d4e2b1422441ad836243920cad6950122150c0ca88fb11be55941db88f9039e06b448041bb8cc223da0cac1952ac906d6042808908b106561db8194835b351c1db857d0da6536c0da81bb035a176c87486e8839f1aec33e81c9810a02240d1c4590c72436a0cac085011221ac42b886311ae1e640c2c77108b1049612088cc81230244092816f8a860042092c90902de22cc0c288f1010e02140ca83b3125a235c3cc879b0fa61cfc9c08124832b05bc45980910dae021c04580850d8e3f1c2bc896912c64d8c3f19380830b05bc04886d707723a6c4b18ca51166021c045808512d24d8c3f58741270224220b7c8fd0121051e46b8908812302440a38979012222140a3890912d2021c045939d0b121f9c3f587e922861e7441f88d7125a001448e868b0d9618f49be88f102a745b446c4147802221fc0a3854110ed051e0458087002214cc77c40c1a752235a048c0c101221b540a380b51095051e1d986d52d86074c43b80110a66021c042813d27021cec3ed84fa8123004436a8091125e1adc0a381530a8224a20a9c8f9010e02146d580b51141051e31c863711c6204c49240918daa051c05a81d3010e021404488d70f321e6c3e9873f27024db46d886390121051e008814711ae1e643e9936d0a821b544a585751026073a0a3c0110a822402080c889010a022408081471c3a388431585e71c5504064448101010a022471d862b0409051e04285e90bd6397431582848203022c0428e651c45030648481011166021c04480c100ce246c4a995a11259030608088b3121223c406088d8828b1f54a3840c1810e0214044824101822474b718e831259040648489790d6e021c042867f020223c40a2882b1b561f54092c12512c5051631c88f08203051c4b18101028a1f3a0a3c087010a4e0439b8145a3c2235c496812b886609f2080c08b010a123c08041258116122c080c44112a5024e2a080108123229c409889880fb0ef42bb83391a12139203cc3dd189500de42a93d28043005400c853f23f25ae4220843f0042061409296031ed601e475a4021a8d229b454780348033006409580370d2a00842c080150032071405784e12a6e070491d91f9008e063403e843f099e293cb8383ff012241ec52f89ee812300f416385e104a214349c4814880fb011c0484037808e06341c480370042160400a80190c1e06540e08047031a18a4b11931b04d64eac0eb403782560066049818d0a0600640108047002a1604307807d0d8e051401b94690d2a0404ac987650795024e281804728d2024a080c18d002a138434a970704ae0d0201bc6d92c26040401b83e7071604d46c9907d00e2074c06e84671e6e05544f8410187ce0e2caee8d9320fa01c40e98a1101ba05bc23380691ede3cec83f401989c2140c0a280150042183c2c0818d003220bc5da843f157a072496683db28fe4bf4b004019802a00640e4842f2aae19d4b2f928b269501f68ed807d0202070a023c58129b6063427086910a821bd42178145002205043699239180e47f425d4021831a13840478d1f008e051c0a281ab00421504348852d085e00d460381528127389c1b44091831a0e22010c18d00420e240ff4021808e051404781470346063468f853f06de008414c8297068200d4048847329d63ad2010c18d1a3e14fc02381a306de3a6c0478147002a06ac27082d50c6618bcaf78021116e3014012859f012507fe0238145011e051c00a85810d8e06ac0c68d1f09c21b6413382d50c663204317831907a2004c34a911303fd099e00a85810d8e1b640238145011e051c0d1818d23ea0a6414b841b068200d415f94eb0439011e21f8046832b4aa403e8101038d) (q (ReplayFast.packedGroup 6 0x223c0488941004e1b4c4b9936904021cfc3d8954d11b9009e0048027125e0ed40488941008e014c4b993692d861cec4b291430fb6015609e8fb480a7009c004892f076a29e444740478012000445a40278012000445a8009111e011c013897327ba04d405e40278012021c0428965004e1e6c39f804da702242a013c009004d011e004804726d21cdc8f08026808f02444a04009911e000400485750866120434884e90eaa454c2114009808e024435b893326da18dc3e98008808f021c0448047009a4da439b91e1277e433c39e87d3111e020c0458085091e0144219846f0b0a243a028c27d12490136000884a808f223c0008091010e021402388a3127a1b4c2b89387124223ec46b879b0e7e4e0449a90a527b9011e095888f00020244023860313f9011e0438089277e1e543d583c5111e0004048860322c6234a00bc0010122021c04488a1277e228a004d3d711f50006000800912d2024449f801711e2011c3b5914d0d72021c04581c90cbe1552004c0470ee21ebc3b591e10122000449f801711e20024043808912f21adc9df892d061e18e49ef89631f820132023c001002e23c404881b5127d005e48d8001125a014404880010012051c8f086bb0042258c33e806c801300044b88909002e25a402387eb0f3a002446b892c80130004004891b11e101460338952808f021c045939d12f1005e0488001001223c400b85c11259005e0488001127e242433f800911e2021c04486bb11ae0304741879523c204d411f87ab182601b44a9400980022424000800912d21ae4048893f0cfe0722004c001010e02244848009125a3a0c12088d880130004484867f012224fc004891d092622944a98979078218ec35b909111b100260008909000225c400488f10002005c4968091127e17044b4804712f1005e0008091127e19fc04386bb15120f0cb4d87d712a500260008091127e02140448153030a1e12000c091032a00240548001002e25cc477891903a60f1c19592e311a5005e00080a9015e002400b888700a1005e47689171206005c19592e3119d0146042808900a2011c47a890b0cfe068a028c0870116247c47080a311ed011e1e3808701164e748ff963a802f245c1e3896c801301f419b8693001201441d2801710b60384359401780c601f402a8009053e005c03e83b70002002402883a500aa018c19b8693256602bc023829f010600d403b94df117e02ec44380230d5e184442b80d500a6026c42840bb866e1a4c28b86ad06fe12fc238407780aa002403e80af053e020c03183370d264acc01a94f9088a22fa02ac00900fa01441d2817701520004045808500ee393c02a8e0d043e014c72040558116021402a4077801201f402883a5008e0a740548001076e022c0d881a50d8e0a9c03b90791f960fcc82b40778d5256f2028c00900fa0cdc1a580bb018e021c045965f00a21ba47c98363246201147c18f7f1fde358a028c04700fa0cdc34980af076e01440e281bd0b0653e445f405180c601f419b86932566002414f808300a200d2031c04700fa05ec19d405587e60c7c720404780fa002414f8083066e1a4c959951300aa00d2004c07d066e1a4c0578001076e064405d8009010a02241d78f9b0752011c1b1836500ee018c1a986cf1bb2380c6da8e391ad238dc35586ad29da22fc87b94f7020101de03e83b7066e0ea400080af2142020c042808900ee45ec31786330292130ca7683e1054e02940298e2c80ef01f41db8337075200040238363075e05ec3498083080e01dc959803480ef01f41db833707520004057804706ca3e6c349834b00120314042808900a2376470980c3043e5a4471680771a45030e36794df19aa22fa023c085011238bc02880890116411c0428e2f008e4122057c07d0002113405480c311ea237c47486b70cfe02ba061c08b010a0224061863908b21dcc3ea848f12aa23fc33f888c8187021404481848153000403e88e5018624e422689330c7623ec33f894101524db2061c93d0002030c47240eb8d720a3a061c8fb0d72021c045894101470a3c3f4939c80fb0004051807d10ad028e00088e51242021c04480c280fb01f40518862819302243b68458818723ec7418241118d028e1e2808701120e5c3cc8771010a116203ec00111ea24bc04380891216492446e405390ae0c3c435404789324f42000c0530002011c374808501160224719891b00fa393cae1840880fb022c02380850002028c733806700fa246c0898e6319da33bc364897312aa050c03640a380ce014c03e891b0002011c374818f0226022c0428cb71c9e1a44051853109da1fdc9fd8e5e8147022c04286e9031e37840448e330e3e02ec064808b010a1794300811d1c45014e03e891b0002011c37480eb0fee04c4a0092ee808f011c00081131b76246c03e8067039d011e348891b00fa18ac0299395008e50041f28678808f044c48d807d0002021c04580851bf637f46f886c9008e028a029c113123618ac00083bd010e02140a285832c4a014c6fd8dfd038a37c436481350185014e1de83570abe000404181df02ea0e7c01a805309f90516089891b00fa43dc0e780011ba9044e00083bd010e021408980d703d6079437481c3092e37da089c07d1236000441886910dd250042b0867880fb170403e40c3925e02f6060890a80fb) (ReplayFast.packedGroup 6 0x240298085011211643b78051096222f2029c8c100a3000400b88190c425a94900891e809b005c40c8001009a014448786872902230a028c01710321e3400080090112247c343964f22ce1a7c13b88dc809b005c40c8001009a48040438089001200043418ddb002e1eac160404d802e20640008009121e480441d8f490f56193caa04017802e0004029823f00a201b40268309066e53544b2404d80a608fc026806d000200f400483f1015901b63ca8009010e01b403b81bb11f101de0368053047e005c3ca800111ae243c34394a50d3d01b6029823f00a2005c3ca8001061201b446b892e80db06344804053802e1e040008309096e419c4854051802e014a026c76d00120214044804d00a201b44758125120101b611f8001007a01b403e40538002529402984f71291014e900800080a31db40048001010a02244f6823f009b116400b87810002237c2608342802f074c028804d002e12243ca88d709e602a2028c04d0f2a235c00b878100ee40140c6890e809b01440268001002e00f43c0876d047e4014853891301762382028c441002d01363c08017008f0ac411f834306521104013c27d06d9005e3ca8083002e014c013894b01462b844944027902e433c00b808b010e1f949b180530f2a0004041805100ce009c1588047009a1eec485405191fe253446b8050804f019c123824901062b8402380270c621b44a69405380a608fc060806d017903063b68009010a022447582b30616233205ec8e900fb237c04580870fca4d8c47687950e72021446b938111c6113444c40538fca1e5439c8001010e022c042803d00a601b604280c90011005e41187b30002122405e8017007a022c04387e526c61e543c0876d0e720024042823f017623b446f900511ae4e041a488e111c631cc44c4017891201b411f84890f2a1e0439c80c1002e401446b807d1236243a00bc7e50f2a0024041808911ee005c86380f911f1030624480c10f2a0024041808701120fe447c93bf121503060008ce90f020d0c335840a817b12243ca87810eda0004041803d047e02ec4758901200a235c48a83f9125102ee04280892e1902de0008441129214e44b240af931e3392004c001001212dc00086831129029e741892e8147235c480404d8f2a1ce4043808511ae0132023c7e50f2a021c04580170146235c02340a38fca1e5449488d7002d01f60438085113a4e0448a4047a6c624aa00bc0870116011a004c86b002e0022013c795010e022405188f7064e23e2004c0091032205c86787d1010601f431e802711ee242c1e788f915c24db447f4027801220643e8879511ae029c48d8026814f2064051878101062b8415880f9047e47541b640a38f2a235c3c087390002021c042890f114240149c0823f13da24a2048c29915c211da03ec00910321e54053881901461e5446b87d10e72021c0428637012201f49c0937d015324942208928814f021c04488f712164df41cd88f88147206c000867b070e2252048d37d004d01f69be88a0809b4e044504009810e000440c87e50f2a1ce4045808500122384026803d13da014e46f88eb11ae4e049b188e311321134476404d90321e0411f900511bd00260048639000220643ca876d010a022446b82b905760c3411f804d00a601f42408575118640042f195630c660ecc22681830be2001c1d180b70bb21d9a03ec76d0c72022404282bb00ef08fc036c03d0001018e33d87f12036094a029c001294a27b44ac89430a720b2a026c001103219eca2b4009903223dc45e86390fca1db40008087011612ac004863d047e18b401e89ed0902011e48093631205005e43581d310321e5446b8017000a1e5446b876d1186011c471863904820022023c0470c7e222434b879511ae1f943e887390106021c0458085004e22849c089291d360d444fe939d1255011e3ca88d7118600043e88739010e02148dc88e3004e22849c0818d1251009e033936d1249005e002892e8013021404482b68003024443580090002215a004c851002e00240e940178482074a004c67f061e021404481330cd60722000c0090002021c0458085002e25b445a802712ca4d8c3f587410099009e4478027002e25cc3698052802f009c442801700120244043808b010a018c49c804726c61fac3a0938111f5018e44780170012221c043808b010a022403b806300da0f149df82ef0f361e5426d873f0f56067c09a87ed22c62332036c88f0da6000404180150d8e43642bc892905320ac49be964508ee0fe42f9883480c701dc043808b0cfa4d8c3f5914d0e820054036806280ef223c3698009010e0214467807712b201f42bd894d0c6e36ac481407d80124e1c4958903027a030203bc009111e1b4c2bc8545270e1ed449582211111018e4478087010a0344031938111fd018e44786d30d8e03442bc894a808f223c369809100a624d200bc001004e22c403187e9008e005a031c88f0da6002400088ad010e022c9b188ab00a715e40a040178002227404888a30f3620fc1748016808f002400088ad00a61fa40234053810e022c9b1818d1155011e44780090f36005c1da833701a20db2013c0011096225400480870116024401393690e6e45349ce890302861cec8a180090002020c05380830a5208fc80283f9122d009e048886a8013002448580470012))) (q (ReplayFast.packedGroup 6 0x303c3438c870c3e1a7c40c87811c21050e313868f1bd9050664e86b71612189c3478c87181e24dc0cc81330946182cb2292e114622ef405d8b652c46019c0b18ae11d8a2a742768c4d025e114cb428c9482671cd430341319612179464d8629051620643c092030685033e31c80ce825b44dc337863480d32f0c5cb403b80d200ea063c199245d012e34d804b018d04ae34d82410302085a092c63905e1048e089881919d219ec3f88e510d7228fa08ec11310461ecc5718313243e177c5d84113831a33a435192011f91042e12480e3888a00f204dcce901c6082431e876f013504061eb86630cd64772000c001060d03e600092e681df0004214405980020162070c0011a41033600086e0819700048d040c7866e40d4a698c41018e1a5c002831f066e0ddc1e0903529a61784a808d730a3a0c7c86a80c320aa362456a84630c724552061c24f16d60c4c56a404b8d2e0cdc0619469009600f42228ac904c62b3a064c7d90fe213d431c8a64818751d4065404b8186001430c831f019a0014308804b078203840649459178903861e080051a0a341c7b68b0c80970cdc2fa869706f217ec13194690c5a57cc762851721d2012c75040cd863e186419b8611019a178418f8fe115a5033647986971a0a341c13180cb1ff655c428784451d89032e9ad80648193186418f82410bc23fea063c0c701872f3c5b886390d2e00144d0831f0a4e09047fd80c90186189c64580cb0c7a10dc120863921820ad43b783c10eba216c12695cc819707b482f83c10aba216a064c0050a4e0cdca69869728d218444d0831f04823fec9ad8bf100ca315c28e9034818f33a40638ce9000a29dc4d080c30a4e03245b982410c722ada064c0050612206440f88230eda1d7c3d980c90782458c43e8b610c7a026e04d862e819333a419b869710b604b412685f50506573411f88e7007a111425440c794ee2f4459b86831cd503167c490410722414a061c31f0a4e4172060d1e1229a0cc2058c82d0161028e195830f25d242a405140bd8dca0d6c03e40bb8cfe02de31180ad861a3ff2054ca0b040228e2053cb8114ce04f433640878d3e20643c091f71522021c63640a38216430204dc28715ad022e25886e481134f2c9ba8b66810f04f41a481f328dd021600a809080ef18e410094a880db3fd420182ab1ff501a60348275050240fa034cee520e5014e02283b92676012416c401783a601a40f0805300da08fc04282f90dba1e240438a43002e01da043c1d300d20784036823f00a6021417c86dd2286264c51a86bb0cfe066c3728769147a18dc4e284e9145609241239685084611e40978f02810b01b411f81d300d2078419694b3088228ac31b81d300d2078435d8ad880ef01a40f081d30d7619fc06689c480db01dc5218017010a014c0e9806903c21aec33f806d088228ac09194c480db01dc521808500a601b40e94017802e284436b8053132601a40f081d307723a6c6528a35034228f2042c017142218dc31c8a2b244e271203bc0531326074c03481e1065a1aec33f85a700fa28ac22092b91aae28d2029c1d300d2078435d8017142219fc47e8a43010a28ac03389c5149618e41478df50fd220ec0298a35010e178c30894510c7a01da043c1d300d207840428a2b00ce271431c867f14960e1c8a180ca810b074c03481e1065a1aec33f86370dca020e8a18fbf00fb18dc2f18611059d01a65258069145618dc0e98017142200144f7832b0cfe0e1c8a181d722da0d0c14489c480d3005c508800513de292c35b889115c2271431c806903a501deab1862d147a11b4787405389c2005c50888fd14862244029825d1e36291c51e844300ee18f41ab862d14aa11b44f785531b9e58ec0b480dd07822fe203bcf1b148e074c33f88911e961a2c15689ee80a7160c24084e3088610ec2d6970710de08ec0394051a3ee078200bc017147a1ae40e983f10cfe0144515805301ba18dc62e86bf22861dd403b85e3047e0d0c194836d138a0c3c7b490c10e620f041438335132501de30889ad002e01440e9867f147a1ae451586370fe2201c02980dd0626026c32a84c9138901a605f89ac80a7014451581d300a608fc37540539456074c2f186110c6e37d4402405180a2078452581d3078a01dc034805280ef0f1400b8a3d03a6264c0b5973708820be2029c9c52bb226b2028c051076e005c51e81d3088228d4029807700ce271203bc6b90cfe3db414783c10fd20eb40b4822726c5014e00b8a3d00a20edc35c81d30cfe224414c89c51eda0f04222843d08b501460288441146901464c981d3027a224457089571389005e525805101ba0fc400b80530db21412029c01700a254ec06e401780a20374448801715c2014406e827d002f014406e89c503a61adc00b805307c601b651a82f90f25014e0e983f10cfe3c8ca544051935a0f140e9832d25c627140288a2b00d2264c8b187ab0f021104b218a3480a318dc0e9867f01dd01361868394802f224431c8637138a2b845154009aaf62f42000c0090002005c40c84b70cce33a43518309016e00f44aa823f0176042c48540098002005c40c800919d21a8c1848083010e0224026890b016e00f411f83f9014d0136000801710320c2447a40098012014446e40098012014c00b806d00a2013441d8f490c7a4df445c406d8002) (q (ReplayFast.packedGroup 6 0x28fc0f9807b177e01845cf83c70dda2b8a030c07b177e241451f81230c72026431b8b3d078a2f545708bb08073074c220803d047e28946748184805b01ec50581d3005a28e44c68a3f040219fc35b803900ee01840e740778cfe31ec0698fdf1802063463640618c6e0cb41e28e990f0608fca5285d103fe332a01cc20100720cb41e281b50f0608fc02ad1fd147500e65808313063a14cc01c402d810601540168b2d03a60184802916d047e0ac45c4406180f6327c3c087ab19c2458a016ca3f0d6e029c02a8061010601ec054807716160dec5b381c500f624ec0164077865619fc34586b700f608041e3906500ee427c000882502da14943c1813b026e1eb43d787a90b16163402f8225047e1e3c86795df1e9203e4320864d02fa5da4078827301fe025406a83b505ae0b64148832481ab47f45c540a98d1601ec5df8ae3078e0c4c11691bd17d218f4348813280ab029c041807b173e304461c8af304521eac3d787810fb21bbc0548055185d02a6023807102a62d3a030c0a7010601ec06a8061173e304461c8c3b1fbe08a43108c2f0f560e9c3c08639008e2d3a030c0d5014e020c07a807b00c2327c05481d280c35a9441187b300f601841148bbe80c3188403d8fdf015206c403040f581aa01ec0538ca117d6337c10083130452050477087ab171a33443c0804681ab029c041807b01aa2efc6508c11193e3f7c0308ce90361035651f8af3165e34ec59680d3878e1adc10080d31fa902a634383b10f5a0c4caa08a3e814f01ec54f8083150629d452c8a3f0d6e29ec054823f0562299a041ca3f0d6e029c04185df14ce2964054ca75017601c2041c3c1014e29d433f807b153e28fc35b80831eda299a041c8af0105029e0538337137e5bfc01340a7947e074c35b86390cfe1fc43d5807b015239fc5054087adfe020e19b802680f7020c06a8d3b002e044c51f881b0d6e058403d80870ed22e22043c08700f6035400b8a3f0d6e020c089881b19d234ec053803d047e3d7c0028c6502522d6a053c57b010651a41d180f5010e01ec06a8017010633a4091863916b60cb4053408780f6020c06a8017022628fc35b881b1a761da459e407b8106001403d80d5002e28fc35b80830226206c69d9227010e4ef45ea408781aa005c03d9227007a08fc51f868319d23a6c043407b82c2020c06a8017022620643c08a3f0d6e206c69d81d315724ef466381e913fa590c220807a83d300140414171a8d232a20b0c1d301aa005c51f86b7010601c429d818102c205c47ef810b14cd05c651f810b170105860c6808281ab03540e980110a66020c0b981e1145e05c44c640d58db6020e06a816117d630ec69d8083171a18e4597916d22860e1c51f4083947e03540b081e9199618dc5f58c3b065634ec35b8083070d07a606a816118762aec5f581ff147e1a2c0f441ff827a110466841e981aa05845f58c3b065625ac5708c7b079a07a4143862f0c7a3cd41a241e9879a07a45f5416183a628fc34186b701aa34ec0b081ff0c422c7c57983b1277905861028161077228fc9138ce90d0651a45708207047e021a103d20110321e543c08ae105ee01c41438c83040e5adc20c42079506090c6174205947e1a0c35b8ce9088207fe01e823f0bf218dc5ea96e5184d05864df863902c228fc34186b701aa34ec3f8881900e2187c79885390bfe30ba0b0c0710c3e058453a81b11505058651f80d51a7607fc5a784410c72187c35b803d02c2309a0ffc61f147e1adc06a8d3b03622cf431c8441007a2f540b0c23f02c1035600885410a6603544c68a2f13d20cac6ab41eb805a02420f3c02f003a157c25483be83bf1dfc3c090cf0f56315436641dd9462391c0e941cf878a4ada099c627026507262f2856a812351a41da891b0121071e31f868918a10716a348084837718fc9a141b5926229c442041b1840e5b920d5caaf09f21d8204dc2410135042e0858113102e433c40c878128d20054ad481b1047e091c0d541b1821651a401e8ac90f7614020b5c87301c1022e34390b50cf6022c5e540018cfe165c000400b876e160c0e3809508b20a1c012800a80fb19fc31b8a4d00f901a63098da102d601a41718b3504aa2b1a063c69b200218a406341ad867a1ff2047c08f076e00f40f3843d053e0e945d941ab86860ca435041a5822620643c08ce9007a08fc0c78100804f2b8401341a3847e0b6a0cfcf8b03f235620cdcbdf05ce2cea05ecc2f05ce2d32036c6370179016e7fa806d054a38f2027c04f00b506569708e60831f1c1c8fb8fac830b18dc08041838d363112027c04f0bd2179c817417d83b6032a0bcc329023505de0898f0c80d301a456d41758a7614d4668416b968218e40b586b717e905ae33d86e51036044c5d196a515cd03f614c93cd0c6503867a48d49096a0f1c19587b30f121bcc1fa83f7200a44e407e81d101c1054e31190c8806f00dc3384141a2da4fac9104061828232646438061191e18dc64e86b70fbe1bbc9eb8bbc828f133c81c4061828232640308b65181e2c2454b8bbc80c324dc5708141193232746078c4d00c22c22098cc0f177a0cac0a08c990d3604c20a2c3b708b5050664e81411936303c3438c870c3e1a7c40b90cf126e05145de96e502aa08fc09a803d0562381c3dd8c4d1e5a2a7423e8c94828b2ef45b281411936) (ReplayFast.packedGroup 6 0x18f403b8043050e28c43199227092a0e141f38f2d20f501dea5286a310321f64000844f0f2a00f40218a31244e04c479680772b05010e35188190fb20004227881f0dde1f143c0804309b21964235827b2b49020e1cc80732ac60a5c2f880350c621a04097968480f715ec1d140618aea000202acbe7200a30da026c4d9170d010e00084d92b8900e633d80710a763e3c0e989eb1382289c35b8683076204a201bc61f25e1009e2518734801f421c13c8d94800701c426792e11e9900060008a0b0006009c0088541145d000e007800303ad003e00789e8800700dc27980390912009c00880030776003c03884cf03a6188c02186ad1a3202ec4df809f016250ec51d4043804e1b5400183bb001e07245538a3a807305bc0134037804e00442a1802700062a540388027002200dc267800f184e2c7c311930d013e09ac66480f304aa1ab481c40378126009a007c003004e003c1dd86d521c228940e9867f004e00dc00794b50c2218dc03040378006009c00794b50c220e0436a83df002214cc0b983bb21c2189c6648be918f218dc33f86bb006e337448681a703725a5434e400f941600060e98a3f007226fc00780008073000c00c802700065a5451f8039001e27a201cc32b078e28e451780390f1a1eac41d95df22720fd41fb8d4905be162c2d480cd023e04647404039878e1adc33f800303221e043ca87f1200a524c01c823f0272010c1fa8305055e26fc1de82d11fa60a640f04043840607ec19587ad0f521ec43c790cf0fde577c89c8f491a9235a4b4382ed019500e6a498139200a010c11f887b078e1a2c19580272a5e14941fb858d04561eb43c795df01f2137c6a185dd00a9000631c800113d1003e01c89bf001e009cb4a8002801f00e44df8a3f00e2000c03386b70cfe28940078637009900e601c807100f6188c007407b947e1adc33f8a8b00f628fc18786b70546009c34983f100060c7c83183c501060edcb8083372cbe0ea42f1817b053e2fc203dc639061e19fc03d408381762c0203dc611147e1adc9e94039804e000c2be8a3f0d2600e430886270c720c3c00181d71476090431f81bb12ba296c2b28807013a07d409a876d076e3e9a01cd645004d00b6120830b0cfe2a12013c02d004e00e403d8af316161a1c57184b1107a28fc1b588731e920384327945280f7009c01c802d00f63044b5288190f0200b40138003177e45b45b38067123600f411f808280f728fc18980270c4200e400192011032207c411876d0dde1ecc90f807b1802246c5a782db04822e7a03dc3130f46009a01cc0030072009c08988190f02019c48d803d047e01ec041c02d177e47dc627407b804e044c40c87810006019c01e823f01060c4c03d408395c647dc580407b804e044c41187b307ea0f04001806700f6047451f407b804e00f411f811310321e041a191f70cd6199c4938c64807326fc0138113103e1bbc40c876d19d201ec01c81a3007900e6013811310461ecc016808900f60fd41e08039000501ee0168027177e026c5854039a8d2044c40f86ef10321db467482db1b9a08fc31e80e3043a2b2431786d10d2e051458b95f8805b00b4a34807b004e074c01c8ad116b600145a78a7f047e178c071821d15923a7455f84071e0500e601c8026805b074c00188fd00f6009c51f802d0c2252940cc823f22f648bc23a8149088232aa016c38f000623f4a34807b004e28fc35b92011ebe206411f87d9007a27b42f180e3055201c43148c83005a04ac5a78b811ad62fba03dc0270006019c01e823f147e246c03d920103a63d7c12f8c6480f7000c48d802700ce00f411f8621163e2b8c3758b00805b480440c879504b1009e01680031236009a026c6231c69009e5f58c7b1e26009c03e8cca805b2e3469d807119c602dc597402780e2000c0338b8d147e11040168c7b009a01ec47e8beb262a009a03dccd10cfa18e435b8cdf02ea20ac3a588d1206251449e9924b0f8e0744320831101de11a2013c02717d500b6038802d009b188c597402d800611144b5843d028a0f04220804d005a291a026c003088a25ac21e81450782019c5c68639147e160c003804d000a2e541ff91411876062c34580e50e2901362208003009a019c5c695e717d6000c0338b8d19420c3c2f0844512d610f40a283c10c7228fc84481ed187618f4057404d947e000c0338b8d2bce334433e86390d6e52940268b2e805b334433e800300ce2e3431c81c7147d009e650830f18bd000e013802d002e1b4c00189bf00f618dc0a88a2480f701ec0e98a0b005a009c00b8003137e01c433f86d303ae188c0418a2f0af24e1cb038e348107074c0e5898c8007009c016801703a619fc3698639000615143da807114761854030c5c5147d000e4c68061144a025c151814d059202e40014061931a110451786390396074a013c083004e029c0898a3f0072299c03b83c1078a177c548403999d228fc35b81f31cd5009e05381131036018401c8a3f0d6e19ec1f6809912b631b419b80270ed22e0204ccce901320182053cce900c200e403d8a9f1412026604c82428107018401c807b01062a7c0988c11027a4f840aa408380c200e451f81f301060f1c7d58a831fba026629c8070810701dca40869f294a077c11f900515e501de35b867b1032205c41187f1219e1ecc3bc8d2880c3)))) (q (q (ReplayFast.packedGroup 6 0x5dc40f86ef10321db40258441007a049411f81ab02022d0a025c1d70c42001c0bb881f0dde20643c0876d200208fc0d58a6916863c7c5c3401f83ae1884003817710461ecc40f86ef10321e043b6869b200206dc11f81ab0096030c5b58b431726007c1fa834316a60f040bc404b83ae1884003817710321db440f86ef200208fc0d580df0c6e26ec0eb8621000e05dc40c876d103e1bbc800823f03560e6434d800708820004800935b03ae18840bb8817219e01c431480c7194e56f43178cfb25ba03a403181d9170a2d944988b58808307e4a358fac803f186c12a92230515001e34d946900121a5cad48007007a01dcb8396170cf257cc53693b102923cec9178041003e025c02540778012001c01e823f066e044c40c87810115001e22280068083191c1328f42800f1a6c004808d0136001c2bd94692b52075c04780a700ee2b243688bef006a08f414d809d0082057428e856f0c5a1e9c1228495120e519c2e94041a8d21b44020829b0af601c4858862b0152059428d950109963a1c9db8a7d014102a63d382450a5e07c41fd83ea814f178404d409d8a2e1e9c12283fb0719026e2bd95a90d2e51a40cc843d02c633943688bef2b7a098c62b8edb1882125428c87a7276e0e32046d469001201c408988190fca56a434b8ce90696179404685e30332039c6418099087a058c67286d117de2e94ade922f0446098c76d84db188200042368f67209e40fc2aa82e52ed9026634b8003263a0d7c0ca4047822620643c0803d047e063c67481a5008d023604685e100790236004808d046e51a4134408f8bea098c2c9408d811a0024047809900e2320c34d848681330024038808f190656a408988190d2e075c34d867b071a54042a380050b6a1b8cb0380990cf2136c2f088372b223a2caf7841524a20c8408290e30fee1d440644099a8d21b42046c00900e2023c641800703ae1a6c1aa917909ae041c04685e100ee1b8c2a38836812f00141c64093a2f62b22047c43b02e102362f0870a81171a6c06e8031a3ee074a00dc02f003600c40ac4089a2f60f22041c18d001501ee2cd800080ef51a48008ac901c6083c567407398d247dc5ec4055816a0002026c5670001007e00e801f05420522023c67b0fe23944b0440438fe21afc6ef87ab0f3a219a01cc603000100de34c95c10cf1002600580090d3601c401081d70c4a00e401b81d3008e060c2a38625047e010a023c5e10011010e12188fd2dca260201bc1d3001601c40eb8009047e189401b4021804200e603880090c3e002c11f853906ba00deb7289e6804301c400480210c3e51a434d823f0d46206440f87810dde074c8fb80dd15c24df431e880f03650086038861f0042002411f8037136e00e43e68bc680733e2c4f0403780421a8c40f86ef10321db4004823f05b6271c01086a310321db440f86ef001208fc16d88230f6626ccb7283c722c62b1a010c69b0016002411f80711b52374c755861f065d002e0058009006e008474d819d23f200da010c03723f2002c004819d004200de038861f006e14ec0e981b113d500de0388009006e187c220823f0d4620643c081d31f1635648fb8047074100de2208039001208fc0cf81d280171104004869b00e2006400588fd099e178401b8233046a01241c495bd0c5e34bc9ed87252651002e00c844100121a6c00584cf071601c421f85e1006e08cc11a80492b7a18bc0a48c851a5e130c8904037888e092a005c0190882002421f8447049600242f0869b071651a4119823100920c7c674862f02924eac82e863d032e25441f480c280130134000803d13da002403394a50cf601c403180731036002c01b8b4d0c720e1a01bc00b294a27b4038804d0002018c0398817219e20643ca8781001200dc64184d9146100de341803d01c627b42c194a511fa04c47a483c71a9218f49c285870c5e18b40fa8287092a12742eb96b700461b0c09a81c32926023c5d7400ba94a27b4038804d0002018c03988230f6620643ca87810eda00f4004806728d2010c34d8f4500aa2e1c5f38c3702aa1a1c045813511fa04c443380371cfe31d41e081f5001501ce900814b0d3d018e29c86f11d79013601e85e300e612040048067089a0bf411d84e92ac656cc2d640438d721af433180010d3e113440c80630bdd002601e94a528d2178c4f680e3087a002435b86b90d7a198c000869f2ac6020c40c881f0c7a018c37792b50ca9002603894a513da00f421e80e30bc651a433d800915c22afc03b804d008614e464192010af60e8c40b8823103604c486780bd02d6066a026c03d28d2178c07189ed087a2afc03b800115c25294351881910461f643d98181089e36945a68b87009a139c518807b141101de1cc80732ac60a7c31895b2801352944f6867b00120224351881910361e543ec808d0002113c05e868725b201dc5c3408d8bc600f41cc95630be216d2044c9ed007a01c464193ad00e227b429c8009294a19ec00080432402206440d8795017a40cc03bca65011a2d62021c0710a723d1421a400980e252944f6803d087a038c2f194690106000402185391906489c0988f2d00ee002426a8c3708fa31d203bd4a51559010e34d821d294a01c4351881f0f8a009c021846908963d0a021c9ed294a00f4a3485e301c610f404186a310321f64000844f0d36) (q (ReplayFast.packedGroup 6 0xa40a6853300a60832059d1791db901ce68e800480a7001468e8005099e12540298caf0e51014e0028001099e127c7b1813e804332bc0024001800a014c0fa80110a6602e40008073017a4f1c3fa87d901660014029820b042200a405c86d529da553c3088011000201cc05e85890a66217c0fa93c70ff21bbc0e987ef01d61fcc86781730776008412d8305083a0f044008caf186500865ba8021198502f60028053042a00a451880b90022000435c81d30a66113c3ee828f007a2702039c053042a29140028053017200a400880010d721b54aa7861129da07d40e985330b621fd43fc87ef0fb21bbc14780b3198a2e1c31b80728003084410a83bb008e018c00083d9053a0eb205cc0bd017e001435b805303ea074c33f80110a6619c405c8055195e162442f8a28817b02f4029821513fa291400294b50c22014c10a80c30c7e32bc52040c380a6085435d81d30cfe02e42598a26817f0014029821503ea074c33f80110a66078452286bb0ce22a5451640bd800a02fc05e805304220eec36a8caf0102075c2a6800d0bc2148205fd535000902f60028053042a1b5487184ce817702242768ef480a7001436a80530bc2553a029c00501720eec01480bb2ad6133c029930d23fa0bcc006852103ad014e02980bb800a1b541dd841f084a02e48c782f500520044657930d029e06f489e8cfa81732a5400240718c6e1fc43e1880700e209ec12d409d82de001202ac0050daa015204dc005296a00a436a83fb1d463fac9f1840f03ae0274b76841101365cb204ec0051fd607840028ea3296a00a40a68f6303ae02e41fd8feb017602f400282e10052004429983f103a610441868d451e1626f43bd864d013902f677682811a7102ee76396931dae34d47668ec904fe0e447588e8926b6460c0c340b989463b1a05bd6ed2e365c9437380bf03a502d60028f1904d9025e04b90808107364c801827b20a5017e04b9086801f003400793ab0c0a025a025c67f0159010e35d867f008500d601a81a100c100d6222964303421dfc03d91e10c660a1c14b936f02d2017c041804b006902ce046844e815f0c7c10c80c503c1025e84980971b3102aea348732805300a4002408b83ca022a014c0290d2215040c684e115361504008818d070607da014c6910a8200440c687b50c4e02cc36186d3084e111c2f180290ec902a6208865a814f00bc0198035053e18bc31980a38986226a050d09d0d72018c0514079861e0ebc1d582870782460202fc05f00f2020a034c08d20e100060208069000101ce264865280d301a40398be4813b04b43348de28017236c47e800a813710841dc9725061a418c1e681e0801705bc005404d80820132038c46b00e1025e232807081271874038408f88ce01c2046c53500e1022e2a485a4811315243fb40018ad20002041c56d000101ee240800080f3121400040778ab60002039c5a1000101a62d1800080c705fc000405f89de0002025c4f10001011e2bb8000808313a4000403da8d207aa018c43908a10086a348116803f053453040198b0e01ea00bc5b900e1001600280168017001417c4009874a3d62003c3370cf100160e980830032001c6748177103e1bbc00f8009000a002c033803d047e3d7c6318bc118e1006600f800b000a019c01e823f0012001c0eb862102ee20643c080192b49007e00f811310321e04002800b00ce00f411f80090115007e0058005000e019c01e81b70d3601dc00392a103ae520440f86ef10321e04310800b0042001447e83f100ce00f411f80090322017c00f80730c6e074c6fa89fd0a6e123200fc255006230245e08bfc8017001400f88fd000e01042e7817710321f943c0900100122b940008583067e11b411f83bb008e4a840eb800b26c605a41b9922f0c5e18f4540803113fa3c3c5af400b800a007c47e80070082173c0bb8817219e20643c0900100122b940008047001608fc51895a5031218fcb604041808e002c002801f11fa001c6748177103e1bbc40c876d200208fc023800903ae06ac3628685024a01045bd401f800e011c800823f0d36355400481d70b9e05dc1c28819103e00343b687810dde01a40d5801e808f012c0048005000e51a48008fcd067e011c2c182a915ca11ec9ad80630776438ca068a51015602949188ac300f233ec07487f7082e0df2031c0070d36018c314819880c700240039001008e0aa47e694690d362b0c917862f19f60c0c08d40478012011a025c44728d202244f64025ad2609ac4ba8024801300141db80070d36246c04980c70c5233ec317819906062ee2002c007000a0714041800903ae01c431280070096064c00080630119012e025803d047e074c002800703ae07140468ce902ee206440f87810dde47dc4fe8fdf0a6e227c54684af091902360028007038a012c01e823f03a6075c310817702022064a4495428097001c34d862903ae01c431281d3000a001c2f18441047e07141cc81770002206403187812b4a042c025407b8b1201ea03bc3890019012e80291f70399007e80291f7168900160e9800503ae18840038177103e1bbc40c87810eda4004220823f03565c941a4400580961a0c35b801f03ae18840038177103e1bbc40c876d007a08fc03b8f5f03565b94493800480ef075c025862101ed00165ab80051695012e0eb8621000e) (ReplayFast.packedGroup 6 0x76033807505ba4eaa008c02900e600ec002853308220044b7681dd001a03d40e980ef0626417418e8d0700d200dc4c880b701e600741354011829a10447718037016634dc0e98cf30022012c006810501ea005476580b1051900ee039814d015a5c6c0738e9e806303bc0e94005800a00c474e80f700763f3c018403b806209947e64031aa0200c400285e11ae6075a018c073005f03d40064013a8960c04009402b818a14b4297808b00810076019802f005629b4986870b002a1294363400f801e007403f40178cfa19fc018400f803a00cc015803b1586031c00b80db0cf20364324800f008200fc2af8074807f00cc06d862d1136127424a8114807700ec00b80db005e00cc06b845f018a018201dc0290192003c01d84cd261900ee615930c802f00dc061803f0186033436180d1002e00ec0448c570a3a09140d6840481130114068406182ce297201dc0d703dd005e00780c3002e010406b802f0112030c06686c30056007405380a509fe0e7a00bc677019a1b0c36081c1038602946de400f8206043c06d800f0066005c23080550d86048422f8601022204240eb803b01f60184047906e802f00cc06d800f08be00dc01980db001e448422f87570c0d003e08481110206003c08d8017018a045c066411b801e034462b8044822f00a436085e3261a046c253400f822e00dc08881090bc2043c0628a5d023a3f3400781d6823b00bc0df4117806e036c06c80290c9200ac98680c921b2084c08b411b80ae03142ac8ba9046618ba007c79704de148c1ac40018002003a057c001015d045e00081e6822700048a3410b80023a3a083c0010471041600085068203000453140ff8002251a002d125000903ee000896e81f3000491e40f79566001207ac0010c0903c6332800481df000463540eb80022d52074c001168d039e000952081cb000491c40e380025a22070d1fd0009037e000968a81bb0004a7c40d58002477a069c001258d03468848004819b1abc00240cb8d520012064c6d30009031e3498004818b1a4400240c38d1e0012060c00110d902fe0008a08817b00041f540b980020f9a056c001043502a60008a06814700044c2409f8002283204ec0011425026e0008a0e80ef00044f0407580020c7a038c6ad000901b600089b680d31a9c00240619b5e360c13b8d8e80ab44440024053800a083429190ef1de100660008018809f5a54002404580020e0a01ed645000900e60008383001900c60048a72801b00342689092801b0014000950103ae00c46cc80150c4e349c2f0827b04e641640068261109100de31380048063000410c842a804f18dc03440218a86001200fc411124500661f792148013075c0108001000a28241898411004e189c00c800b0d7200246f78a37015a0f144de809103c100660008a09062628c4269801f063a553431b8c170f5228dc51990cf00323c6a013c00500025914269821b1f8a18147f240098002009c50491630f5e1bbc2088313029a196431e88750c5a18bc9ed80090062134c10d8ea50c0a4f5470240318002001417d85431a3a00dc945836500620fac1ce80d0804f00040028a0922c61ebc3778313029a009c36985430f6a0d3401c92a922f201147798e08807300140008a090626009c36985430f6a10447e6814d0cb218f443a862f1d663b3403a8ee8804f0004269821b1fae18147de4021800200140eb869114120c4c51b802123521a3431e802702662f8a013c001000a2824189868d14f608fc8fe8a328043001400086b70822282407d802114621b4c0a18c330afe54c431f8b4d1e5244ec0ea86371849008600086b7082228241898201045255c43d88c250fde00642d7401f882216f2008c00500023474552400b800a00e4000c005001600a4000838103a619fc4f380111446007c0364011800a1b54871800500020e04005802913ce075c04e8a3100221ab40e985331316008403086b906f626f4029823f200a1dfc3c387ef007a078424f849b08220304859854b0b550086002801100021ab4038400b80161ae402a800b00421adc014972c80430014335866903a63c9c008401f800a000435d81e107661ae400886ad0d4a007cade8ca727c601dc33c401f800a1aec05c400b800a00041c080110d5a074c010800b027a075c04d80270772007c058804f1196264430b8146809f009c02a80050002074c00886ad0a66027a013c09b0042075c05e8f9903ae074c33f8027061a1fc440380a8804f0014000838100221ab4ade802700aa007c1c98431024e028c02789c28137001401081d70daa026c87180bd800a00a4000838103a65bb41bd97248137008404d800503a6014c11f8ddf017300f40f0409b800a074c00880010d5a14cc31c809b1ec6018404fc4dd007a178c0f0823f1ea5026e00280290daa438cb924071aa02026a029c0050002004435685e28043001400080110d5a074c2998de70bc5007e0028001070200a404f4001800a1b5434886b100a6001403880290002007c01081d30cfe004429986d500165c6c0ee83d52e5a104443a878b10be26f42e2858907721b1c31b8061144501c60eb80b903a604f4002800100525cb4008854303ba00841ea86d50d221ac4308801f03a619fc299804b10be25f42c48f6300c2133c4c480711a4d02e600286d50d221ac4029c0110002))) (q (ReplayFast.packedGroup 5 0x37bc0eb84111c6a00a400b8f990c7200944de89c10b1202349bb40178052588c00381d328d2178c00281d700ae08fc672895d01fa0782003c017000e006c0438076803702740e981e10052030405f801b0152019c01a80a280371adc03e4007805201b431c809d0d6e37bc0e987170d7e1dc43c4802f00ee075c12080fb0afe0c8c00182bd0036026c09a8095000e008c0148020805f1adc036863907a500ae09686690cd651ea012c07b2b79007606481d4802f0d2c002400181960002008c0710001003e0048a64800f00dc0148001008a007400b80110002003c02280c328d2178cad48ca700ca001a010d4ed276206a200ec021001d006e02881d2802f003c01080ac801f000402280290186033406480ad001e004603380e104920262007c00f0186033406480111e4a01bc25e84b9016a1822008c039001f000406180cd019202b4072800f06be098c399400f994e030c06680c90216037400880172a8e1b0c1bf81e301a62ac400780aa802f00041b0851d1f09004600080c3019a032406e802b06ce182a006cd411daa09d47614007800201c476d4005808a0002001c1d30546000c0eb80050616053403a8cf10645001600181d703a6027435b8322800700c4001971b07aa005c2bf972c80070004b8d830b10f20a8c08080450dce074c12080e126b600dc653972d17e21adc62f8c5703c2144c02a86c3005900060398007000200440638005006e000c28a860a800f0004008800d00060dd481e8037000d000e000801104c600dc000801128d203840cc8ce5000500360fe800c800f004405e80d304ca057c81a4001800e01240008029003634dc01780010022006c69b80050696007428a850d27b635446cd8d9700ba04640ed8157095a46fc0068e79020e01bc4458d891ace01646cf401d800e00cc0008011003634dc1a5801d099e359c2448583092a12840128d25104e3542019c5e1012d006e00880070052006ca06402f90ea367c263800c800f540400381d7005e35ca003d44b002618ba000c00d03ae01ac03781fd01ea00040038fcf1ae5000603580050022031c28a850b08ae35cc2f08000804b004406380050a220594086804d004606f4a7680ba803b0014008849101a9001e00880c7003a03c400380bc803b004417f94410f4d000e01480028023004403981d7082200348bc80f500de00dc6ce93ab20ba09ec4349008802301cc00884cf001900460eb9501002201cc002801d29da00940348001275610f407f845e803b00442c180732a02001405c801d218a2124136882d04d652ec06c80ed010600cc26b845f01d603a4049805b00be01a436381af015d) (q (ReplayFast.packedGroup 4 0x2fc09e81d7000e004400185e5029a0034005863f013900360148001017e023400a809f21b202a431b81ca80173c1c0718f4f002602040064009814600160eb8003000a002401480010016003c4ca8a45146e019c8728a2d004e011a007d531078a0082005c5e5009e26544269531078a02140f040098052074c0eb80030bca0644004813d000e00440a68313001600ac76a863701fe03e408980e300324cec7838ddd1a8218fc0078a2d00a65324265400b8052064400485e5011a003c048800b03420782007c5e5148a06d404889fc8007075c014801b0006006c4be80290036003c003801100ea074c2f2813d029a03ec76a8f6f2a023b3c2918d348037006c4e381d303ae090431c802303a61e141a1866b27ad008e00386110ee21bbc0d5401b83ae000431f86b703a619fc00d80070c2203ec0ad83c503c253b47cc913a8037001c308863f0d6e074c33f878b00d9005e33f801e80030004003c03d000e005c44b801b004618dc51681632b520012011c0050052001c00b801b1bde075c1898023229e037c033801f1459008e35d8021810e078200dc02903a6271c31c802113e2075c00180cf0482078419b83b7005a006c03c40218052271c1878639148a28dc0218ee103c226541db85e3047e028200dc6b900c5005e01486b7000e) (ReplayFast.packedGroup 3 0xc003803703a6075c000809b14920c4c005800d1452007403381e1000a0022006c001000e00dc52486b703a6026c00b81d68017000452486b703a6075c04d8313000e184433f8ffd1385000e00380370002290400380370002026c0018007006e074c0eb867f00020c4c18e800b1492264435b8067003e28a2005c003000e00dc008861103a6075c00080751a16012c4e14003800e00dc000808d00050026162921e800b00a41ea4003805228ca000c00100060024002800b009e4394023809d0eb2027a005c029017e0234027809e8013002401481d3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39372 : (runProg 6 (evenMask 217) (s39372,get4 s39372 0) p39372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h76 h84 h90 h98 h100 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39372 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,Z7518,(R u1 Z4 1)⟩,⟨Z774,(R (R Z4824 u12 12) u76 76),Z774,Z774⟩,⟨Z1637,Z5423,Z1637,Z1637⟩,⟨Z2658,Z6933,Z2658,Z2658⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4020 u12 12) u76 76),(R (R Z7749 u28 28) u40 40),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z989,Z4956,Z989,Z989⟩,⟨(R u117 Z1905 117),(R Z5571 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3018,Z7050,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R Z4275 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5107 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u98 Z2173 98),(R Z6409 u28 28),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z3359,(R Z7166 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z638,(R (R Z4736 u12 12) u76 76),Z638,Z638⟩,⟨Z1427,Z5269,Z1427,Z1427⟩,⟨(R u126 Z2393 126),Z6811,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,(R Z7322 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3863,(R Z7591 u28 28),(R u65 Z24 65)⟩,⟨(R Z810 u76 76),(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1656,(R Z5452 u100 100),Z1656,Z1656⟩,⟨(R u56 Z2684 56),Z6964,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z284,Z4067,(R Z7787 u40 40),Z284⟩,⟨Z1070,Z4984,Z1070,Z1070⟩,⟨(R u98 Z1963 98),Z5630,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7073,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4371,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5141 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2233 107),Z6716,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3422,Z7193,Z3422,Z3422⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1481,(R Z5320 u90 90),Z1481,Z1481⟩,⟨(R u107 Z2438 107),Z6849,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3609,(R Z7388 u40 40),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R Z7633 u28 28),(R u1 Z41 1)⟩,⟨Z875,(R (R Z4884 u12 12) u76 76),Z875,Z875⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5492,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u56 Z2834 56),Z6986,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4131 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1104,(R Z5041 u127 127),Z1104,Z1104⟩,⟨(R u71 Z2018 71),Z5710,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3202 126),(R Z7102 u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4467 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1282 u90 90),(R Z5203 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2271 107),Z6744,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3458,Z7244,Z3458,Z3458⟩⟩,⟨⟨Z701,(R (R Z4777 u12 12) u76 76),Z701,Z701⟩,⟨Z1553,(R Z5345 u90 90),Z1553,Z1553⟩,⟨Z2490,Z6890,Z2490,Z2490⟩,⟨Z3651,(R Z7439 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3994 u12 12) u76 76),Z7698,(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,(R Z4925 u100 100),Z954,Z954⟩,⟨Z1826,(R (R Z5531 u100 100) u127 127),Z1826,Z1826⟩,⟨(R u57 Z2937 57),Z7023,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4195,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5822 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3321,(R Z7134 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z531,Z4582,Z531,Z531⟩,⟨Z1370,(R Z5235 u100 100),Z1370,Z1370⟩,⟨Z2334,Z6772,Z2334,Z2334⟩,⟨Z3517,(R Z7284 u40 40),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4800 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1590,(R Z5375 u90 90),Z1590,Z1590⟩,⟨(R u114 (R u98 Z2602 98) 114),Z6911,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,⟨Z3729,Z7477,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R Z7529 u28 28),(R u1 Z12 1)⟩,⟨(R Z783 u12 12),(R (R Z4828 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1641,(R Z5430 u127 127),Z1641,Z1641⟩,⟨(R Z2662 u113 113),Z6937,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4031 u12 12) u76 76),(R (R Z7754 u28 28) u40 40),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z4965 u127 127),Z1044,Z1044⟩,⟨Z1924,(R Z5591 u100 100),Z1924,Z1924⟩,⟨(R u57 Z3029 57),Z7057,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4307 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1187,(R Z5117 u84 84),Z1187,Z1187⟩,⟨(R u107 Z2217 107),(R Z6515 u40 40),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3376,Z7170,Z3376,Z3376⟩⟩,⟨⟨Z647,(R (R Z4740 u12 12) u76 76),Z647,Z647⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5285,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2404,(R Z6829 u28 28),Z2404,Z2404⟩,⟨Z3570,(R Z7343 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7595 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R (R Z4854 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1674 1),Z5457,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6969,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z290,Z4082,(R Z7823 u40 40),Z290⟩,⟨Z1080,(R Z4995 u100 100),Z1080,Z1080⟩,⟨Z1977,Z5645,Z1977,Z1977⟩,⟨Z3115,Z7079,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z424 65),Z4383,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R Z5152 u84 84),Z1235,Z1235⟩,⟨(R u107 Z2237 107),Z6727,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3428,Z7200,Z3428,Z3428⟩⟩,⟨⟨Z682,(R (R (R Z4761 u12 12) u76 76) u84 84),Z682,Z682⟩,⟨(R Z1495 u125 125),(R Z5327 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2461,Z6866,Z2461,Z2461⟩,⟨Z3614,Z7394,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3974 u12 12) u76 76),(R (R Z7647 u28 28) u40 40),(R u65 Z64 65)⟩,⟨(R u114 Z909 114),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z5509 u100 100),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6996 u28 28) u40 40),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4144 u84 84) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1110,(R Z5059 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2023 71),Z5727,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z7107,Z3231,Z3231⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4511 u100 100) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5210 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,Z6749,Z2295,Z2295⟩,⟨Z3472,(R (R Z7252 u28 28) u40 40),Z3472,Z3472⟩⟩,⟨⟨Z705,(R (R (R Z4784 u12 12) u76 76) u90 90),Z705,Z705⟩,⟨Z1562,(R (R Z5352 u90 90) u100 100),Z1562,Z1562⟩,⟨Z2497,Z6895,Z2497,Z2497⟩,⟨Z3661,(R Z7446 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3998 u12 12) u76 76),Z7715,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R Z4936 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1839 u34 34) u40 40),Z5537,(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,⟨(R u57 Z2943 57),(R Z7027 u40 40),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4211,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5088 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6029,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3328,(R Z7140 u40 40),Z3328,Z3328⟩⟩,⟨⟨Z599,Z4643,Z599,Z599⟩,⟨Z1376,Z5245,Z1376,Z1376⟩,⟨(R Z2344 u125 125),Z6786,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3524,Z7289,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4805 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1602 u127 127),(R Z5392 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2620,Z6918,Z2620,Z2620⟩,⟨Z3739,Z7484,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,Z7561,(R u1 Z16 1)⟩,⟨Z798,(R (R Z4836 u12 12) u76 76),Z798,Z798⟩,⟨Z1646,Z5435,Z1646,Z1646⟩,⟨Z2666,Z6942,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4044 u12 12) u76 76),(R (R Z7760 u28 28) u40 40),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z4971,Z1051,Z1051⟩,⟨(R (R Z1949 u34 34) u46 46),Z5606,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7063 u40 40),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4322 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1198 56),(R (R Z5127 u84 84) u100 100),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u107 Z2222 107),(R (R Z6551 u28 28) u40 40),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3386,Z7181,Z3386,Z3386⟩⟩,⟨⟨Z652,(R (R Z4746 u12 12) u76 76),Z652,Z652⟩,⟨Z1461,(R Z5297 u127 127),Z1461,Z1461⟩,⟨Z2417,Z6835,Z2417,Z2417⟩,⟨Z3579,(R Z7353 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,Z7614,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R Z4861 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5466,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6975,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z294,Z4095,Z7830,Z294⟩,⟨Z1095,Z5010,Z1095,Z1095⟩,⟨(R u7 Z1995 7),(R (R Z5662 u100 100) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3119 u122 122),Z7084,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4422 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),(R (R Z5171 u84 84) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2241 107),Z6734,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3445,Z7212,Z3445,Z3445⟩⟩,⟨⟨Z687,(R (R (R Z4768 u12 12) u76 76) u90 90),Z687,Z687⟩,⟨(R Z1499 u125 125),(R Z5332 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6877 u40 40),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3618,(R Z7413 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7684,(R u98 (R u65 Z68 65) 98)⟩,⟨Z919,(R Z4907 u84 84),Z919,Z919⟩,⟨(R Z1787 u43 43),Z5514,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2891 56),Z7005,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4162 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u118 118),(R Z5065 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2078 u100 100),Z5766,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3235 u64 64),Z7122,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4546,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1358,Z5215,Z1358,Z1358⟩,⟨(R Z2318 u46 46),(R Z6754 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3498,Z7258,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1574,Z1574⟩,⟨Z2501,Z6899,Z2501,Z2501⟩,⟨Z3672,(R Z7450 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4004 u12 12) u76 76) u100 100),Z7727,(R Z163 u12 12)⟩,⟨Z971,(R Z4941 u90 90),Z971,Z971⟩,⟨Z1893,Z5546,Z1893,Z1893⟩,⟨(R u57 Z2948 57),Z7036,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,Z4247,Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z5092 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6127,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,(R Z7153 u40 40),Z3337,Z3337⟩⟩,⟨⟨Z621,Z4667,Z621,Z621⟩,⟨Z1385,(R Z5256 u100 100),Z1385,Z1385⟩,⟨(R u126 Z2377 126),Z6795,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3531,Z7296,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,(R Z5401 u90 90),Z1606,Z1606⟩,⟨Z2644,Z6923,Z2644,Z2644⟩,⟨Z3757,(R Z7496 u40 40),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R Z7583 u40 40),(R u65 Z20 65)⟩,⟨(R Z806 u76 76),(R (R (R Z4841 u12 12) u76 76) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1652,(R Z5442 u127 127),Z1652,Z1652⟩,⟨Z2674,(R Z6954 u40 40),Z2674,Z2674⟩⟩,⟨⟨Z268,Z4055,(R Z7765 u28 28),Z268⟩,⟨(R u117 Z1058 117),(R Z4979 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,Z5612,Z1954,Z1954⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7068,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4343,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R (R Z5136 u84 84) u100 100),Z1210,Z1210⟩,⟨(R u107 Z2226 107),(R Z6683 u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3412,Z7188,Z3412,Z3412⟩⟩,⟨⟨Z663,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z663,Z663⟩,⟨(R Z1472 u30 30),(R (R Z5315 u90 90) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2428 107),(R (R Z6843 u28 28) u40 40),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3594,Z7366,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R Z7625 u40 40),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R (R Z4876 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5481,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6979,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z298,(R Z4123 u84 84),(R Z7843 u40 40),Z298⟩,⟨(R Z1100 u30 30),Z5029,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2010 71),(R (R Z5686 u100 100) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7096,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z450,Z4439,Z450,Z450⟩,⟨(R u121 Z1276 121),(R Z5197 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z6739,Z2256,Z2256⟩,⟨Z3452,Z7223,Z3452,Z3452⟩⟩,⟨⟨Z693,(R (R (R Z4772 u12 12) u76 76) u100 100),Z693,Z693⟩,⟨(R u126 Z1541 126),(R (R Z5340 u90 90) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2486,Z6886,Z2486,Z2486⟩,⟨Z3644,Z7421,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z3985 u12 12) u76 76) u90 90),(R (R Z7692 u28 28) u40 40),Z88⟩,⟨Z938,(R Z4913 u84 84),Z938,Z938⟩,⟨(R Z1791 u43 43),(R Z5521 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z7019,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4183 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u118 118),(R (R Z5074 u84 84) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5773 u127 127),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7128 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4559,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1363 u28 28),Z5225,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2323,Z6760,Z2323,Z2323⟩,⟨Z3505,Z7275,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,(R Z5368 u90 90),Z1581,Z1581⟩,⟨Z2505,Z6905,Z2505,Z2505⟩,⟨Z3708,(R Z7469 u40 40),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4012 u12 12) u76 76),(R Z7735 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z980,(R (R Z4951 u90 90) u127 127),Z980,Z980⟩,⟨Z1899,Z5561,Z1899,Z1899⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7042,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4259 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5102 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u34 34) u46 46),Z6277,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3352,Z7161,Z3352,Z3352⟩⟩,⟨⟨Z629,(R Z4731 u127 127),Z629,Z629⟩,⟨Z1390,Z5261,Z1390,Z1390⟩,⟨(R u126 Z2386 126),(R Z6801 u40 40),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,Z7303,Z3546,Z3546⟩⟩,⟨⟨Z762,(R (R Z4816 u12 12) u76 76),Z762,Z762⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5418,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2648,Z6928,Z2648,Z2648⟩,⟨Z3761,Z7508,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R Z7522 u28 28),(R u1 Z5 1)⟩,⟨Z778,(R (R (R Z4825 u12 12) u76 76) u127 127),Z778,Z778⟩,⟨Z1638,Z5424,Z1638,Z1638⟩,⟨Z2659,Z6934,Z2659,Z2659⟩⟩,⟨⟨Z194,(R (R Z4022 u12 12) u76 76),(R Z7750 u28 28),Z194⟩,⟨(R Z992 u28 28),Z4958,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1911 117),(R Z5580 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3019 57),Z7051,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4283 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5108 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u98 Z2177 98),(R Z6411 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3372,Z7167,Z3372,Z3372⟩⟩,⟨⟨Z641,(R (R Z4737 u12 12) u76 76),Z641,Z641⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5270,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),(R Z6813 u40 40),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,Z7326,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R (R Z7592 u28 28) u40 40),(R u65 Z25 65)⟩,⟨Z811,(R (R Z4849 u12 12) u76 76),Z811,Z811⟩,⟨Z1657,(R (R Z5453 u100 100) u127 127),Z1657,Z1657⟩,⟨(R u56 Z2685 56),Z6965,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z287,Z4071,Z7792,Z287⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨Z1965,(R Z5631 u127 127),Z1965,Z1965⟩,⟨(R (R Z3097 u28 28) u64 64),Z7075,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4374 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u120 120),(R Z5146 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 Z2234 107),Z6719,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3424,Z7195,Z3424,Z3424⟩⟩,⟨⟨Z679,(R (R (R Z4757 u12 12) u76 76) u84 84),Z679,Z679⟩,⟨Z1485,(R Z5322 u90 90),Z1485,Z1485⟩,⟨(R u107 Z2440 107),Z6852,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3610,(R Z7390 u40 40),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3895 u12 12) u76 76),Z7636,(R u1 Z43 1)⟩,⟨Z885,(R (R Z4887 u12 12) u76 76),Z885,Z885⟩,⟨(R u98 Z1756 98),(R Z5493 u127 127),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2842,Z6988,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z307 7),(R Z4135 u84 84),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1105,(R Z5050 u127 127),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5712,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3203 126),Z7103,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4483 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5207 u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2274 107),Z6745,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3469,Z7245,Z3469,Z3469⟩⟩,⟨⟨Z702,(R (R Z4779 u12 12) u76 76),Z702,Z702⟩,⟨Z1554,(R Z5347 u90 90),Z1554,Z1554⟩,⟨Z2491,(R Z6891 u28 28),Z2491,Z2491⟩,⟨Z3653,Z7440,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3995 u12 12) u76 76),Z7703,(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z4926,Z958,Z958⟩,⟨Z1827,Z5532,Z1827,Z1827⟩,⟨(R u57 Z2938 57),Z7024,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4199,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R Z5837 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,(R Z7135 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u107 Z535 107),Z4583,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1372,Z5236,Z1372,Z1372⟩,⟨Z2336,Z6773,Z2336,Z2336⟩,⟨Z3519,(R Z7285 u40 40),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,(R Z5377 u90 90),Z1591,Z1591⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z6912 u40 40),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3733,(R Z7479 u40 40),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,Z7532,(R u1 Z13 1)⟩,⟨Z787,(R (R Z4830 u12 12) u76 76),Z787,Z787⟩,⟨Z1642,(R Z5431 u100 100),Z1642,Z1642⟩,⟨(R Z2663 u113 113),Z6939,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4032 u12 12) u76 76),(R Z7755 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),Z4966,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1934,(R Z5596 u100 100),Z1934,Z1934⟩,⟨(R u57 Z3031 57),(R Z7058 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4311 u90 90) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,(R Z5119 u84 84),Z1193,Z1193⟩,⟨(R u107 Z2219 107),Z6519,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3382,Z7172,Z3382,Z3382⟩⟩,⟨⟨Z649,(R (R Z4741 u12 12) u76 76),Z649,Z649⟩,⟨(R (R Z1445 u76 76) u84 84),Z5287,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2409,Z6830,Z2409,Z2409⟩,⟨Z3572,Z7346,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7596 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R (R Z4857 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1675 1),Z5462,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2761 117),Z6970,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z291,Z4083,(R Z7825 u40 40),Z291⟩,⟨Z1082,(R (R Z5001 u100 100) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5646 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3116,Z7080,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z427 65),Z4391,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z5156 u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2238 107),Z6731,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3430,Z7208,Z3430,Z3430⟩⟩,⟨⟨Z683,(R (R (R Z4763 u12 12) u76 76) u84 84),Z683,Z683⟩,⟨(R Z1496 u125 125),(R (R Z5328 u90 90) u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6870,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3615,Z7398,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z3975 u12 12) u76 76),(R Z7650 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4903 u12 12) u76 76) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1765,Z5510,Z1765,Z1765⟩,⟨(R u56 Z2879 56),(R Z6997 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4147 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1113,(R (R Z5061 u84 84) u100 100),Z1113,Z1113⟩,⟨Z2058,Z5730,Z2058,Z2058⟩,⟨(R Z3232 u64 64),(R Z7118 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4515,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1341,Z5211,Z1341,Z1341⟩,⟨Z2306,Z6750,Z2306,Z2306⟩,⟨Z3489,(R Z7253 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1564,(R (R Z5353 u90 90) u100 100),Z1564,Z1564⟩,⟨Z2498,(R Z6896 u40 40),Z2498,Z2498⟩,⟨Z3663,(R Z7447 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3999 u12 12) u76 76),Z7716,Z141⟩,⟨(R Z967 u84 84),(R Z4937 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1844 u34 34) u40 40),(R Z5541 u127 127),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u57 Z2944 57),(R Z7029 u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4215,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5089 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6031,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3331,Z7141,Z3331,Z3331⟩⟩,⟨⟨Z609,Z4644,Z609,Z609⟩,⟨Z1379,(R Z5246 u127 127),Z1379,Z1379⟩,⟨(R Z2345 u125 125),(R Z6788 u40 40),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3527,Z7290,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4806 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1603 u127 127),(R Z5395 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2623,Z6919,Z2623,Z2623⟩,⟨Z3741,Z7486,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R Z7568 u28 28),(R u1 Z17 1)⟩,⟨Z799,(R (R (R Z4837 u12 12) u76 76) u127 127),Z799,Z799⟩,⟨Z1649,Z5436,Z1649,Z1649⟩,⟨(R u56 Z2671 56),Z6947,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4046 u12 12) u76 76) u127 127),(R (R Z7761 u28 28) u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),Z4972,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R Z1950 u34 34) u40 40) u46 46),(R Z5607 u127 127),(R (R (R Z1950 u34 34) u40 40) u46 46),(R (R (R Z1950 u34 34) u40 40) u46 46)⟩,⟨(R u121 Z3048 121),Z7064,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4327,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1200 56),(R (R Z5128 u84 84) u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2223 107),(R Z6555 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3388,(R Z7183 u40 40),Z3388,Z3388⟩⟩,⟨⟨Z653,(R (R Z4749 u12 12) u76 76),Z653,Z653⟩,⟨(R Z1469 u30 30),(R Z5306 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2423 u43 43),(R Z6839 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3589,(R Z7356 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,Z7615,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R (R Z4863 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5468,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z6976,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z295,Z4115,(R Z7835 u40 40),Z295⟩,⟨(R Z1097 u30 30),(R Z5011 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),(R Z5664 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3120 u122 122),Z7086,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z436,Z4427,Z436,Z436⟩,⟨(R u57 Z1248 57),(R (R Z5177 u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6735,Z2242,Z2242⟩,⟨Z3446,(R Z7217 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z689,(R (R Z4769 u12 12) u76 76),Z689,Z689⟩,⟨(R u126 Z1530 126),(R Z5333 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2482,Z6879,Z2482,Z2482⟩,⟨Z3619,Z7416,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7688 u28 28),(R u65 Z69 65)⟩,⟨Z922,(R (R Z4909 u84 84) u100 100),Z922,Z922⟩,⟨Z1788,Z5516,Z1788,Z1788⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z7016,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4163 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R Z5071 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5767 u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3302 126),(R Z7123 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4547,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1359,(R Z5221 u127 127),Z1359,Z1359⟩,⟨(R Z2319 u46 46),Z6757,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3500,Z7262,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,(R Z5363 u90 90),Z1578,Z1578⟩,⟨Z2502,Z6900,Z2502,Z2502⟩,⟨Z3675,(R Z7451 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4006 u12 12) u76 76),Z7728,Z164⟩,⟨Z973,(R Z4942 u90 90),Z973,Z973⟩,⟨(R Z1894 u53 53),Z5549,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2956 121),Z7038,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4248,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5094 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6131 u28 28),Z2136,Z2136⟩,⟨Z3339,Z7155,Z3339,Z3339⟩⟩,⟨⟨Z625,(R Z4671 u127 127),Z625,Z625⟩,⟨Z1386,(R (R Z5257 u100 100) u127 127),Z1386,Z1386⟩,⟨(R u126 Z2380 126),(R Z6796 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3533,(R Z7297 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z754,(R (R Z4813 u12 12) u76 76),Z754,Z754⟩,⟨Z1614,(R (R Z5402 u90 90) u127 127),Z1614,Z1614⟩,⟨Z2645,Z6925,Z2645,Z2645⟩,⟨Z3758,Z7497,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z7584,(R u65 Z21 65)⟩,⟨(R Z807 u76 76),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1653,(R Z5443 u100 100),Z1653,Z1653⟩,⟨Z2675,Z6955,Z2675,Z2675⟩⟩,⟨⟨Z269,Z4061,(R Z7777 u40 40),Z269⟩,⟨(R u117 Z1062 117),Z4980,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u98 Z1955 98),Z5615,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z3071,Z7069,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4362,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R (R (R Z5137 u84 84) u100 100) u127 127),Z1222,Z1222⟩,⟨(R u107 Z2228 107),Z6713,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3413,Z7189,Z3413,Z3413⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1473,(R Z5316 u90 90),Z1473,Z1473⟩,⟨Z2431,(R Z6845 u28 28),Z2431,Z2431⟩,⟨Z3595,(R Z7378 u40 40),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R Z7626 u40 40),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R (R Z4878 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1743 98),Z5486,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u62 Z2792 62),Z6980,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4125 u84 84) u90 90),(R Z7844 u40 40),(R u7 Z302 7)⟩,⟨(R Z1101 u30 30),Z5034,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),(R (R Z5692 u100 100) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z457,Z4440,Z457,Z457⟩,⟨(R u121 Z1277 121),(R Z5198 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z6741,Z2259,Z2259⟩,⟨Z3454,Z7224,Z3454,Z3454⟩⟩,⟨⟨Z695,(R (R Z4773 u12 12) u76 76),Z695,Z695⟩,⟨(R u126 Z1542 126),(R Z5341 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2487,Z6887,Z2487,Z2487⟩,⟨Z3645,Z7427,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7693 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R Z4914 u84 84),Z940,Z940⟩,⟨(R u107 Z1805 107),(R Z5522 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z7020,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4186 u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5075 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2083,(R Z5788 u127 127),Z2083,Z2083⟩,⟨Z3317,(R Z7131 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4560,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1364 u28 28),Z5227,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2326,Z6761,Z2326,Z2326⟩,⟨Z3506,Z7276,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,(R Z5371 u90 90),Z1582,Z1582⟩,⟨Z2506,Z6906,Z2506,Z2506⟩,⟨Z3710,Z7470,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4017 u12 12) u76 76),(R (R Z7736 u28 28) u40 40),(R (R Z189 u76 76) u100 100)⟩,⟨Z982,Z4952,Z982,Z982⟩,⟨(R u117 Z1900 117),Z5564,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4263 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R Z5103 u84 84) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u34 34) u46 46),Z6313,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3353,(R Z7163 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z631,(R (R (R Z4733 u12 12) u76 76) u84 84),Z631,Z631⟩,⟨Z1391,Z5263,Z1391,Z1391⟩,⟨(R u126 Z2388 126),Z6802,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,Z7305,Z3547,Z3547⟩⟩,⟨⟨Z768,(R (R Z4818 u12 12) u76 76),Z768,Z768⟩,⟨Z1633,(R Z5419 u100 100),Z1633,Z1633⟩,⟨Z2649,Z6929,Z2649,Z2649⟩,⟨Z3762,(R Z7512 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R (R Z7526 u28 28) u40 40),(R u1 Z6 1)⟩,⟨(R Z779 u12 12),(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1639,Z5426,Z1639,Z1639⟩,⟨(R Z2660 u113 113),Z6935,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4023 u12 12) u76 76),(R Z7751 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z996 u28 28),Z4959,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u117 Z1914 117),(R Z5586 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3020 57),Z7054,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4284 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R Z5114 u84 84) u127 127),Z1182,Z1182⟩,⟨(R u98 Z2180 98),(R Z6493 u28 28),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3373,Z7168,Z3373,Z3373⟩⟩,⟨⟨Z644,(R (R Z4738 u12 12) u76 76),Z644,Z644⟩,⟨(R (R Z1442 u84 84) u90 90),Z5272,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2396,Z6814,Z2396,Z2396⟩,⟨Z3568,Z7328,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7593 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R (R Z4851 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,Z5454,Z1658,Z1658⟩,⟨Z2686,(R Z6966 u40 40),Z2686,Z2686⟩⟩,⟨⟨Z288,(R Z4074 u100 100),Z7819,Z288⟩,⟨Z1077,(R Z4990 u127 127),Z1077,Z1077⟩,⟨(R u98 Z1968 98),Z5636,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3107,(R Z7077 u40 40),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z421 65),Z4379,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5147 u84 84) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2235 107),(R Z6721 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3425,(R Z7197 u40 40),Z3425,Z3425⟩⟩,⟨⟨Z680,(R (R (R Z4758 u12 12) u76 76) u84 84),Z680,Z680⟩,⟨Z1487,(R Z5325 u90 90),Z1487,Z1487⟩,⟨(R Z2451 u127 127),(R Z6864 u40 40),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3611,(R Z7391 u40 40),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,Z7639,(R u65 Z62 65)⟩,⟨(R Z887 u50 50),(R (R (R Z4888 u12 12) u76 76) u127 127),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z5502 u127 127),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨(R u117 Z2863 117),(R Z6992 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4138 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1107,(R Z5056 u127 127),Z1107,Z1107⟩,⟨(R u71 Z2021 71),(R Z5716 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3209 126),Z7104,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z473,(R Z4506 u100 100),Z473,Z473⟩,⟨(R (R Z1311 u28 28) u30 30),Z5208,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2280,Z6746,Z2280,Z2280⟩,⟨Z3470,(R Z7248 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z703,(R (R Z4782 u12 12) u76 76),Z703,Z703⟩,⟨Z1557,(R Z5350 u90 90),Z1557,Z1557⟩,⟨Z2493,Z6892,Z2493,Z2493⟩,⟨Z3656,Z7442,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3996 u12 12) u76 76),(R Z7713 u40 40),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z4927,Z961,Z961⟩,⟨Z1828,Z5534,Z1828,Z1828⟩,⟨(R u57 Z2940 57),Z7025,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4203,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z5852 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,(R Z7136 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u107 Z538 107),(R Z4587 u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1373,Z5237,Z1373,Z1373⟩,⟨Z2339,Z6775,Z2339,Z2339⟩,⟨Z3521,Z7287,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4802 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1600,(R Z5380 u90 90),Z1600,Z1600⟩,⟨Z2613,Z6913,Z2613,Z2613⟩,⟨Z3735,(R Z7481 u40 40),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3831,(R Z7547 u40 40),(R u1 Z14 1)⟩,⟨Z788,(R (R Z4831 u12 12) u76 76),Z788,Z788⟩,⟨Z1643,Z5432,Z1643,Z1643⟩,⟨Z2664,Z6940,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4042 u12 12) u76 76),(R Z7757 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1047 u53 53),Z4968,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R (R (R Z1945 u34 34) u40 40) u46 46),(R (R Z5597 u100 100) u127 127),(R (R (R Z1945 u34 34) u40 40) u46 46),(R (R (R Z1945 u34 34) u40 40) u46 46)⟩,⟨(R u57 Z3033 57),Z7059,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4313,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1195 56),(R Z5125 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2220 107),(R Z6533 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3384,Z7173,Z3384,Z3384⟩⟩,⟨⟨Z650,(R (R Z4743 u12 12) u76 76),Z650,Z650⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5290,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2411,Z6832,Z2411,Z2411⟩,⟨Z3574,(R Z7348 u40 40),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7601,(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1678 1),(R Z5463 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z6971,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z292,Z4091,(R Z7826 u40 40),Z292⟩,⟨Z1088,Z5002,Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5652 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,Z7082,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z428 65),Z4415,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5165 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2239 107),Z6732,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3441,(R Z7210 u40 40),Z3441,Z3441⟩⟩,⟨⟨Z684,(R (R (R Z4766 u12 12) u76 76) u84 84),Z684,Z684⟩,⟨(R Z1497 u125 125),(R Z5329 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6874 u40 40),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3616,Z7404,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3976 u12 12) u76 76),(R Z7668 u40 40),(R u65 Z66 65)⟩,⟨Z917,(R (R Z4905 u84 84) u90 90),Z917,Z917⟩,⟨Z1768,Z5511,Z1768,Z1768⟩,⟨(R u56 Z2882 56),Z7002,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4151 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R Z5062 u84 84),Z1114,Z1114⟩,⟨Z2071,(R Z5731 u127 127),Z2071,Z2071⟩,⟨(R Z3233 u64 64),Z7119,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4523,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1352,Z5212,Z1352,Z1352⟩,⟨Z2310,Z6751,Z2310,Z2310⟩,⟨Z3491,(R Z7254 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1566,(R (R Z5356 u90 90) u100 100),Z1566,Z1566⟩,⟨Z2499,Z6897,Z2499,Z2499⟩,⟨Z3670,(R (R Z7448 u28 28) u40 40),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4000 u12 12) u76 76),(R Z7723 u40 40),Z160⟩,⟨(R Z968 u84 84),(R Z4938 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z5543,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7031,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4223,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R Z5090 u84 84) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6077,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3333,Z7143,Z3333,Z3333⟩⟩,⟨⟨Z615,(R Z4647 u127 127),Z615,Z615⟩,⟨Z1381,(R Z5247 u100 100),Z1381,Z1381⟩,⟨(R Z2346 u125 125),Z6789,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3528,Z7293,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4808 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1604 u127 127),(R (R Z5396 u90 90) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2632,Z6920,Z2632,Z2632⟩,⟨Z3754,(R Z7491 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7578 u28 28),(R u1 Z18 1)⟩,⟨Z800,(R (R (R Z4838 u12 12) u76 76) u100 100),Z800,Z800⟩,⟨Z1650,Z5438,Z1650,Z1650⟩,⟨(R u56 Z2672 56),Z6948,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z247,(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7763 u28 28),Z247⟩,⟨Z1054,Z4977,Z1054,Z1054⟩,⟨(R u98 Z1951 98),Z5609,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7065,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z386,Z4331,Z386,Z386⟩,⟨(R u56 Z1202 56),(R (R Z5131 u84 84) u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 Z2224 107),(R Z6673 u40 40),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3390,Z7184,Z3390,Z3390⟩⟩,⟨⟨Z654,(R (R (R Z4750 u12 12) u76 76) u127 127),Z654,Z654⟩,⟨(R Z1470 u30 30),(R Z5313 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2426 u43 43),(R Z6841 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3591,(R (R Z7357 u28 28) u40 40),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,Z7616,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R (R Z4866 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5471,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z6977 u40 40),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨Z296,(R Z4119 u127 127),Z7837,Z296⟩,⟨(R Z1098 u30 30),Z5019,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),(R Z5665 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u122 122),(R Z7090 u40 40),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z440,Z4431,Z440,Z440⟩,⟨(R u57 Z1253 57),(R Z5193 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2253,Z6737,Z2253,Z2253⟩,⟨Z3447,Z7220,Z3447,Z3447⟩⟩,⟨⟨Z690,(R (R Z4770 u12 12) u76 76),Z690,Z690⟩,⟨(R u126 Z1535 126),(R Z5338 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2484,Z6884,Z2484,Z2484⟩,⟨Z3620,(R Z7418 u40 40),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z3982 u12 12) u76 76),(R Z7690 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z926,(R Z4910 u84 84),Z926,Z926⟩,⟨(R Z1789 u43 43),Z5519,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7017 u40 40),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4170 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u118 118),(R (R Z5072 u84 84) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2080 u120 120),Z5769,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3303 126),Z7124,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z493,(R Z4551 u127 127),Z493,Z493⟩,⟨Z1360,Z5222,Z1360,Z1360⟩,⟨(R Z2320 u46 46),Z6758,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3501,(R Z7273 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,(R Z5365 u90 90),Z1579,Z1579⟩,⟨Z2503,Z6902,Z2503,Z2503⟩,⟨Z3677,Z7454,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4010 u12 12) u76 76),Z7729,(R Z165 u12 12)⟩,⟨Z976,(R Z4944 u90 90),Z976,Z976⟩,⟨(R Z1895 u53 53),(R Z5550 u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2957 121),Z7039,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4251 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5095 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2157 u34 34) u46 46),Z6145,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3341,(R Z7158 u40 40),Z3341,Z3341⟩⟩,⟨⟨Z626,Z4702,Z626,Z626⟩,⟨Z1388,Z5258,Z1388,Z1388⟩,⟨(R u126 Z2382 126),Z6797,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3534,Z7298,Z3534,Z3534⟩⟩,⟨⟨Z758,(R (R (R Z4814 u12 12) u76 76) u100 100),Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5411 u90 90) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6926,Z2646,Z2646⟩,⟨Z3759,(R Z7502 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R Z7588 u28 28),(R u65 Z22 65)⟩,⟨Z808,(R (R (R Z4844 u12 12) u76 76) u100 100),Z808,Z808⟩,⟨Z1654,(R Z5444 u100 100),Z1654,Z1654⟩,⟨Z2676,Z6959,Z2676,Z2676⟩⟩,⟨⟨Z270,Z4063,Z7778,Z270⟩,⟨(R u117 Z1064 117),Z4981,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u98 Z1957 98),(R Z5616 u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z3092 u64 64),Z7071,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4363,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R Z5138 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2230 107),Z6714,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3415,Z7191,Z3415,Z3415⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4754 u12 12) u76 76) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1475,(R Z5317 u90 90),Z1475,Z1475⟩,⟨(R u107 Z2432 107),(R Z6846 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3596,(R Z7383 u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,Z7627,(R u1 Z38 1)⟩,⟨(R Z859 u113 113),(R (R Z4881 u12 12) u76 76),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 (R u98 Z1744 98) 114),(R Z5487 u127 127),(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2825,(R Z6982 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4127 u84 84) u90 90),(R Z7848 u40 40),(R u7 Z304 7)⟩,⟨(R Z1102 u30 30),Z5037,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2013 71),(R (R Z5707 u100 100) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z3181 62),Z7098,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z459,Z4443,Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z5200 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6742,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3455,Z7241,Z3455,Z3455⟩⟩,⟨⟨Z699,(R (R Z4774 u12 12) u76 76),Z699,Z699⟩,⟨(R u126 Z1546 126),(R Z5342 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2488,Z6888,Z2488,Z2488⟩,⟨Z3647,Z7435,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3988 u12 12) u76 76) u90 90),(R Z7695 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,(R (R Z4920 u84 84) u127 127),Z942,Z942⟩,⟨(R u107 Z1808 107),(R Z5524 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2933 57),Z7021,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4187 u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,(R (R Z7132 u28 28) u40 40),Z3318,Z3318⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4562,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1368,Z5228,Z1368,Z1368⟩,⟨Z2328,Z6762,Z2328,Z2328⟩,⟨Z3510,(R Z7278 u40 40),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1584,(R (R Z5372 u90 90) u127 127),Z1584,Z1584⟩,⟨(R u57 Z2521 57),(R Z6907 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3713,Z7472,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4018 u12 12) u76 76),(R Z7737 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z983,Z4953,Z983,Z983⟩,⟨Z1902,(R Z5565 u127 127),Z1902,Z1902⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7046,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4266 u90 90) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5104 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u98 Z2164 98),Z6325,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3355,(R Z7164 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z632,(R (R Z4734 u12 12) u76 76),Z632,Z632⟩,⟨Z1392,Z5266,Z1392,Z1392⟩,⟨(R u126 Z2390 126),(R Z6808 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,Z7313,Z3550,Z3550⟩⟩,⟨⟨Z772,(R (R Z4819 u12 12) u76 76),Z772,Z772⟩,⟨Z1634,Z5420,Z1634,Z1634⟩,⟨Z2656,Z6931,Z2656,Z2656⟩,⟨Z3763,Z7515,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R Z7527 u28 28),(R u1 Z7 1)⟩,⟨(R Z780 u12 12),(R (R Z4827 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1640,Z5429,Z1640,Z1640⟩,⟨(R Z2661 u113 113),(R Z6936 u28 28),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4030 u12 12) u76 76),(R Z7752 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨Z1919,(R Z5588 u100 100),Z1919,Z1919⟩,⟨(R u57 Z3022 57),Z7055,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4306 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1184,(R (R Z5115 u84 84) u100 100),Z1184,Z1184⟩,⟨(R Z2185 u122 122),(R Z6495 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3375,Z7169,Z3375,Z3375⟩⟩,⟨⟨Z646,(R (R (R Z4739 u12 12) u76 76) u100 100),Z646,Z646⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5276 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z6822,Z2401,Z2401⟩,⟨Z3569,(R Z7338 u40 40),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R Z7594 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R Z4852 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5456,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2694 114),Z6967,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z289,Z4079,Z7821,Z289⟩,⟨Z1079,(R Z4991 u100 100),Z1079,Z1079⟩,⟨(R Z1974 u118 118),(R Z5637 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3114,Z7078,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z422 65),Z4382,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5150 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2236 107),Z6724,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3427,Z7199,Z3427,Z3427⟩⟩,⟨⟨Z681,(R (R (R Z4760 u12 12) u76 76) u84 84),Z681,Z681⟩,⟨Z1490,(R (R Z5326 u90 90) u127 127),Z1490,Z1490⟩,⟨Z2454,Z6865,Z2454,Z2454⟩,⟨Z3613,Z7392,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R Z7646 u28 28),(R u65 Z63 65)⟩,⟨(R u114 Z897 114),(R (R Z4896 u12 12) u76 76),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 (R u98 Z1758 98) 114),(R Z5508 u127 127),(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u117 Z2864 117),(R Z6994 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4139 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z5057 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5725,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7105,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z484,(R (R Z4510 u100 100) u127 127),Z484,Z484⟩,⟨(R Z1312 u28 28),Z5209,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6747,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3471,(R Z7250 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z704,(R (R (R Z4783 u12 12) u76 76) u127 127),Z704,Z704⟩,⟨Z1560,(R (R Z5351 u90 90) u127 127),Z1560,Z1560⟩,⟨Z2495,Z6894,Z2495,Z2495⟩,⟨Z3658,(R Z7444 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3997 u12 12) u76 76),Z7714,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),Z4929,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1838,Z5535,Z1838,Z1838⟩,⟨(R u57 Z2941 57),Z7026,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4208 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z6011 u40 40),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,Z7138,Z3326,Z3326⟩⟩,⟨⟨(R Z540 u76 76),Z4623,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1375,Z5239,Z1375,Z1375⟩,⟨(R Z2342 u125 125),(R Z6783 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3522,Z7288,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4803 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1601 u127 127),(R (R Z5381 u90 90) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2619,Z6914,Z2619,Z2619⟩,⟨Z3737,Z7483,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R Z7557 u40 40),(R u1 Z15 1)⟩,⟨Z794,(R (R Z4833 u12 12) u76 76),Z794,Z794⟩,⟨Z1644,Z5433,Z1644,Z1644⟩,⟨(R Z2665 u113 113),(R Z6941 u40 40),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4043 u12 12) u76 76),(R (R Z7759 u28 28) u40 40),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),Z4969,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5598,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z3046 121),Z7061,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4315,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1197 56),(R (R Z5126 u84 84) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2221 107),(R Z6535 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3385,(R Z7178 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z651,(R (R Z4744 u12 12) u76 76),Z651,Z651⟩,⟨Z1447,(R Z5291 u127 127),Z1447,Z1447⟩,⟨Z2415,(R Z6834 u40 40),Z2415,Z2415⟩,⟨Z3575,Z7349,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R Z7613 u40 40),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),(R (R Z4860 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5465,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z6972 u28 28),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z293,Z4092,Z7827,Z293⟩,⟨Z1089,Z5004,Z1089,Z1089⟩,⟨(R u7 Z1993 7),(R Z5653 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3118 u122 122),Z7083,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4419 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R Z5170 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2240 107),Z6733,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3443,Z7211,Z3443,Z3443⟩⟩,⟨⟨Z686,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z686,Z686⟩,⟨(R Z1498 u125 125),(R Z5330 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6876 u40 40),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3617,(R Z7406 u40 40),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7683,(R u65 Z67 65)⟩,⟨Z918,(R Z4906 u84 84),Z918,Z918⟩,⟨Z1771,Z5513,Z1771,Z1771⟩,⟨(R u56 Z2885 56),Z7003,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4159 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1116,(R Z5063 u84 84),Z1116,Z1116⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5737 u127 127),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R Z3234 u64 64),Z7121,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4527,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1355,Z5214,Z1355,Z1355⟩,⟨(R Z2316 u46 46),Z6753,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3495,(R Z7255 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1568,(R (R Z5361 u90 90) u100 100),Z1568,Z1568⟩,⟨Z2500,Z6898,Z2500,Z2500⟩,⟨Z3671,(R Z7449 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7725 u40 40),(R Z162 u12 12)⟩,⟨Z969,(R (R Z4940 u90 90) u100 100),Z969,Z969⟩,⟨Z1876,Z5544,Z1876,Z1876⟩,⟨(R u57 Z2947 57),Z7033,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4227,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R Z5091 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6079,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,Z7152,Z3335,Z3335⟩⟩,⟨⟨Z620,Z4666,Z620,Z620⟩,⟨Z1384,(R Z5251 u100 100),Z1384,Z1384⟩,⟨(R Z2347 u125 125),Z6794,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3530,Z7294,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4811 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1605 u127 127),(R Z5398 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2635,(R Z6922 u28 28),Z2635,Z2635⟩,⟨Z3756,Z7494,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,Z7581,(R u65 Z19 65)⟩,⟨(R Z805 u76 76),(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1651,Z5441,Z1651,Z1651⟩,⟨(R u56 Z2673 56),(R Z6949 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z267,(R (R (R Z4048 u12 12) u76 76) u127 127),(R Z7764 u28 28),Z267⟩,⟨(R u117 Z1056 117),(R Z4978 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,Z5610,Z1952,Z1952⟩,⟨(R u121 Z3059 121),Z7066,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,Z4339,Z387,Z387⟩,⟨Z1203,(R (R Z5133 u84 84) u100 100),Z1203,Z1203⟩,⟨(R u107 Z2225 107),(R Z6675 u40 40),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3395,Z7185,Z3395,Z3395⟩⟩,⟨⟨Z657,(R (R (R Z4751 u12 12) u76 76) u84 84),Z657,Z657⟩,⟨(R Z1471 u30 30),(R Z5314 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2427 u43 43),(R Z6842 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3593,(R Z7358 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R Z7623 u40 40),Z35⟩,⟨(R u65 Z849 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5472 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6978,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z297,(R Z4122 u84 84),Z7839,Z297⟩,⟨Z1099,(R Z5020 u127 127),Z1099,Z1099⟩,⟨(R u71 Z2007 71),(R Z5680 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7092,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z446,Z4432,Z446,Z446⟩,⟨(R u121 Z1274 121),(R (R Z5196 u90 90) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,(R Z6738 u28 28),Z2254,Z2254⟩,⟨Z3451,(R Z7222 u40 40),Z3451,Z3451⟩⟩,⟨⟨Z692,(R (R Z4771 u12 12) u76 76),Z692,Z692⟩,⟨(R u126 Z1536 126),(R (R Z5339 u90 90) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2485,Z6885,Z2485,Z2485⟩,⟨Z3642,Z7419,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z3983 u12 12) u76 76),(R Z7691 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z928,(R Z4911 u84 84),Z928,Z928⟩,⟨(R Z1790 u43 43),(R Z5520 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z7018,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4182 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u118 118),(R (R Z5073 u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5772,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3306 126),Z7126,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4558,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1361,Z5224,Z1361,Z1361⟩,⟨Z2321,(R Z6759 u40 40),Z2321,Z2321⟩,⟨Z3503,Z7274,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,(R Z5366 u90 90),Z1580,Z1580⟩,⟨Z2504,Z6904,Z2504,Z2504⟩,⟨Z3707,(R Z7456 u40 40),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4011 u12 12) u76 76),(R Z7734 u28 28),(R Z166 u12 12)⟩,⟨Z977,(R Z4950 u90 90),Z977,Z977⟩,⟨(R Z1897 u53 53),Z5559,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2963 121),Z7040,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4255 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R (R Z5101 u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2159 u46 46),Z6209,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,Z7160,Z3351,Z3351⟩⟩,⟨⟨Z628,(R Z4730 u127 127),Z628,Z628⟩,⟨Z1389,Z5260,Z1389,Z1389⟩,⟨(R u126 Z2384 126),Z6799,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3545,Z7300,Z3545,Z3545⟩⟩,⟨⟨Z761,(R (R Z4815 u12 12) u76 76),Z761,Z761⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5417 u90 90) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2647,(R Z6927 u40 40),Z2647,Z2647⟩,⟨Z3760,Z7505,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R Z7590 u28 28),(R u65 Z23 65)⟩,⟨(R Z809 u76 76),(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1655,(R Z5447 u100 100),Z1655,Z1655⟩,⟨(R u56 Z2683 56),(R Z6961 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z272,Z4065,Z7780,Z272⟩,⟨(R u117 Z1067 117),Z4983,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u98 Z1961 98),Z5625,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7072 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4367 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5140 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2232 107),Z6715,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3418,(R Z7192 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1476,(R Z5319 u90 90),Z1476,Z1476⟩,⟨(R u107 Z2434 107),(R Z6847 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3606,Z7384,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,Z7628,(R u1 Z40 1)⟩,⟨Z864,(R (R (R Z4882 u12 12) u76 76) u127 127),Z864,Z864⟩,⟨(R u114 (R u98 Z1746 98) 114),Z5489,(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨(R u56 Z2830 56),Z6985,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4129 u84 84),Z7849,(R u7 Z305 7)⟩,⟨Z1103,Z5040,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5709,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7100,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z460,Z4463,Z460,Z460⟩,⟨(R u121 Z1280 121),(R Z5201 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2269 107),(R Z6743 u40 40),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3456,(R Z7243 u40 40),Z3456,Z3456⟩⟩,⟨⟨Z700,(R (R Z4776 u12 12) u76 76),Z700,Z700⟩,⟨(R Z1547 u90 90),(R Z5344 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2489,Z6889,Z2489,Z2489⟩,⟨Z3649,Z7437,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3990 u12 12) u76 76),(R Z7696 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z4924,Z943,Z943⟩,⟨(R Z1814 u100 100),(R Z5525 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2936 57),(R Z7022 u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4191 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),Z5821,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3319,(R Z7133 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z519 u43 43),Z4564,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1369,(R Z5234 u127 127),Z1369,Z1369⟩,⟨Z2330,Z6764,Z2330,Z2330⟩,⟨Z3512,(R Z7283 u40 40),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4799 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1585,(R Z5374 u90 90),Z1585,Z1585⟩,⟨(R u57 Z2522 57),Z6910,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3715,(R Z7474 u40 40),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4019 u12 12) u76 76),(R Z7739 u28 28),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z986,Z4955,Z986,Z986⟩,⟨(R u117 Z1903 117),Z5570,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7048 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z360 u40 40),(R Z4271 u90 90),(R Z360 u40 40),(R Z360 u40 40)⟩,⟨(R u71 Z1172 71),(R Z5105 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u98 Z2171 98),(R Z6383 u40 40),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3357,(R Z7165 u40 40),Z3357,Z3357⟩⟩,⟨⟨Z635,(R (R (R Z4735 u12 12) u76 76) u90 90),Z635,Z635⟩,⟨Z1393,(R Z5267 u127 127),Z1393,Z1393⟩,⟨(R u126 Z2391 126),Z6809,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,Z7314,Z3563,Z3563⟩⟩,⟨⟨Z773,(R (R Z4821 u12 12) u76 76),Z773,Z773⟩,⟨Z1635,Z5421,Z1635,Z1635⟩,⟨Z2657,Z6932,Z2657,Z2657⟩,⟨Z3764,(R Z7517 u40 40),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39372 ok39372)
