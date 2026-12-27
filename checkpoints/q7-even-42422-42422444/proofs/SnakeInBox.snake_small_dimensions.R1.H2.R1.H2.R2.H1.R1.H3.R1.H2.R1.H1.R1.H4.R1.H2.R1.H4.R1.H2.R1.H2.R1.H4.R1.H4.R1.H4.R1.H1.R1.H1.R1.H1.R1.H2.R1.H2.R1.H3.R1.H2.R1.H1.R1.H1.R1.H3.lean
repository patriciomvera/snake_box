import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36486 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8264916047727113371672) (lf 1044949474571059248) (lf 90117)) (node (lf 1351104630041640972) (lf 1035940071326974004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 1103478674856214536) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105589) (lf 5460866824533992112136) (lf 2105589) (lf 2105589))) (node (node (lf 81000834017446539126980612) (lf 10201415704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578662) (lf 9150566945342316298294) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254830104774) (lf 137998775877654) (lf 135254830104774) (lf 135254830104774)) (node (lf 3326241) (lf 6272559594774731063308) (lf 3326241) (lf 3326241))) (node (node (lf 48929945346069) (lf 1008918473160097832) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389105) (lf 112163071557696) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 1130507971080994852) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 882787994900365334) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 9150485875051465343020) (lf 15235063971) (lf 15235063971)) (node (lf 13490512067) (lf 13691076684) (lf 13490512067) (lf 13490512067)) (node (lf 1957999) (lf 138001998348358) (lf 1957999) (lf 1957999)) (node (lf 1026904284635267079) (lf 7231916400593078714404) (lf 1026904284635267079) (lf 1026904284635267079)))) (node (node (node (lf 1597587) (lf 7527091320773662916632) (lf 130857454469230) (lf 1597587)) (node (lf 8707709976289488486564) (lf 1026943867054456884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 1130525561388253192) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 738665108095631368) (lf 3252619) (lf 3252619))) (node (node (lf 2214731785) (lf 100059182432296) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 7822284280641524072506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987481672) (lf 134705744887830) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3244331) (lf 8781343810401557757964) (lf 3244331) (lf 3244331))) (node (node (lf 101165338624136) (lf 1035951066443415592) (lf 101165338624136) (lf 101165338624136)) (node (lf 13356277955) (lf 125357211287616) (lf 13356277955) (lf 13356277955)) (node (lf 130307497681093) (lf 1103489671985922086) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277145) (lf 8781442895090918227990) (lf 3277145) (lf 3277145))) (node (node (lf 55528894341157) (lf 8486484153190006341676) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101460473106039095364) (lf 125358553464916) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 679987) (lf 1130525565012131902) (lf 679987) (lf 679987)) (node (lf 11543085067) (lf 1071946878650351652) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 11074084997) (lf 8412580072309605793816) (lf 1071971067906162768) (lf 11074084997)) (node (lf 1450033) (lf 837769593363054646) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 1130507969470382092) (lf 5704933443) (lf 5704933443)) (node (lf 3178765) (lf 765686709349597192) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 981884780365135912) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 8265096210403906191418) (lf 105015911276699) (lf 105015911276699)) (node (lf 745549) (lf 134705744920602) (lf 745549) (lf 745549)) (node (lf 3424565) (lf 1044931879968833548) (lf 3424565) (lf 3424565))) (node (node (lf 12617728140) (lf 954857684640104492) (lf 12617728140) (lf 12617728140)) (node (lf 55531042021381) (lf 1008916274808094792) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643271) (lf 138001058709546) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457383) (lf 7231862351899992031258) (lf 3457383) (lf 3457383))) (node (node (lf 10847144912192706764806) (lf 864791188308672564) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1044949476249747592) (lf 136354072559706) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1728691) (lf 1130514570432561222) (lf 1728691) (lf 1728691)) (node (lf 12885426187) (lf 999900283486847014) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 79791760533807327459983364) (lf 8043735262827291246616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550856883) (lf 8265060179407863906358) (lf 12550856883) (lf 12550856883)) (node (lf 5973385285) (lf 1130500273425743892) (lf 5973385285) (lf 5973385285)) (node (lf 3162391) (lf 7453367386077380771848) (lf 3162391) (lf 3162391))) (node (node (lf 954846693886673028) (lf 954868679756480552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356211743) (lf 126456320278586) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288977) (lf 138002265882656) (lf 6510288977) (lf 6510288977)) (node (lf 3440961) (lf 7453178241490100633620) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293649) (lf 8264979109117012951084) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747289221) (lf 8265123241897275113548) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835899593) (lf 1103490772168654896) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375481) (lf 104465953177632) (lf 3375481) (lf 3375481))) (node (node (lf 10994520700901422022666) (lf 954868679756480564) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14631395522) (lf 16643981418) (lf 14631395522) (lf 14631395522)) (node (lf 206716307161176) (lf 1130534361910591562) (lf 206716307161176) (lf 206716307161176)) (node (lf 14630469643) (lf 1071950177185234986) (lf 14630469643) (lf 14630469643))))) (node (node (node (node (lf 155655) (lf 9150359763266782461976) (lf 104465953390654) (lf 155655)) (node (lf 130304007577771) (lf 981901273039798324) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697804) (lf 1103486371437723656) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007229) (lf 5534689829625983565832) (lf 2007229) (lf 2007229))) (node (node (lf 13758734477) (lf 837764092583575592) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957927) (lf 1008906379203444790) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830006422) (lf 1130494776001740822) (lf 135254830006422) (lf 135254830006422)) (node (lf 3162407) (lf 7231790286609372577804) (lf 3162407) (lf 3162407))) (node (node (lf 18143619751945) (lf 981901273039798312) (lf 18143619751945) (lf 18143619751945)) (node (lf 141300197695665) (lf 8486457142587358347328) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 1103496268921569316) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 1071939182068498454) (lf 3244363) (lf 3244363))) (node (node (lf 15235113123) (lf 918828889097732140) (lf 15235113123) (lf 15235113123)) (node (lf 126457260597442) (lf 8486484175180238897236) (lf 126457260597442) (lf 126457260597442)) (node (lf 61030076833871) (lf 138003608961118) (lf 61030076833871) (lf 61030076833871)) (node (lf 105557411561483) (lf 792723700276658212) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 872488965) (lf 819738702179123224) (lf 1071984267414585406) (lf 872488965)) (node (lf 8707709976289488437388) (lf 1035953265466703924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 1130534357481406472) (lf 5436448841) (lf 5436448841)) (node (lf 3350935) (lf 74772696530952) (lf 3350935) (lf 3350935))) (node (node (lf 5436088337) (lf 112155286732840) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184537) (lf 7527172404258653405242) (lf 136902151184537) (lf 136902151184537)) (node (lf 6107586635) (lf 1130493676758532122) (lf 6107586635) (lf 6107586635)) (node (lf 3375405) (lf 127552744325132) (lf 3375405) (lf 3375405))) (node (node (lf 10404368998033136959498) (lf 1035953265466703912) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 136352327729216) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1103492970520854566) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277151) (lf 7231979443291280621590) (lf 3277151) (lf 3277151))) (node (node (lf 125905692565637) (lf 8412724198492798189612) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 136353669906516) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007267) (lf 1103490773510832196) (lf 2007267) (lf 2007267)) (node (lf 425995) (lf 7010555472807673069606) (lf 425995) (lf 425995)))) (node (node (node (lf 13221601413) (lf 7822320290746845429784) (lf 130857453863000) (lf 13221601413)) (node (lf 35737416572945) (lf 7822284278442500816950) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698586323) (lf 1103496267310956556) (lf 14698586323) (lf 14698586323)) (node (lf 3293453) (lf 7305703361494888349704) (lf 3293453) (lf 3293453))) (node (node (lf 7748434236364146507923) (lf 12214255656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 9150539925943575281722) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 134701314785312) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 7453340366678639755276) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 1035922479140732972) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342723) (lf 125357748158536) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805324288199) (lf 1130514568553513002) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457387) (lf 747687700647411744) (lf 3457387) (lf 3457387))) (node (node (lf 15503646887) (lf 1008906378532012084) (lf 15503646887) (lf 15503646887)) (node (lf 58829979639883) (lf 125359358771296) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007253) (lf 138001997561926) (lf 2007253) (lf 2007253)) (node (lf 13422362631) (lf 936839987864404006) (lf 13422362631) (lf 13422362631)))) (node (node (node (lf 10201669764) (lf 954846691000483864) (lf 10201669764) (lf 10201669764)) (node (lf 12550824083) (lf 112162400469046) (lf 12550824083) (lf 12550824083)) (node (lf 12544182333624451366932) (lf 1103489670777962516) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293463) (lf 909801897425715208) (lf 3293463) (lf 3293463))) (node (node (lf 10256524826167014998022) (lf 1035933474257109032) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1432179320012849182) (lf 7822320312737077985344) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 141302345490641) (lf 16845045792) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178821) (lf 828753600833699860) (lf 3178821) (lf 3178821))) (node (node (lf 10625756967207516225552) (lf 7379562415175108132908) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7822338331541218279556) (lf 9150566957436944203852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020816129425608) (lf 1130517867491098672) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473785) (lf 127557308121120) (lf 3473785) (lf 3473785))) (node (node (lf 11611234467) (lf 12885426228) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 1130484879457419272) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303956300009) (lf 138004280246352) (lf 141303956300009) (lf 141303956300009)) (node (lf 868363) (lf 101166881636400) (lf 868363) (lf 868363))))) (node (node (node (node (lf 286739) (lf 918817891967991832) (lf 127556637884486) (lf 286739)) (node (lf 103915728511141) (lf 116555346772020) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 1103490769484300296) (lf 5436465223) (lf 5436465223)) (node (lf 17249018049) (lf 675614713043927048) (lf 17249018049) (lf 17249018049))) (node (node (lf 647185) (lf 954857684640038952) (lf 647185) (lf 647185)) (node (lf 135802505339063) (lf 1026920777712959542) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332377) (lf 1103486372377247766) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309863) (lf 666609716570521612) (lf 3309863) (lf 3309863))) (node (node (lf 84122774184073) (lf 116555346772008) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151792) (lf 8265123235300205346880) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 195719848542276) (lf 1130534359360454692) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244369) (lf 828753600967917590) (lf 3244369) (lf 3244369))) (node (node (lf 55528894275619) (lf 8265096202707324796972) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 8412724220483030745172) (lf 40136939708425) (lf 40136939708425)) (node (lf 24696963152) (lf 138004682702958) (lf 24696963152) (lf 24696963152)) (node (lf 7113867275) (lf 127555698196516) (lf 7113867275) (lf 7113867275)))) (node (node (node (lf 1409392645) (lf 8043618169236979400728) (lf 1044949476047454278) (lf 1409392645)) (node (lf 1958065) (lf 15435874356) (lf 1958065) (lf 1958065)) (node (lf 101553310987325458780586000) (lf 1130488178260787212) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3547567) (lf 738665111585325064) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 125351036878888) (lf 1812111379) (lf 1812111379)) (node (lf 136351858475160) (lf 8486403096093294919738) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245066907) (lf 138001058578458) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522861) (lf 828753600296828940) (lf 3522861) (lf 3522861))) (node (node (lf 14698111123) (lf 15435874344) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 112163608428616) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 134701315194918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375461) (lf 1044939577221431318) (lf 3375461) (lf 3375461))) (node (node (lf 125355399856260) (lf 8486529189186280128556) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147913) (lf 123159932829786) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023651) (lf 1130517868833275972) (lf 2023651) (lf 2023651)) (node (lf 12214255627) (lf 792724799788285990) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 73735) (lf 9150485864056349065240) (lf 73735) (lf 73735)) (node (lf 11215908654132547092496) (lf 864791191127326774) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728707) (lf 1130534357749841932) (lf 1728707) (lf 1728707)) (node (lf 3244303) (lf 8781442887394336833544) (lf 3244303) (lf 3244303))) (node (node (lf 10182981044251920580612) (lf 981886979388424232) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685107373) (lf 981886980462428218) (lf 12685107373) (lf 12685107373)) (node (lf 1576312102422429726) (lf 138000520839200) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3440955) (lf 1044942875085275148) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 7527091331768779194412) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 136352864600136) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 134705745051690) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408241) (lf 127554354970656) (lf 3408241) (lf 3408241))) (node (node (lf 26940786663433) (lf 864793387331960884) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 15033253984) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7986798647) (lf 1130534361642156102) (lf 7986798647) (lf 7986798647)) (node (lf 112157300195339) (lf 1071984265803972646) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 13423018121) (lf 981868288764755992) (lf 13423018121) (lf 13423018121)) (node (lf 1387137825643986964) (lf 8486457137089800208438) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098995421161226388) (lf 1103496267847827476) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244315) (lf 127552476348424) (lf 3244315) (lf 3244315))) (node (node (lf 100615582834835) (lf 918844280247222312) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325111) (lf 900825485704495168) (lf 12819325111) (lf 12819325111)) (node (lf 140752589668560) (lf 16846225440) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342661) (lf 7674638249566820237332) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 8412580083304722071596) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 1008918473831350348) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076604459) (lf 134705745100848) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 6494001601647080685604) (lf 3219847) (lf 3219847))) (node (node (lf 102266125508770) (lf 1008916274136809524) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436448781) (lf 1130488177992351752) (lf 5436448781) (lf 5436448781)) (node (lf 1153058410315284664) (lf 16443572312) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 837753097467265048) (lf 7231979457584931782704) (lf 837753097467265048) (lf 837753097467265048))))) (node (node (node (node (lf 1204357) (lf 1026904284635496472) (lf 114361558040656) (lf 1204357)) (node (lf 130304007577741) (lf 1026940568519524404) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 1103496267042521096) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 828744803935240200) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 1035922479140667432) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 12214681654) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 1103496267982045206) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457321) (lf 6125012663782550487052) (lf 3457321) (lf 3457321))) (node (node (lf 828746454143238280) (lf 119853881704488) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4765294659) (lf 9150593972437638709312) (lf 4765294659) (lf 4765294659)) (node (lf 195719848296484) (lf 134702523793446) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490133) (lf 7305703369191469744150) (lf 3490133) (lf 3490133))) (node (node (lf 29139809902597) (lf 9150539918246993887276) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933703852101) (lf 123159530176596) (lf 48933703852101) (lf 48933703852101)) (node (lf 974947) (lf 1130514569895690302) (lf 974947) (lf 974947)) (node (lf 954857684640038923) (lf 1044942876695887908) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 4630683653) (lf 7379562404179991855128) (lf 127556905533514) (lf 4630683653)) (node (lf 1564839) (lf 7822257256844736544822) (lf 1564839) (lf 1564839)) (node (lf 14027423944) (lf 1130494775330652172) (lf 14027423944) (lf 14027423944)) (node (lf 3227913) (lf 747672310840082440) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 837769590141796392) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 8265060181606887161914) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868826) (lf 1130514567479771162) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260721) (lf 1044928581433901068) (lf 3260721) (lf 3260721))) (node (node (lf 12684845205) (lf 819749693805723692) (lf 12684845205) (lf 12684845205)) (node (lf 46734412161093) (lf 116561655005256) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 1103512761730449446) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 127553415872534) (lf 3539301) (lf 3539301))) (node (node (lf 56628540153895) (lf 126455380754476) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035209) (lf 1035947768177016922) (lf 128107132035209) (lf 128107132035209)) (node (lf 2056403) (lf 134705745264708) (lf 2056403) (lf 2056403)) (node (lf 12482723851) (lf 891813892429758502) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 1122313) (lf 8412634115505134338072) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 900819988146356278) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1103473178103300116) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 101164197281800) (lf 3178773) (lf 3178773))) (node (node (lf 10268876933) (lf 102261695397928) (lf 10268876933) (lf 10268876933)) (node (lf 1548461) (lf 9150593969139103825978) (lf 1548461) (lf 1548461)) (node (lf 6510338081) (lf 134703328296992) (lf 6510338081) (lf 6510338081)) (node (lf 3309887) (lf 6493929535256949604372) (lf 3309887) (lf 3309887))) (node (node (lf 6375858207) (lf 819749697295401004) (lf 6375858207) (lf 6375858207)) (node (lf 125908377215173) (lf 8486457149184428113996) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 138001058758704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539313) (lf 909820588183601184) (lf 3539313) (lf 3539313))) (node (node (lf 1333091880732508168) (lf 1026922976333217844) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 119860459299010) (lf 15301689444) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023655) (lf 1130525565817438282) (lf 2023655) (lf 2023655)) (node (lf 1026937269984591883) (lf 7453367404769078444074) (lf 1026937269984591883) (lf 1026937269984591883)))) (node (node (node (lf 614411) (lf 123155503644696) (lf 614411) (lf 614411)) (node (lf 34638307680295) (lf 8265123229802647207990) (lf 34638307680295) (lf 34638307680295)) (node (lf 14161600663) (lf 1103512760522489876) (lf 14161600663) (lf 14161600663)) (node (lf 3211553) (lf 5682263784414951669772) (lf 3211553) (lf 3211553))) (node (node (lf 100065759912082) (lf 109958276907048) (lf 100065759912082) (lf 100065759912082)) (node (lf 175926223028272) (lf 8043699256020504772672) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 1103478676735262756) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 127553281654804) (lf 3260743) (lf 3260743))) (node (node (lf 87650737709102135901454371) (lf 105564659515436) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217785703672605851654) (lf 9150611993433217990732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676941) (lf 134702926594110) (lf 15906676941) (lf 15906676941)) (node (lf 83565568262155) (lf 828755800930730020) (lf 83565568262155) (lf 83565568262155))) (node (node (lf 24741897609229) (lf 954875276826345524) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 1130493675550572552) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056379) (lf 134705745477726) (lf 2056379) (lf 2056379)) (node (lf 774702702281457688) (lf 1044942877501194288) (lf 774702702281457688) (lf 774702702281457688)))))) (node (node (node (node (node (lf 155653) (lf 8412490000317058220056) (lf 127555160703024) (lf 155653)) (node (lf 1351106279510409228) (lf 112157300195380) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323533) (lf 1130500272620437512) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105581) (lf 6493884492663606050824) (lf 2105581) (lf 2105581))) (node (node (lf 11610988677) (lf 136349643374616) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 119858981978166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122059885166742) (lf 1103472078725873686) (lf 122059885166742) (lf 122059885166742)) (node (lf 3359011) (lf 6493920523659648335884) (lf 3359011) (lf 3359011))) (node (node (lf 18143619768329) (lf 1026932871938015272) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197744825) (lf 8043735284817523802176) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789635) (lf 1103489671851704356) (lf 15369789635) (lf 15369789635)) (node (lf 3490121) (lf 936831191234117654) (lf 3490121) (lf 3490121))) (node (node (lf 12013854883) (lf 109962706092076) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 136353133035596) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960551) (lf 134704134553680) (lf 7449960551) (lf 7449960551)) (node (lf 1026904284635267083) (lf 7305703376888051138596) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 1597603) (lf 7822239225953552613400) (lf 1044949475510583358) (lf 1597603)) (node (lf 8707655931444491223180) (lf 1035951066443415604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 134705744773128) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 747672307484590088) (lf 3260675) (lf 3260675))) (node (node (lf 3288473609) (lf 102258474123304) (lf 3288473609) (lf 3288473609)) (node (lf 106115288719513) (lf 8043645209526441345082) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210304249880) (lf 138004279771158) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260715) (lf 101164465258508) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 123152416636968) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 126456722931776) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1130511269750145062) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342681) (lf 855785094336987158) (lf 3342681) (lf 3342681))) (node (node (lf 88253503491431971867082756) (lf 981879283881033772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101460469257547055112) (lf 126458065109076) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1666396739890462770) (lf 134705745215550) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 125351036878855) (lf 1071984265669754916) (lf 125351036878855) (lf 125351036878855)))) (node (node (node (lf 13221568645) (lf 8486367048604578218008) (lf 1044957173300052048) (lf 13221568645)) (node (lf 35737416605737) (lf 9150422830154240180278) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933395) (lf 1103490769752735756) (lf 5704933395) (lf 5704933395)) (node (lf 3195149) (lf 828759097586614280) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 1008906378532012072) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 8412670162993851039802) (lf 102816351084699) (lf 102816351084699)) (node (lf 794709) (lf 138004279803930) (lf 794709) (lf 794709)) (node (lf 3473717) (lf 882806691430170636) (lf 3473717) (lf 3473717))) (node (node (lf 103364428988556) (lf 981879282806980652) (lf 103364428988556) (lf 103364428988556)) (node (lf 97926090784102505085681668) (lf 9150593976835685220424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643239) (lf 1130507971483648042) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359083) (lf 828753601236353050) (lf 3359083) (lf 3359083))) (node (node (lf 10847144912192639614982) (lf 918834384642424884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044949476249731208) (lf 8486529217773582450784) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224480056518695862450) (lf 1103496271203270726) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 918844280247222283) (lf 127555698212902) (lf 918844280247222283) (lf 918844280247222283)))) (node (node (node (lf 79791760605864921497911300) (lf 8265096191712208519192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388643) (lf 8412634131997808754742) (lf 12282388643) (lf 12282388643)) (node (lf 5973385237) (lf 134702523645972) (lf 5973385237) (lf 5973385237)) (node (lf 3211543) (lf 882780299661443080) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 981890277923356712) (lf 1237015) (lf 1237015)) (node (lf 11732417495893935570974) (lf 12483117114) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6510288929) (lf 134704133701664) (lf 6510288929) (lf 6510288929)) (node (lf 3473729) (lf 81369766297620) (lf 3473729) (lf 3473729))) (node (node (lf 10625612834976808763408) (lf 8412553061706957799468) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907840311429) (lf 8412697194487219961932) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117020816129425608) (lf 1130512369932877872) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408249) (lf 15570763808) (lf 3408249) (lf 3408249))) (node (node (lf 10994736873683535806474) (lf 1008911876090232884) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1679437) (lf 1103458883646619656) (lf 1679437) (lf 1679437)) (node (lf 25233924214) (lf 1103503968455868496) (lf 25233924214) (lf 25233924214)) (node (lf 15033171979) (lf 882806693846089776) (lf 15033171979) (lf 15033171979))))) (node (node (node (node (lf 155659) (lf 94568200896536) (lf 107764488273988) (lf 155659)) (node (lf 95119232770189) (lf 1008922871206674484) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 1130507969201946632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941693) (lf 666607513789169672) (lf 1941693) (lf 1941693))) (node (node (lf 112161729912964) (lf 864785690750451752) (lf 112161729912964) (lf 112161729912964)) (node (lf 101717107957911) (lf 9150593966940080570422) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568218308758) (lf 1130496975025029142) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211559) (lf 7305577262904345001996) (lf 3211559) (lf 3211559))) (node (node (lf 48930482233365) (lf 1008922871206674472) (lf 48930482233365) (lf 48930482233365)) (node (lf 869299194305118384) (lf 954868681233039424) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1035953273856082082) (lf 134701180977188) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293515) (lf 6493992586751244533782) (lf 3293515) (lf 3293515))) (node (node (lf 8338730055520019054755) (lf 9150503889449974857772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 981901274113589332) (lf 1646665) (lf 1646665)) (node (lf 1648378493627318350) (lf 16443572408) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 116553870016519) (lf 1044931881579446308) (lf 116553870016519) (lf 116553870016519)))) (node (node (node (lf 1409359877) (lf 100065759117336) (lf 936856480538820676) (lf 1409359877)) (node (lf 1450155) (lf 1117018059967332404) (lf 1450155) (lf 1450155)) (node (lf 6510223437) (lf 1103463281961631756) (lf 6510223437) (lf 6510223437)) (node (lf 3449251) (lf 127552475889672) (lf 3449251) (lf 3449251))) (node (node (lf 5436219409) (lf 116553870114856) (lf 5436219409) (lf 5436219409)) (node (lf 105565532897432) (lf 7822320309438543102010) (lf 105565532897432) (lf 105565532897432)) (node (lf 6107586587) (lf 1130494776270176282) (lf 6107586587) (lf 6107586587)) (node (lf 3391789) (lf 6493992581253686394892) (lf 3391789) (lf 3391789))) (node (node (lf 10404369013426501148682) (lf 125351439925288) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14161600707) (lf 7822338331533634011208) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 1130514568285077542) (lf 130307497435301) (lf 130307497435301)) (node (lf 3318163) (lf 7305766419586253045782) (lf 3318163) (lf 3318163))) (node (node (lf 94569074278532) (lf 1008900881645305900) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514274869385) (lf 8412724223781565628506) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007251) (lf 1130512371275055172) (lf 2007251) (lf 2007251)) (node (lf 837769590141796359) (lf 7231916401692590342182) (lf 837769590141796359) (lf 837769590141796359)))) (node (node (node (lf 11074183301) (lf 8265042148516679974936) (lf 11074183301) (lf 11074183301)) (node (lf 4362477609) (lf 8265006136212335362102) (lf 4362477609) (lf 4362477609)) (node (lf 14295916739) (lf 1130525561656688652) (lf 14295916739) (lf 14295916739)) (node (lf 3326221) (lf 7674638242969750470664) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 864793387331960872) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 116560715481146) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913153249393756454942) (lf 137999849668640) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522871) (lf 7305793435686459179020) (lf 3522871) (lf 3522871))) (node (node (lf 4228128799) (lf 1116987273641361452) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853827) (lf 126457259802696) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608413863) (lf 1130517867088445482) (lf 128108608413863) (lf 128108608413863)) (node (lf 3285391) (lf 792723697592205344) (lf 3285391) (lf 3285391))) (node (node (lf 126456052375714) (lf 1026920777309929524) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979607107) (lf 1035951066711900256) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 1130525565549002822) (lf 2023543) (lf 2023543)) (node (lf 13422362635) (lf 1044949473899970598) (lf 13422362635) (lf 13422362635)))) (node (node (node (lf 109961364447364) (lf 9150539907251877609496) (lf 109961364447364) (lf 109961364447364)) (node (lf 837769598262853778) (lf 8043735279319965663286) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 117112149942421) (lf 1103490770289606676) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326231) (lf 1044946173351772168) (lf 3326231) (lf 3326231))) (node (node (lf 10256632912558071889926) (lf 105560230330408) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115691405495) (lf 8043681241621995257920) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589668560) (lf 134705073340448) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195205) (lf 7453250299084138692628) (lf 3195205) (lf 3195205))) (node (node (lf 87046201075363972919787536) (lf 7822284272944942678060) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412634141899923931268) (lf 119860458373196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093896) (lf 134701986283568) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506553) (lf 15569977376) (lf 3506553) (lf 3506553))) (node (node (lf 12550774955) (lf 918844280247222324) (lf 12550774955) (lf 12550774955)) (node (lf 5167996941) (lf 1103464381204840456) (lf 5167996941) (lf 5167996941)) (node (lf 141303956185273) (lf 1103512764549021776) (lf 141303956185273) (lf 141303956185273)) (node (lf 16643981323) (lf 999900284157935664) (lf 16643981323) (lf 16643981323))))) (node (node (node (node (lf 548883) (lf 954846689523826712) (lf 1071965575314260038) (lf 548883)) (node (lf 97318390243469) (lf 1117009263874179124) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1130512367248523272) (lf 6376005711) (lf 6376005711)) (node (lf 17248821441) (lf 6051207670890045292552) (lf 17248821441) (lf 17248821441))) (node (node (lf 253963) (lf 981879282806915112) (lf 253963) (lf 253963)) (node (lf 101717107859607) (lf 125356540198966) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 1130507970141470742) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326247) (lf 8191020978444014092300) (lf 3326247) (lf 3326247))) (node (node (lf 101715094462613) (lf 1117009263874179112) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231119024) (lf 981890278997311552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 195719848542244) (lf 1130496976098770982) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342673) (lf 6494019608349008805910) (lf 3342673) (lf 3342673))) (node (node (lf 29140078370853) (lf 8412670155297269645356) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852103) (lf 8486511196778003169364) (lf 48933703852103) (lf 48933703852103)) (node (lf 24696963120) (lf 1130511271360757822) (lf 24696963120) (lf 24696963120)) (node (lf 327687) (lf 7305793448880598712356) (lf 327687) (lf 327687)))) (node (node (node (lf 2483134469) (lf 8264979098121896673304) (lf 127556637098054) (lf 2483134469)) (node (lf 1400999) (lf 868404) (lf 1400999) (lf 1400999)) (node (lf 123709085556937) (lf 137998104789004) (lf 123709085556937) (lf 123709085556937)) (node (lf 3383707) (lf 1044925282630533128) (lf 3383707) (lf 3383707))) (node (node (lf 5570207763) (lf 126450682724392) (lf 5570207763) (lf 5570207763)) (node (lf 1116998273120780440) (lf 109963645616186) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245001371) (lf 1130507970409906202) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178801) (lf 7453232280287582666764) (lf 3178801) (lf 3178801))) (node (node (lf 14698373275) (lf 136347495776296) (lf 14698373275) (lf 14698373275)) (node (lf 8338874188302428700867) (lf 8265096218100487585864) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 137999850078246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391845) (lf 8781505945485701529622) (lf 3391845) (lf 3391845))) (node (node (lf 1026915284114751620) (lf 1026915280154820652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1026940568922259546) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023635) (lf 134703328460868) (lf 2023635) (lf 2023635)) (node (lf 864793387331960839) (lf 1044931881713664038) (lf 864793387331960839) (lf 864793387331960839)))) (node (node (node (lf 188423) (lf 109961363914776) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 105565330604086) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 1103464382010146836) (lf 1728659) (lf 1728659)) (node (lf 3260687) (lf 855785093397463048) (lf 3260687) (lf 3260687))) (node (node (lf 10268876947) (lf 1008908577555300392) (lf 10268876947) (lf 10268876947)) (node (lf 1548475) (lf 119859250413626) (lf 1548475) (lf 1548475)) (node (lf 15101321435) (lf 16443179040) (lf 15101321435) (lf 15101321435)) (node (lf 3473723) (lf 909804096448970764) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 7822239236948668891180) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 8043735291414593568844) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394310) (lf 138004279935018) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441009) (lf 792724797103849504) (lf 3441009) (lf 3441009))) (node (node (lf 26940786647049) (lf 900822184887795764) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 136354475212896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 1103496271471706186) (lf 16712130791) (lf 16712130791)) (node (lf 13690830855) (lf 828759099868315690) (lf 13690830855) (lf 13690830855)))) (node (node (node (lf 106507) (lf 119856968712216) (lf 106507) (lf 106507)) (node (lf 1387137825643986964) (lf 954863183674900534) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 134154714382484) (lf 1130517865612050452) (lf 134154714382484) (lf 134154714382484)) (node (lf 3277083) (lf 1071931485487562760) (lf 3277083) (lf 3277083))) (node (node (lf 10268893331) (lf 954873077803057192) (lf 10268893331) (lf 10268893331)) (node (lf 105565935583414) (lf 9150485886046581620800) (lf 105565935583414) (lf 105565935583414)) (node (lf 17181712592) (lf 138004682096672) (lf 17181712592) (lf 17181712592)) (node (lf 3162439) (lf 792714904183635988) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 8486367059599694495788) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 9150593979034708475980) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 138004279984176) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 828753601907441700) (lf 3416479) (lf 3416479))) (node (node (lf 1417261) (lf 1035937872303685684) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 134699301470216) (lf 114912724082885) (lf 114912724082885)) (node (lf 1121531563521933496) (lf 16846225496) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 954846689523728408) (lf 7305766433879904206896) (lf 954846689523728408) (lf 954846689523728408))))) (node (node (node (node (lf 1335429) (lf 83569997676568) (lf 127557308973136) (lf 1335429)) (node (lf 103915460010125) (lf 119853881704500) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 1130517864806744072) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 7231799291609604079624) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 94565113888808) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 136351656640566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 1130517865746268182) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522857) (lf 6272586616372495335436) (lf 3522857) (lf 3522857))) (node (node (lf 84122707067016) (lf 1117012562409111592) (lf 84122707067016) (lf 84122707067016)) (node (lf 5033730115) (lf 123158187999296) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132963) (lf 138001058676774) (lf 130307766132963) (lf 130307766132963)) (node (lf 3539285) (lf 7674638250666331865110) (lf 3539285) (lf 3539285))) (node (node (lf 55528894308389) (lf 116559775957036) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 8486529211176512684116) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 1103496270666399806) (lf 974899) (lf 974899)) (node (lf 1026915279751708679) (lf 909817290588504100) (lf 1026915279751708679) (lf 1026915279751708679)))) (node (node (node (lf 4630814725) (lf 7822284261949826400280) (lf 1071984268219891786) (lf 4630814725)) (node (lf 1958055) (lf 8043618185729653817398) (lf 1958055) (lf 1958055)) (node (lf 15034097868) (lf 1130496974353940492) (lf 15034097868) (lf 15034097868)) (node (lf 3260681) (lf 1044926382142177288) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 864791188308672552) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629418) (lf 8412634134196832010298) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1126020317460381850) (lf 1130517866014703642) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309873) (lf 828759097855049740) (lf 3309873) (lf 3309873))) (node (node (lf 12684796045) (lf 864785690750517292) (lf 12684796045) (lf 12684796045)) (node (lf 55530505183301) (lf 981894677043822664) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219142) (lf 1130534359494672422) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359079) (lf 1071984264730230806) (lf 3359079) (lf 3359079))) (node (node (lf 10846928731713944436742) (lf 1116987273641803820) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 936859236700815496) (lf 126458467762266) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056371) (lf 138004280148036) (lf 2056371) (lf 2056371)) (node (lf 918839882200645643) (lf 909828290939273254) (lf 918839882200645643) (lf 918839882200645643)))) (node (node (node (lf 40134926016521) (lf 8486421091800106762264) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959857203) (lf 9150485880549023481910) (lf 3959857203) (lf 3959857203)) (node (lf 5704933445) (lf 1130494775867523092) (lf 5704933445) (lf 5704933445)) (node (lf 3195157) (lf 127555697967112) (lf 3195157) (lf 3195157))) (node (node (lf 14295441557) (lf 12482723880) (lf 14295441557) (lf 14295441557)) (node (lf 1564735) (lf 123157785346106) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 138001863180320) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 7010438369321756573716) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749209) (lf 100067101294636) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111478853765) (lf 954875278302806092) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835916005) (lf 1130507971886301232) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359091) (lf 101166881308704) (lf 3359091) (lf 3359091))) (node (node (lf 1333091880732491784) (lf 1035930175722176564) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13691871426) (lf 136354743648356) (lf 13691871426) (lf 13691871426)) (node (lf 16577781943) (lf 134705745313866) (lf 16577781943) (lf 16577781943)) (node (lf 116555346771979) (lf 909820589123387434) (lf 116555346771979) (lf 116555346771979)))) (node (node (node (lf 1155085) (lf 125354526933016) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 8412697182392592056374) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716423) (lf 1130534358286712852) (lf 16577716423) (lf 16577716423)) (node (lf 3244321) (lf 666609712812425228) (lf 3244321) (lf 3244321))) (node (node (lf 1253401) (lf 13422362664) (lf 1253401) (lf 1253401)) (node (lf 175926223028256) (lf 8265060184905422045248) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806339) (lf 1130500274499485732) (lf 6778806339) (lf 6778806339)) (node (lf 3293511) (lf 1071938082557329428) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 7822320301741961707564) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 125358016593996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676909) (lf 138001461477438) (lf 15906676909) (lf 15906676909)) (node (lf 774702701744422923) (lf 765702102512386084) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 26941055082509) (lf 981896874993221684) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1103473177297993736) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105595) (lf 1130534363252768862) (lf 2105595) (lf 2105595)) (node (lf 7379472332187444281368) (lf 8781541988576371720240) (lf 7379472332187444281368) (lf 7379472332187444281368)))))) (node (node (node (node (node (lf 286725) (lf 8486276976612030644248) (lf 1071953475720118320) (lf 286725)) (node (lf 97318390292645) (lf 1117004865827602484) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 134702523547656) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105533) (lf 7453115184498247565320) (lf 2105533) (lf 2105533))) (node (node (lf 13758472325) (lf 94561490010152) (lf 13758472325) (lf 13758472325)) (node (lf 11437512780695877238806) (lf 8412724203990356328502) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254830104726) (lf 1130493676490096662) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195173) (lf 828743704692031500) (lf 3195173) (lf 3195173))) (node (node (lf 48930482233367) (lf 1117004865827602472) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197744817) (lf 8265096213702441074752) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 1103490771363348516) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 82469277925398) (lf 3162443) (lf 3162443))) (node (node (lf 15235080355) (lf 7822338316140471222316) (lf 15235080355) (lf 15235080355)) (node (lf 15503794375) (lf 8265123246295321624660) (lf 15503794375) (lf 15503794375)) (node (lf 7449960527) (lf 138002669437008) (lf 7449960527) (lf 7449960527)) (node (lf 10200743947) (lf 7453277329477995986980) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 106663500726404) (lf 8043600154838469885976) (lf 127556100227134) (lf 106663500726404)) (node (lf 8707709976289488486540) (lf 1117015860944044084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465225) (lf 138004279656456) (lf 5436465225) (lf 5436465225)) (node (lf 3293443) (lf 792708304429383688) (lf 3293443) (lf 3293443))) (node (node (lf 5435957257) (lf 105557411659816) (lf 5435957257) (lf 5435957257)) (node (lf 136902151184567) (lf 864793390150582330) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 1130534358420930582) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 882782497342226444) (lf 3309867) (lf 3309867))) (node (node (lf 50031738740763) (lf 1117015860944044072) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 1116998268758081600) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 1103490771497566246) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162463) (lf 936849887629803542) (lf 3162463) (lf 3162463))) (node (node (lf 88255274378863047984037892) (lf 9150566939844758159404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101460473106039078920) (lf 1117009263874359380) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023669) (lf 138004280098878) (lf 2023669) (lf 2023669)) (node (lf 125351036878859) (lf 828755801064947750) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 1071984268622544976) (lf 10000375941)) (node (lf 3288703017) (lf 102266795671606) (lf 3288703017) (lf 3288703017)) (node (lf 12470404363979179180050) (lf 1130512367516958732) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3244301) (lf 7010555456314998652936) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 1026920777309929512) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 8486457139288823463994) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794701) (lf 1130534358689366042) (lf 794701) (lf 794701)) (node (lf 3522869) (lf 101164465717260) (lf 3522869) (lf 3522869))) (node (node (lf 12617678988) (lf 1008900880973856812) (lf 12617678988) (lf 12617678988)) (node (lf 97926681079912863791333380) (lf 123158724870216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 1130511270018580522) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391851) (lf 7453250302382673575962) (lf 3391851) (lf 3391851))) (node (node (lf 15503515811) (lf 954863182198259764) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1026943867457142880) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 1130517868967493702) (lf 2040053) (lf 2040053)) (node (lf 954873077803057159) (lf 1071957877524906022) (lf 954873077803057159) (lf 954873077803057159)))) (node (node (node (lf 79791760605869320014209030) (lf 8412670144302153367576) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12282388627) (lf 8486421108292781178934) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 138001058529300) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227927) (lf 1044942874816839688) (lf 3227927) (lf 3227927))) (node (node (lf 30238650343447) (lf 1008911876090232872) (lf 30238650343447) (lf 30238650343447)) (node (lf 1432179870104240158) (lf 136351925076026) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 6510223393) (lf 138002668584992) (lf 6510223393) (lf 6510223393)) (node (lf 3522881) (lf 6493992585651732906004) (lf 3522881) (lf 3522881))) (node (node (lf 10625756950164884619280) (lf 837764095804915756) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377182341) (lf 8486484170782192386124) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355080093924) (lf 1130514568956166192) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424633) (lf 107758045659168) (lf 3424633) (lf 3424633))) (node (node (lf 10994736881380184383498) (lf 1026926274868150324) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 44535388921925) (lf 1130480481410842632) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716307161176) (lf 1130525566220091472) (lf 206716307161176) (lf 206716307161176)) (node (lf 15301640203) (lf 891813893100847152) (lf 15301640203) (lf 15301640203))))) (node (node (node (node (lf 286731) (lf 864774695634239512) (lf 936857586492899398) (lf 286731)) (node (lf 130303739125925) (lf 1026937269984591924) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027648652) (lf 1103489669972656136) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153058959936815292) (lf 6493920521460625080328) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 139275) (lf 900814488306286632) (lf 139275) (lf 139275)) (node (lf 105015777091751) (lf 123157516910646) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 1103478675795738646) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227943) (lf 7453151215494289850380) (lf 3227943) (lf 3227943))) (node (node (lf 48929945329673) (lf 1026937269984591912) (lf 48929945329673) (lf 48929945329673)) (node (lf 9445602264933595545776) (lf 9150539929242110165056) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 134705745002532) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 738672808166719510) (lf 3342667) (lf 3342667))) (node (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 9150566961834990714964) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958118) (lf 16846225592) (lf 1958118) (lf 1958118)) (node (lf 116553870016523) (lf 855785095276511268) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 2483101701) (lf 7527109335172172431384) (lf 127556502880324) (lf 2483101701)) (node (lf 1450151) (lf 15301640244) (lf 1450151) (lf 1450151)) (node (lf 6510223433) (lf 1130484879725854732) (lf 6510223433) (lf 6510223433)) (node (lf 3482023) (lf 6493992579054663139336) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 119852807651368) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 8043681238323460374586) (lf 136352328261814) (lf 136352328261814)) (node (lf 6107521051) (lf 1130496975293464602) (lf 6107521051) (lf 6107521051)) (node (lf 3440941) (lf 7453223273088327909388) (lf 3440941) (lf 3440941))) (node (node (lf 85232590957989897410068490) (lf 1117018059967332392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 8265060189303468556360) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229124) (lf 1103496269055787046) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342687) (lf 7674701301061115166742) (lf 3342687) (lf 3342687))) (node (node (lf 125355869642914) (lf 9150593961442522431532) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035271) (lf 1008926170412744794) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007219) (lf 1130514570298343492) (lf 2007219) (lf 2007219)) (node (lf 1008906378532012039) (lf 7305703377987562766374) (lf 1008906378532012039) (lf 1008906378532012039)))) (node (node (node (lf 13221666949) (lf 8412616101106624823320) (lf 13221666949) (lf 13221666949)) (node (lf 3288670225) (lf 8412580088802280210486) (lf 3288670225) (lf 3288670225)) (node (lf 14295916691) (lf 134705744805900) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 792708307113869320) (lf 3162383) (lf 3162383))) (node (node (lf 46732801155093) (lf 918836583665713192) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 8265123232001670463546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913153249393756454942) (lf 138000118136864) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359035) (lf 7453367388276404027404) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 11543150636) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 1117002666804592712) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 138000118513706) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309935) (lf 882795691481792544) (lf 3309935) (lf 3309935))) (node (node (lf 26940786663461) (lf 100062672109620) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 126458870415456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 134705745281094) (lf 8121147495) (lf 8121147495)) (node (lf 954875276826345483) (lf 127554489614374) (lf 954875276826345483) (lf 954875276826345483)))) (node (node (node (lf 13422895236) (lf 116558433779736) (lf 13422895236) (lf 13422895236)) (node (lf 169328347856932) (lf 8265096208204882935862) (lf 169328347856932) (lf 169328347856932)) (node (lf 134154714497220) (lf 1130512368053829652) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162395) (lf 936823495189987336) (lf 3162395) (lf 3162395))) (node (node (lf 10256632915856673923078) (lf 1116998268757737512) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953575611) (lf 8265042170506912530496) (lf 12953575611) (lf 12953575611)) (node (lf 15101313232) (lf 138003608223776) (lf 15101313232) (lf 15101313232)) (node (lf 3227973) (lf 7231916391796985692180) (lf 3227973) (lf 3227973))) (node (node (lf 10625756967207516176400) (lf 8043645201829859950636) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 8412670170696942895236) (lf 8412724216084984234060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355080077512) (lf 138000521166896) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539321) (lf 127558247759904) (lf 3539321) (lf 3539321))) (node (node (lf 102815948431523) (lf 954873077803057204) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436448837) (lf 1130485978969063432) (lf 5436448837) (lf 5436448837)) (node (lf 1153058410315284712) (lf 1130534362313244752) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 774702701744554008) (lf 127555698294832) (lf 774702701744554008) (lf 774702701744554008))))) (node (node (node (node (lf 548899) (lf 981868287690702872) (lf 127556906319946) (lf 548899)) (node (lf 130304007577765) (lf 14227767348) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 1103492968507588616) (lf 7449747535) (lf 7449747535)) (node (lf 141303889002688) (lf 6124994647185017716744) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 647199) (lf 1008900880973791272) (lf 647199) (lf 647199)) (node (lf 105015642841255) (lf 1035927976967716918) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972287513) (lf 1130512368188047382) (lf 48933972287513) (lf 48933972287513)) (node (lf 3408169) (lf 1044916486805815308) (lf 3408169) (lf 3408169))) (node (node (lf 101715094462601) (lf 14227767336) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620096901296) (lf 119859653066816) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1603336999258325028) (lf 1103478676869480486) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277139) (lf 7010555464011580047382) (lf 3277139) (lf 3277139))) (node (node (lf 24741763391493) (lf 8486457131592242069548) (lf 24741763391493) (lf 24741763391493)) (node (lf 44535120453641) (lf 1008922871877861460) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317522141232) (lf 1103490773108179006) (lf 202317522141232) (lf 202317522141232)) (node (lf 327691) (lf 7453367401470543560740) (lf 327691) (lf 327691)))) (node (node (node (lf 4630618117) (lf 8412553050711841521688) (lf 1071965570348023878) (lf 4630618117)) (node (lf 1564843) (lf 16643981364) (lf 1564843) (lf 1564843)) (node (lf 123159329734856) (lf 1103472078054785036) (lf 123159329734856) (lf 123159329734856)) (node (lf 3178761) (lf 6494001586253917896712) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 136347495333928) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261784) (lf 7822338323837052616762) (lf 136352328261784) (lf 136352328261784)) (node (lf 120410684874907) (lf 1130511268944838682) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211569) (lf 828755799320117260) (lf 3211569) (lf 3211569))) (node (node (lf 119859250946194) (lf 868392) (lf 119859250946194) (lf 119859250946194)) (node (lf 1613893) (lf 954873079279550536) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1130525563401519142) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424613) (lf 1044942875756363798) (lf 3424613) (lf 3424613))) (node (node (lf 125355869642884) (lf 9150611975841031946284) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455598217) (lf 9150612001129799385178) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023603) (lf 138001863344196) (lf 2023603) (lf 2023603)) (node (lf 864793387331960843) (lf 855785095410728998) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 319495) (lf 7822338305145354944536) (lf 319495) (lf 319495)) (node (lf 12886352044) (lf 7822320307239519846454) (lf 12886352044) (lf 12886352044)) (node (lf 14698569923) (lf 1130488178797658132) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 891813890416492552) (lf 3293455) (lf 3293455))) (node (node (lf 117108257235091) (lf 1026922976333217832) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559213) (lf 8412724206189379584058) (lf 12953559213) (lf 12953559213)) (node (lf 15034212570) (lf 16845832224) (lf 15034212570) (lf 15034212570)) (node (lf 3244351) (lf 127552744783884) (lf 3244351) (lf 3244351))) (node (node (lf 4228112407) (lf 8264961094718503436332) (lf 4228112407) (lf 4228112407)) (node (lf 117111747322053) (lf 8265096220299510841420) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394278) (lf 1130534359763107882) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457393) (lf 101166210138144) (lf 3457393) (lf 3457393))) (node (node (lf 1333091880732508196) (lf 954865381221548084) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410282221763) (lf 1035953265735155812) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040055) (lf 1130517869235929162) (lf 2040055) (lf 2040055)) (node (lf 13690830859) (lf 1044931881982099498) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 221195) (lf 8412724187497681911832) (lf 221195) (lf 221195)) (node (lf 169328347742228) (lf 9150539923744552026166) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967005383) (lf 134705744871444) (lf 14967005383) (lf 14967005383)) (node (lf 3293467) (lf 1071984263790706696) (lf 3293467) (lf 3293467))) (node (node (lf 12282175639) (lf 1008916274136809512) (lf 12282175639) (lf 12282175639)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1103473179177041956) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 1044931880505704468) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 864785693569187884) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 123158993305676) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545429098538) (lf 1103512762401538096) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 747687704002871332) (lf 3383707) (lf 3383707))) (node (node (lf 26941055131685) (lf 1117002666804314164) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 137997836353544) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153058410180968632) (lf 134706147213400) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 1026904284635398168) (lf 855780692129726512) (lf 1026904284635398168) (lf 1026904284635398168))))) (node (node (node (node (lf 1597573) (lf 10200973336) (lf 15570763864) (lf 1597573)) (node (lf 130303739076749) (lf 1117012562409111604) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 134699301928968) (lf 6375989319) (lf 6375989319)) (node (lf 3219847) (lf 675614716802023432) (lf 3219847) (lf 3219847))) (node (node (lf 3288473613) (lf 1116987273641295912) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 7379562422871689527354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 137998776336406) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162411) (lf 7305604284502109274124) (lf 3162411) (lf 3162411))) (node (node (lf 101165338640532) (lf 14630469672) (lf 101165338640532) (lf 101165338640532)) (node (lf 5570601027) (lf 8486529200181396406336) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425541) (lf 1103486373450989606) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178841) (lf 792716003695263766) (lf 3178841) (lf 3178841))) (node (node (lf 55528088969221) (lf 8265123224305089069100) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166948361) (lf 1026937270387376212) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 1130517868430622782) (lf 811091) (lf 811091)) (node (lf 1026915279751708683) (lf 1044946175230820388) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 9463472261) (lf 8043645190834743672856) (lf 999913472794493008) (lf 9463472261)) (node (lf 1958079) (lf 8264979114614571089974) (lf 1958079) (lf 1958079)) (node (lf 15034097864) (lf 1103478675124649996) (lf 15034097864) (lf 15034097864)) (node (lf 3293449) (lf 8781397851398063046664) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 918834384642424872) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629402) (lf 918836585679126586) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794715) (lf 137999044771866) (lf 794715) (lf 794715)) (node (lf 3375413) (lf 7010555458514021908492) (lf 3375413) (lf 3375413))) (node (node (lf 10335977612) (lf 900814488306352172) (lf 10335977612) (lf 10335977612)) (node (lf 55531042054213) (lf 119860189937736) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 1103478677137915946) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408231) (lf 909811792090497050) (lf 3408231) (lf 3408231))) (node (node (lf 10847144904496058220550) (lf 11543593004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560226109437932765320) (lf 1117012562409242714) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1859795) (lf 1103512763743715396) (lf 1859795) (lf 1859795)) (node (lf 981890277923356679) (lf 936849888703545382) (lf 981890277923356679) (lf 981890277923356679)))) (node (node (node (lf 40134926082057) (lf 9150503878454858579992) (lf 40134926082057) (lf 40134926082057)) (node (lf 3557187603) (lf 109963377180726) (lf 3557187603) (lf 3557187603)) (node (lf 5704933397) (lf 1130496974890811412) (lf 5704933397) (lf 5704933397)) (node (lf 3227925) (lf 1071957875511640072) (lf 3227925) (lf 3227925))) (node (node (lf 117108257235077) (lf 900825483422728232) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244535) (lf 125356808634426) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 134703462531104) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375425) (lf 675621313871790100) (lf 3375425) (lf 3375425))) (node (node (lf 35736342700049) (lf 7822257251347178405932) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907571875973) (lf 9150539935839179931724) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608659657) (lf 1103489672657010736) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391859) (lf 882802288551657504) (lf 3391859) (lf 3391859))) (node (node (lf 1400875) (lf 12482723892) (lf 1400875) (lf 1400875)) (node (lf 14631403723) (lf 15435907174) (lf 14631403723) (lf 14631403723)) (node (lf 2023607) (lf 138004280197194) (lf 2023607) (lf 2023607)) (node (lf 14227767307) (lf 1044949474168406058) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 9887652990688889487364) (lf 126454038577176) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 65425170161703) (lf 8486484158687564480566) (lf 65425170161703) (lf 65425170161703)) (node (lf 14966907031) (lf 1130488178931875862) (lf 14966907031) (lf 14966907031)) (node (lf 3277089) (lf 6051198665889813790732) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768341) (lf 954875276826345512) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 8486421113790339317824) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806307) (lf 134702523777060) (lf 6778806307) (lf 6778806307)) (node (lf 3342663) (lf 738672804677025814) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 8043681230626878980140) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347334) (lf 126457528238156) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906480301) (lf 134703329247300) (lf 15906480301) (lf 15906480301)) (node (lf 837753097467133963) (lf 1044928583044513828) (lf 837753097467133963) (lf 837753097467133963))) (node (node (lf 1351106279510458404) (lf 1008918473160097844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871693) (lf 1130494775062216712) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056429) (lf 134706148212846) (lf 2056429) (lf 2056429)) (node (lf 7822194189957278826520) (lf 1044946176036126768) (lf 7822194189957278826520) (lf 7822194189957278826520)))))) (node (node (node (node (node (lf 548869) (lf 774702705905336344) (lf 1071984266475061296) (lf 548869)) (node (lf 97318390292621) (lf 13690830900) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 138001058430984) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007277) (lf 630578720528236552) (lf 2007277) (lf 2007277))) (node (node (lf 112711552835717) (lf 819749693805658152) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091763) (lf 8486511180285328752694) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254024700054) (lf 1103473178237517846) (lf 135254024700054) (lf 135254024700054)) (node (lf 3227941) (lf 7010429357724455305228) (lf 3227941) (lf 3227941))) (node (node (lf 48929945346057) (lf 13690830888) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115557171377) (lf 8412670166292385923136) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 1130512369127571492) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 127553415413782) (lf 3195211) (lf 3195211))) (node (node (lf 12013887651) (lf 8265060173910305767468) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 8412697198885266473044) (lf 15503777987) (lf 15503777987)) (node (lf 7449927759) (lf 16443179096) (lf 7449927759) (lf 7449927759)) (node (lf 3489988619) (lf 7674638258362913259556) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 1089541) (lf 8264961083723387158552) (lf 1071961172301512766) (lf 1089541)) (node (lf 8707709974640019669132) (lf 15033172020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1103512759717183496) (lf 53331750395977) (lf 53331750395977)) (node (lf 3318163) (lf 882780298318970888) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 109955995041832) (lf 3288604689) (lf 3288604689)) (node (lf 136901614297241) (lf 105565599039546) (lf 136901614297241) (lf 136901614297241)) (node (lf 6376087579) (lf 137999044313114) (lf 6376087579) (lf 6376087579)) (node (lf 3326251) (lf 909804095509102604) (lf 3326251) (lf 3326251))) (node (node (lf 10404224882845061103626) (lf 15033172008) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235326147) (lf 12885770304) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132901) (lf 1130512369261789222) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211615) (lf 127555698081814) (lf 3211615) (lf 3211615))) (node (node (lf 125905692565667) (lf 119858310889516) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 14227947604) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056437) (lf 1130534361105285182) (lf 2056437) (lf 2056437)) (node (lf 425991) (lf 828759099599880230) (lf 425991) (lf 425991)))) (node (node (node (lf 11074117765) (lf 7527172385566955733016) (lf 127558247759960) (lf 11074117765)) (node (lf 4362477613) (lf 7379562420672666271798) (lf 4362477613) (lf 4362477613)) (node (lf 1745107) (lf 1130514566540247052) (lf 1745107) (lf 1745107)) (node (lf 3260685) (lf 7231916385199915925512) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 1116992771199516712) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 954865382698156090) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 696397) (lf 134701180551200) (lf 696397) (lf 696397)) (node (lf 3359031) (lf 1071957875780075532) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 1026915279751774252) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 9150611991234194735176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 1130512369530224682) (lf 131407277777063) (lf 131407277777063)) (node (lf 3441003) (lf 909811793030365210) (lf 3441003) (lf 3441003))) (node (node (lf 127005875298467) (lf 981884780365135924) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 9150612004428334268512) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 134703462678598) (lf 2007269) (lf 2007269)) (node (lf 954873077803057163) (lf 1044946175365038118) (lf 954873077803057163) (lf 954873077803057163)))) (node (node (node (lf 110511187370117) (lf 8486457120597125791768) (lf 110511187370117) (lf 110511187370117)) (node (lf 12550824099) (lf 918834386655871030) (lf 12550824099) (lf 12550824099)) (node (lf 5704818709) (lf 1130507970007253012) (lf 5704818709) (lf 5704818709)) (node (lf 3277079) (lf 1044943974328483848) (lf 3277079) (lf 3277079))) (node (node (lf 84022336846697872777953286) (lf 1026926274868150312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1432179870104207390) (lf 7527172407557188288576) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 53332287299617) (lf 16442392608) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 6494001592850987663380) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516225560) (lf 102266124582956) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412670172896167502018) (lf 981896876067078220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108541542600) (lf 1103496269726875696) (lf 128108541542600) (lf 128108541542600)) (node (lf 3449251) (lf 127556502716448) (lf 3449251) (lf 3449251))) (node (node (lf 10994736881380117200906) (lf 1116998268757737524) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535388921869) (lf 1103463281693196296) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924184) (lf 134705745363024) (lf 25233924184) (lf 25233924184)) (node (lf 15435874315) (lf 936849889374634032) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 548875) (lf 900803493190074392) (lf 108863999901766) (lf 548875)) (node (lf 130303739125901) (lf 1035944469373550644) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 1130511267736879112) (lf 5436465227) (lf 5436465227)) (node (lf 17249018081) (lf 666607517547266056) (lf 17249018081) (lf 17249018081))) (node (node (lf 253969) (lf 918828887084204072) (lf 253969) (lf 253969)) (node (lf 105015777091735) (lf 8486529194683838267446) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 1130500273559961622) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260711) (lf 7674512144379207122956) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233353) (lf 1035944469373550632) (lf 48930482233353) (lf 48930482233353)) (node (lf 1153027620231151800) (lf 116561118134336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 55531981545509) (lf 1103512761596231716) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178833) (lf 6494001593950499291158) (lf 3178833) (lf 3178833))) (node (node (lf 29140078338083) (lf 8043735273822407524396) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964805) (lf 119860995244116) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449747505) (lf 134706147819630) (lf 7449747505) (lf 7449747505)) (node (lf 125351036780551) (lf 101166076330020) (lf 125351036780551) (lf 125351036780551)))) (node (node (node (lf 4630585349) (lf 7822257240352062128152) (lf 1044946177512521798) (lf 4630585349)) (node (lf 1564849) (lf 126450951569460) (lf 1564849) (lf 1564849)) (node (lf 5436416017) (lf 1130485979237498892) (lf 5436416017) (lf 5436416017)) (node (lf 3514795) (lf 828752500516749320) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 123151745187880) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780440) (lf 8265042167208377647162) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 52232909840411) (lf 1130500273828397082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 1044925282898968588) (lf 3457325) (lf 3457325))) (node (node (lf 12550627475) (lf 15301640232) (lf 12550627475) (lf 12550627475)) (node (lf 14161633475) (lf 9150503904843137646664) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 1130517866820010022) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3514795) (lf 855766398478565398) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 123156845821996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614601) (lf 9150593986731289870426) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056439) (lf 1103496271069052996) (lf 2056439) (lf 2056439)) (node (lf 1008906378532012043) (lf 7674638259462424887334) (lf 1008906378532012043) (lf 1008906378532012043)))) (node (node (node (lf 13221798021) (lf 900803495471939608) (lf 13221798021) (lf 13221798021)) (node (lf 4362477585) (lf 8486367065097252634678) (lf 4362477585) (lf 4362477585)) (node (lf 1794259) (lf 1103512759985618956) (lf 1794259) (lf 1794259)) (node (lf 3211535) (lf 1044931879700398088) (lf 3211535) (lf 3211535))) (node (node (lf 10182836929063844724740) (lf 954865381221548072) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953559227) (lf 8486484160886587736122) (lf 12953559227) (lf 12953559227)) (node (lf 1576312652513787934) (lf 134701985955872) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3391803) (lf 882782498684698636) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 7084369473998944649260) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 13422641224) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 1130525563669954602) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375473) (lf 90165859352608) (lf 3375473) (lf 3375473))) (node (node (lf 22542605918217) (lf 12214255668) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 1117015860944126048) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147447) (lf 1103512763877933126) (lf 8121147447) (lf 8121147447)) (node (lf 1026932871938015243) (lf 1071947978161979430) (lf 1026932871938015243) (lf 1026932871938015243)))) (node (node (node (lf 109961364447364) (lf 8412697165899917639704) (lf 109961364447364) (lf 109961364447364)) (node (lf 169328347856916) (lf 8412670160794827784246) (lf 169328347856916) (lf 169328347856916)) (node (lf 134154714497172) (lf 1130514567077117972) (lf 134154714497172) (lf 134154714497172)) (node (lf 3195163) (lf 1044949471886704648) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856606773254) (lf 12885426216) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575607) (lf 8486403099391829803072) (lf 12953575607) (lf 12953575607)) (node (lf 17181712606) (lf 16443572256) (lf 17181712606) (lf 17181712606)) (node (lf 3260741) (lf 7305703368091958116372) (lf 3260741) (lf 3260741))) (node (node (lf 1335331) (lf 8265006130714777223212) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 8486511192379956658252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076801067) (lf 1130525564072607792) (lf 61030076801067) (lf 61030076801067)) (node (lf 3187075) (lf 130857453862944) (lf 3187075) (lf 3187075))) (node (node (lf 12550758563) (lf 981894675969933364) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1103466580228128776) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445854497302812360888) (lf 134705073340504) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 83566373699608) (lf 1071957878195994672) (lf 83566373699608) (lf 83566373699608))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857579032) (lf 1071967774337515594) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 1008926169741606964) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214727) (lf 1130514566271811592) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 6493929528659879837704) (lf 3162371) (lf 3162371))) (node (node (lf 9961593097067841011718) (lf 1026915279751708712) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 100617327796375) (lf 126456051843126) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 1130514567211335702) (lf 66526426865689) (lf 66526426865689)) (node (lf 3424553) (lf 8781316788803793485836) (lf 3424553) (lf 3424553))) (node (node (lf 101715094446217) (lf 1008926169741606952) (lf 101715094446217) (lf 101715094446217)) (node (lf 1597507) (lf 8412724209487914467392) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 1130500274633703462) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473749) (lf 7231916392896497319958) (lf 3473749) (lf 3473749))) (node (node (lf 55528357437477) (lf 954857686116761644) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 9150593983432754987092) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696717360) (lf 1130512370872401982) (lf 24696717360) (lf 24696717360)) (node (lf 918828887084204043) (lf 882795692824231972) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 2483200005) (lf 102264782405656) (lf 1044949476315889738) (lf 2483200005)) (node (lf 1958059) (lf 7527109351664846848054) (lf 1958059) (lf 1958059)) (node (lf 123159329734856) (lf 1103473177566429196) (lf 123159329734856) (lf 123159329734856)) (node (lf 3211529) (lf 828753600028393480) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 426024) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 8043699252721969889338) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868874) (lf 1130512368456482842) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244337) (lf 7453250294686092181516) (lf 3244337) (lf 3244337))) (node (node (lf 10403094669) (lf 16643981352) (lf 10403094669) (lf 10403094669)) (node (lf 55531042021443) (lf 9150539933640156676168) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 134705745018918) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 1044949472826228758) (lf 3457381) (lf 3457381))) (node (node (lf 1368103) (lf 125355869110316) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 125358956118106) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056419) (lf 1130525565414785092) (lf 2056419) (lf 2056419)) (node (lf 102261695397899) (lf 882806693175001126) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 581639) (lf 8265060162915189489688) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 8265042165009354391606) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 137998641659924) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 936849886690279432) (lf 3326223) (lf 3326223))) (node (node (lf 14295408787) (lf 1035930175722176552) (lf 14295408787) (lf 14295408787)) (node (lf 1581245) (lf 1008908578226700346) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 138001460477984) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 675621310113693716) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 8412535047308448284716) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 8412670172889455689804) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076843046387410583718) (lf 134702523875376) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3482023) (lf 1071947978161569824) (lf 3482023) (lf 3482023))) (node (node (lf 1333088032240467976) (lf 1008908577555300404) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119860459299010) (lf 126459138850916) (lf 119860459299010) (lf 119860459299010)) (node (lf 16712130743) (lf 138002265997386) (lf 16712130743) (lf 16712130743)) (node (lf 981901273039798283) (lf 127555698245674) (lf 981901273039798283) (lf 981901273039798283)))) (node (node (node (lf 352267) (lf 9150593950447406153752) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 14967005335) (lf 138004279754772) (lf 14967005335) (lf 14967005335)) (node (lf 3178785) (lf 5534689831825006821388) (lf 3178785) (lf 3178785))) (node (node (lf 12282159251) (lf 1026930672914726952) (lf 12282159251) (lf 12282159251)) (node (lf 35738356162593) (lf 7822338327135587500096) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 1130494776941264932) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 1044942875622146068) (lf 3227975) (lf 3227975))) (node (node (lf 3422871587) (lf 9150449846254446313516) (lf 3422871587) (lf 3422871587)) (node (lf 12027628456416746422278) (lf 8486529206778466173004) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630361895557480490) (lf 1130534360165761072) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 83565568262151) (lf 1044926384021225508) (lf 83565568262151) (lf 83565568262151))) (node (node (lf 26941055131661) (lf 13422362676) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1103472077786349576) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056411) (lf 138004682096728) (lf 2056411) (lf 2056411)) (node (lf 10200875032) (lf 882802289893998640) (lf 10200875032) (lf 10200875032))))) (node (node (node (node (lf 1335443) (lf 7379517368183718068248) (lf 130854232637528) (lf 1335443)) (node (lf 6936768500368374268044) (lf 14630469684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 137997836812296) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 7453178234893030866952) (lf 3227907) (lf 3227907))) (node (node (lf 5435957261) (lf 11543085096) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 7527136375461634375738) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 1130525562327777302) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195179) (lf 1044919785340747788) (lf 3195179) (lf 3195179))) (node (node (lf 101165338640520) (lf 1026943867054456872) (lf 101165338640520) (lf 101165338640520)) (node (lf 5033746499) (lf 1026926275271098432) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 1130507971215212582) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227993) (lf 1044931880639922198) (lf 3227993) (lf 3227993))) (node (node (lf 29140078338053) (lf 8412697176895033917484) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852041) (lf 9150611997831264501844) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 138001460691006) (lf 811059) (lf 811059)) (node (lf 94565113888779) (lf 127554355396644) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 10000343173) (lf 8265006119719660945432) (lf 127557308186704) (lf 10000343173)) (node (lf 1071961176731369638) (lf 8412553067204515938358) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728595) (lf 1130500272888872972) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 7453250292487068925960) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 954863182198259752) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 112162668904506) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745557) (lf 1130525562596212762) (lf 745557) (lf 745557)) (node (lf 3391797) (lf 7453277316283856453644) (lf 3391797) (lf 3391797))) (node (node (lf 12617728148) (lf 918828887084269612) (lf 12617728148) (lf 12617728148)) (node (lf 55531042086981) (lf 8412724213885960978504) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238163494748198) (lf 1130500274902138922) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424615) (lf 6493992588950267789338) (lf 3424615) (lf 3424615))) (node (node (lf 88859811120682653817520134) (lf 136350985551916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044945627757707400) (lf 14630600794) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1859763) (lf 1130534361507938372) (lf 1859763) (lf 1859763)) (node (lf 105560230330375) (lf 101166210547750) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 79790579942186610048679940) (lf 112160387203096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3959873587) (lf 8043699250522946633782) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1103478675661520916) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277077) (lf 7305793433487435923464) (lf 3277077) (lf 3277077))) (node (node (lf 14295408773) (lf 918839882200645672) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 1035930175990972474) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332689952801) (lf 138001997414432) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408193) (lf 1044917586854330388) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293657) (lf 8043618180232095678508) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377247941) (lf 116561923440716) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915977) (lf 1130511270421233712) (lf 136904835915977) (lf 136904835915977)) (node (lf 3252619) (lf 127555160375328) (lf 3252619) (lf 3252619))) (node (node (lf 58827831877675) (lf 918839882200645684) (lf 58827831877675) (lf 58827831877675)) (node (lf 119860459299010) (lf 136354877866086) (lf 119860459299010) (lf 119860459299010)) (node (lf 2039929) (lf 1103512764146368586) (lf 2039929) (lf 2039929)) (node (lf 119853881704459) (lf 127554758049834) (lf 119853881704459) (lf 119853881704459)))) (node (node (node (lf 9887797105876965343236) (lf 1116976278525526040) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65425170161687) (lf 981884781439172662) (lf 65425170161687) (lf 65425170161687)) (node (lf 16577716375) (lf 134700240994326) (lf 16577716375) (lf 16577716375)) (node (lf 3293473) (lf 6124985642184786214924) (lf 3293473) (lf 3293473))) (node (node (lf 13745439023113) (lf 981896874993221672) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691421873) (lf 918839884214009920) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181492323) (lf 138001058660388) (lf 7181492323) (lf 7181492323)) (node (lf 3424585) (lf 792716001010778134) (lf 3424585) (lf 3424585))) (node (node (lf 12013838499) (lf 8265042159511796252716) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 1117004865827848268) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307430383788) (lf 134703463465030) (lf 130307430383788) (lf 130307430383788)) (node (lf 864774695634010123) (lf 828759099465662500) (lf 864774695634010123) (lf 864774695634010123))) (node (node (lf 1351106279510458380) (lf 1026932871938015284) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323589) (lf 1130496974085505032) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056381) (lf 138004683096174) (lf 2056381) (lf 2056381)) (node (lf 8043555118842196099096) (lf 936845485422542896) (lf 8043555118842196099096) (lf 8043555118842196099096)))))))
set_option maxRecDepth 524288 in
private def p36486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457a8bcc14722ef025c03f91758c9a1dbc32051738bf22b828b8c5ff22de01ac088813ea2df17fc01e803f028544d620d841f1b8118a637e80970c52195a313c6890d22186431386350df644d28b6c62122d7194404b5169812e193432886190c4218d437b9135a26a018a8b3c09706f219448b2c75f0ded458e348872b0df5458602a80571a4d457e0ba81bca2bb358c8adc53922a945662fb90eea2af17fc2fd85f90b7616bc14f831505e5455618f837ea2a717dc20d841f22a3359484d8d62a29f426c6e5514d996e426c65c514b80be000c0735149808241fa8a3c58f1b09451603e82510d6b190c3b886b4a283450404b513da27a025a8a1c75f0cc94506332913f8ebe194289ec6532112039a89dc0970ca2188433280eea273163c60d46bb8c4e1aea89bc58f197544d60038378a26701d403b8caca26302ac0518c1aa25f32bc0a78c8e833b1dbc3304199833625320cac195033a06644a3512b80be437604b90dd0c6919ce3a58672a22717e40ef88daa21715c449a4d91822a121a29dc53b045e35da29dcd910a7617fc2fe8241220b08d411050fb80aa17e404b90df0ca20bd431082f30d1a09dc0dd50e7a1f61a22871c14f01cd434e11c829e9b23364467950cf8aba06c26c8d12b0a76084c6bb85f721ce029c11c8d3b00aa433c614912f01f6441413b8d91051e32946fb90d301ce198430c867702ca135c26e90e2a20b08e469d90cf185244bc07d8055225614ec1098d77014e439c2fc82f322260bd408a8163194a19dc86986190cc203a2867d12b0a76082c6aa82391a7605d41098d7700ee17e486782f305ea442a867d12b0a76084c6bb81d1041635540ba8277220a433a897d12b008e01a2896c76f0d1144ae29d822f224944a63b8866ea24f03ec0b151258bfe17f411a8224a0ef0f8c2fb909b07f60fdc6e88dbf1bda015c2088319071a44846fd84d509ae41da891c76f0de54486208805702a6025c88fc6510c421bdc1bb511d812e19bc88dc7710c9d14ee29d8d90a233186488bc67702c944560b1809721ba19da889c5ff0bf617e41799111845e0c52887c09722131944688c6210cca03a229dc53b046a355403b85ff0bf208e41178d3b1aee05d40fa81f71a223144023910905e60bd4679910b185201a40d58117003e18cc09f510ba21603ec084810318f63294886c0b701f1442e0e880a721ce01540b186770cf61864310864d0d1218e404b81bd00ca017c29b8375084a00bc6e88ded20e236fa884c2351aaa14ec1178d7703ea34440fb8c51047234ec0ba8277051e4424652510580aa06ec34486190c6a028c87391050206000c02f5109808e06ac00f8633198a053c05a910119e644146149107822e01a2882c0550206074407381bb2207199c3a5868ea20317fc09f50ff81ce017c87ec66121f71dbc31a50f98cf243de3b8865a8a77227c29d8239045e34ec6bb81cd035a344287ac3e3079943ce3ba875aa1e302a46f650ef87ee0f72869c0ad016a434a876c6270d2143ae01e80688e8b1dcc3a250e98d22025c3138654836b17e42fb90e0835b06b400d81b4a1cf17e42fb8147029233148708ca4a1cb05d40dd50e389aa37ea867d0cf1949438605f8134a1bf094404b86b321bb1dbc32650db89aa436626b8168937717dc20e84190eab374484d8de08a7708e41178d3b1aee227c0e88dff1852364486c806d00d2045429d89ba8c5b18b43aa50d98bfa16dc2d38041008614ca86bc01d004606aa86ac04320d9434e3198cc4937717dc86889bb0ac2266425f89a4937717f42fd85f70b6e16bc2d3852d0bda0d5c1a689bb134a262c1ef83c71bc143462dc85a706b211b2319c5f90bee04d229dc5b90b5e26f486889830aba26e427f85cd0bc61d84319873b0a760dcc24350d19bee127c249880b2162266a867c28f1b2143362dc85af090d1b2e2e4835508d918c631886caa1970af436686330ec2178a857d0af0d9943262e485f0a18f060c0c285c2a18b17142af85ec8c5f18bc3b550a7a14e1b32861c76321831dcc35f462b8eca18ac37082f8a17f032c13750bd8bae171430882a50be142ee8428024a17318cc36e50b78986264a85ac2fb050642ce36e86c78eea1b1a7e4c1b91f9142c62e4844701b611ba857c7750d7942b612c826ea15709640dc8280a153012c0d750a78eea1d82852c7670d81093e127815d05f9428e00c802106d13b3e76781fb1fed42860bf817d2129427e1638235212911d623e84750191427619483d8a1370ca41f050998a82170a2fac60f0be9425e307856c859717e416882caa12b17e416550938baa17ca848c2d50c19423e1c98e66a11b17641c4508b8df242263a58666a10f0e242a4c5410a92170a842c17f0302170a241c5d90712120a841c5d50bd942062d885bd09091c963b78724a0ff0ee4036507d8b8a17d283dc5f915c541e61db806ca0ef0ddc21886f30ede1c3a244c4890b66120a83ac5fb09e513a6274860ca0e7305c2578c20a0cf0c8c8335071874e41be1908388a0db0ed4036506b875e0e22834c3b500d5419e1f983d8a0cb0ebc21e50638afa16e42d5906185b2183282fc2d70c1941762f1851320b71d8c399c7730e6541662be860ca0af02f4063813ea0ab173c2f25053889611340125051848e165a827c25f05ba0aea826c24703f9412e214842d16e5) (ReplayFast.packedGroup 6 0x30c638c888100b206d464e471984fe24d438c8caf1862329c67b8bf103a232c46558293218631f267bcc3119ee47d462a4c31926a09fc67b8c550e3203ec657827701ea31f48c5805301da19843b7863518622fc40e981d11952330c655804b02f632f40d891df0a5200bc65a4c31822e32c238cccf718aa09fc2dd85af0e3200fc0348117022208bc14e471997e230c48ed8c3104fe16ec2d7871918fa0a741518ca72187040c4404719986233dc62a87191102329c0878cbc84e7430c13951dd8e261b6c3254c31845e330c67b8c5504fe24d42d385bb0b5e16e4116829b195647740e780b7022632a402580e108da14a40d681b103e6084c102816f186232b489980990052078c03e86a50c931cac32451df8146330c030839f072e0e7465d8cb7196a152c83851018eca1b8267bc0cb2201328e0848ca68dbb0e4465a427f8bfe09fc09f89350dba09fc54c81b519ee17ec2ff91e123be0b6c1888633003208b464481b917ba432c6428a33039e066c5f68bd9194615740364cf78bf617fc8f091df05b60c4413d822d0bfe17dc0a28bbf1466432c67b8193137a02242608b80a3fb058c688867aa3f71b0c8fcc7570d3147de01e814484ff46fc13f4c9da0f632728f9c74b0ca541ee83d8c81021e2fb283dc107020a2fd264ecc9d19d2040c60f427f8dba0b6c8f091df23e61c6463e80cb19620aa454c907b0dba097c13f8a33231a2f828f9d10d18fa22048f98bf123eb00fc03451f3820e32f238cc5ff0bf6044c187462f8c5e1c6236ec6dd20f547c62fc830105e51b7636e8a98a3df13cc26a51ed822e04fa865c5f70bf204d42ff801f003202e40d589cd84260512310c6211a2d1b7612f86dd17c2173c86546dd84be1b745938935057a1b343ba86bd139a35ec11c822f1466346c6ac81cd04d927362d385b9055228cc440826f019603342378ba68dbb24d44e6825f0db9273649a89cd04b61b7615e86cd0eea1b748f5c24b05f11d963b387648cab195404b51e9996606d4649518da31a09ba8f3c0fd04dd479612d826ea3c7096c15e51e185ea476483d51df8bf2476455251dd995632cc2dd85af0bf231f4150827b23b229028edc3011961476654c82dd164d42e617c90b90d99475e0f386a10ebe1a348ead15f23a714dc2c651d184b609b28e7cd990836369a8e6c5f903e2472e00f8632a28f02e409a465b8cb61dc431b4cff99fe227a6f4ccad0ae232e267fc23d047214ec6f48d1b039a074467f8c071b1a45248a35073a0e62fc26f4cde9047a18828e4c41d0832466a8e3c1d319ed46fe05c86329bd308f46f451bd8bf20aa415382f2a273011c0a04de9a27246f48df8633003237a403451c599c2052464b51bfa2de46fa8e1c28f01f146fe8d2918aa32f096c8cb51bda27246f48c58633003e00640d591af113d462e8c58c7d028e32028ded139036a46fc0a391bd17e946fe5f891bd83a2227a8ddcccd028e052465681b5191544e61208de90b11446e0f1809722361a7a34ec76f0d3937a62fc889f12ce07346f4895b05e6097c15489bf129a173c8c74de98546092c4bc45898b5e162429d862118ae37a4885c5b9090d37a629d807107620ebc6f4461d883e106c20a8c45226a311c6ea83af0c3300f40364589a21614ec3108c570b12186420d841f2345186629d862118ae442c2c480a700aa08e411a8bff00ee025c87d864f0c3a1a7c30c824502ea01dc2fb85b70b5e078c2b88c172346426c29c8559137118660ba807703e644940f18571182e456489c4589846a07440538055237e46f420a841b083e47042c486190c6a470c8dd8c96a38717dc84d8c45192a00a4081805ea38317dc6a4909b1a8d46fe03b87790206322a8dec1d1014e43ec64591bb82061fda87dc17521f6444c49a510b8c4214ec11c85f70b6e16bc8d68bf503a2442c670909b0ab2337c29c8930a217442c11a8ccca37317dc1ee8c4507c600a403f51b782ea14e40e151b58ebe1a328d9c0b5227546c607f80e6a35f07340e88bf8a35b46a403451ab8b1e33928d4c5ff003200f4319814098af17e414782f305ea08d462b80a7013a4644619803d234b04540344c57836a44cc2ff8c57199a469407d811502262ffc62e81632312469e33d86398ebe18e262bc1b50bfe315c8d2d1a501f1315e07d81150226162430c86350cee058c5fa918918ad162602a864d0d12025c20d841f234607448af85891269468e2fb8c172136304a8c4c05503a24622310c53b047217e48ce9193234618840da828f19560bcc66582f5028e469c07c80fb022a2ff40289114a34f06d42ff91a5816e04fa310c2392346464c64486210292332a8d1c077046a344a8c9c0a71995188611c8c8900a614ec8ce80970ca218843328ccb232604146995193a326468602980e8a33f040c0b1519d8bee106c20f919b9a56426c693513b80a644ea8c9c0ad016a464a8ccc0ab012d465e13690af057946563ba86cc9bd3163c6f4513181460274898915917c9464e3198caa988b17dc84d83dd188a0fdc6e25191814e028c5fa518f84da463686185e2a31705240a78ca6a31300ac02f46bf8d7e09b28c3cd2b0a72370235ac6b50101190e3b88642a30b17dc6558cb90a72426c65b51839b8a11f46f250f38a26168c8798730a303160c5df517f8d1645f63b8869ea27f44fc346517b80aa)) (q (ReplayFast.packedGroup 6 0xc7c1bb8397046e35326dbc0b5094f09ec89d42e58bee0b9425392792136372c8b492671b6e368493a8dfb24ee107c03a805102ea08bc29c927d21d136de933807502a236da933c099014a499a6dbcdfb0bee426c6e5841f00a2025c326876f0c8236dc6b7858f1bca45649288c4a9b6f17dc84d8db71bf6372c20f8051012e19443af86f7045a37ec6e5841f00a234d429c837ca2d30b942538dfb0bee49e484d8dcb083e01d46a782331a6a14e493f82351b4205448b4527f894e353c051822b1add45a61198d351b6e17dc84d8dcb045645a493ec1d11add36de2fb909b1b960e441ca8db720ce379293dc53915bd49e625384ad1bb149de11c8d34a4eb051c67652738a720dfa928c1f724a2475a938c6211a35369e29d8da6a477014469d8dd11aee36fc0e8802f0722018a8ebc029010145e60e890fa85cb01d402885f724760b948bc909b046e0f846e58d4f064636dc017839123ae37948ac8c4b013208c411d8d6f1a6a07dc0ba81d103c2018c31c86a0a3af01d402880a5082208c411d823d1ade34d46d081d102a249a28bcc2e5247601d40288dd9046208ec11e82371ade34d46d08d4f014605d40e8815122f20f248eb517980a249c2890c40f00a20c7c890516d80a244861ca837885cb01d42fb8153095e08c411d823d046e44841728d4324ae36646ad83dd07e60f84051831723a645b2172d121084608dc11d8231095e054c91d80750bee45e484d83dd22b20fcc1f0831724e649dc028858d0a6e45b469382e51ac545b6028841d22da49d293bc0a3013230fa93ac0510dee1a341bc83911a46357c0ba81d1037949ce257815300ea01449328d3f2382344c6a28099005210740e89274a2f308dc11d823100a235246b28d2b05cb07440ba858d0a6e06f4346875f0d421b540f0824705c9448611d8231095e054c03a85f722f249cc84d83e1062e0c8c8e99120a4eb0e44934d269012d44860a98075224234bc6b48dc51b620744051841d072245a2890c15300ea014405284132242349c6b1817503a243a2939c0511baa359469580a5082605d40e89271a3a643a28bcc237095e45e2937c01306ed45e68bc91c0a4db07d467f523ba47649b411e8da0a4db0ae411b8d4ea47749b491d823d24ad48ee93684af024a01d402885f7083a49bc211823d2476366404c802907ba0f8c8bb526f895e49b42fb85fd24de0f741f083170646103403d823d224248ea937c23d1b3149b615c926d046e4952936c2b922f31074257807500a217dc9368423046e3524666926507ba028401483e322f149b625785f70bfa49ac1ee83e1062e0c8c206807b224208dc932512180ea02941ca9120a4d708dc6a452698ca218e40315267989645646f24c5198a245646f6523b9b42367462084af247549966a78c3b1a9612bc8ac8d48a4c70ae456952618796492292fc6530e961ca46668d4f099a13746a646578cae025a921d24324bb327c2578c96a4b7329420d8c96a4b3470420d8d548eab17dc3aa52578bee365c6d0909b095e366292ad1c1095e353a929c4df099949461f183dca49f03fc074524d80a2040c074524b823237a66f48cc4a49315c41e952478bfe05021e5c2b90026005409683cb03cd45a60289168a48b0ae455346dd862e0c8c36e8376a48702d409351b3a366322a920d09b1bb148fe122824711dd44d689a8dd1082e378291ec64d012d48ee8ac8d98a47344cc656817521d145362fb8419083a453291bcd730a8a358a91ac5f7083210746cc9233a136365a8a7d14f1bb148c617b8b14a45f15c491750e9a1d206f2917c3d3245b004c094521d8bee106c20f921c8ebb1dcc3ae85a28c9301f43248690a43f17dc2fc921f05ba2b4a915c5f7162933de0818cf6a453000c074522780a2073c016805ea44b161453f42e385720b8a911c6390d6d34460938d110ce1488608180a103a243fa8e4c029005630e409b8c5aa29717dc8e450ff80a2452c39586910376004400290fea297014431e8669229526ee21089baa27f44fc0e0521f8bee2a0a90ecce12136337a90dc051020603b290cc419012d485e6ad827b191d477e05a814f00ee0ae413d812723be48568a186708d4b1cac3525213a4263312102c17d0409484e15c8d548ddb1d7c376521182fa0892907c0b723851bf636d86fca2eb45d404b520d808e082c905c17d035548263278096a40f34fc15c8d5a840b17e410281f0a40b014404c807d00c247fe31c8644a3bf02d407351db85720782861c07703c130c68fc87688d7f1dcc35f4b278c6602e40a246cd84860bf2360c04b008e051208ccc310e3201640da85f915c628cc12d811923bd1a6637285e70dce1db208cc699126a09fc38c8059186204642fc8ae305462c9c519825b036a17fc2fe86bd0d821dd43b386cd0dc20afc17e81dd0482090c4de8225026e046a34cc93504fe1c6402c8c31023217e457182a3164e28cc8ed81b50b7616bc86182a1036e096c17b91ff04da1b0c3ab869903a9480e25f8ba6a3ff24d413f871900b230c408c85f915c628cc0da85bb0b5e430c150825b0bfe17f40c68193137a47fc3ba86cd057e0774900c22d044147fe35e91df84de032c08d51db84b6465c15e81d32171430e16d828d232e074c0e7822f1a2d04660da91bf02311b3e3b986ce99ef0144050814902c6039c658d1430cf5) (q (ReplayFast.packedGroup 6 0x337c6b18487028e315c6c05077845e33da6dac6291b4e08f467b4db1847a369a67bc2e50c5217dc26a83d709ae01646cb8d9f19ae11f483d8147192602d492691190cc131462fb907509a90f5e314807500a20f5c11d8da70472107c6cf8cd7072e051c08780970c9a19443b7875f0c6a1bdc0308ab1800e0dda1ebccf706e618a403a80510b6e16bc2fc83d71b4e156420f870f0dee1d7c3288097028e04946688ccb0a72074446b43d787ae2ac420b8629024617fc11e8d9d18671acc6cc4ab18c522ac41cb823d1b3d2ac667b807500a22ac404b864d0ca21dbc3af86350dee0ddc18b8007063e34440318d6503a234aa558c629028e08f466b43d799ee18a41eb823b18a2369a1ebc395082233dc2fb82e509aa135c314807500a236ac6d38ab1024a025c61983d6956316bc1b985b70ab22ac26d5c3950822014411e82371a86347c6ad817503a234cc1bb8317063e34446cc4d338df61cac34891d3037933de116862900ea01441188da7083e1c3c37b875f0ca2025c0a3822f19ad1c3e20f837300a21c3c18b831f1a22461c67b837c9a2317dc1f0470f883e01441bb837f072e14e469943d7883e0dcc2fb864d0ca21dbc3af870f0dee10c41bb837d07c60c5c1eb91869937163c6b14c51847231162c78d5a986719443af86f7072a014418f8376956345cc29c858f1a2d18a617285bb0b5e17e416d86290142028c04c80a519a231cc15c8ab1045a31146708cdf199611f411882a1190233cc13d857114812ac631480a10132029461980a319a231cc15c80590bee16dc2d785f906e608b41188c9b18a215648ac83dd1a5e0fec29c86b507762ac264dc3730b6e16bc2fc82310ab233846798ccb0ae249ea639c22b19991a8e1158d4a8c5317fc2fb85fd0bf218a40ee82b90d460f1484d8d1118e6326c1168d631b0a311403d81f7044a259a6c2c41504761d5264dc5f707c20c8c84d8dab062e0f741f181230bfe349c6c282311ac6326c0e8802f00a20e6c03186370ee21bac25f83429b0b0f1409185ff0eaa105464dcc4500f60502639cd110d4618a420f84111b6a08ec30bc5f707c20c8c18b80210462185c8ac85ff0246050230bc07500a234bc6b48db102ea0744017839100c618d43b786170d12005c87280b1016a09dc6398c9b01f2044c6c24db58bee0f7403a81230bfe41dc0a04d118d4617dc17283e10646426c26a83dd07c60c5c03a815100a2025c326876f0e1e19443af86f71a22190426b91b91b920e7c2184d1180a20ddc35ac397072236d2351c62905720544172807500a21ad494586a31b8211f464b8dd7016a041c688528f8cca1d7c33881268d470b9431486b5251617dc26a84d70572054403a805908360f24947823b226a4a2423e86610cce1dbc3a58cf3193a19dc351822d02d607941238d76a51f17e416d85bb0b5e4a3c118913524b234ec23e827b05422902947c2db0bfe16ec2d785fb0bf24a3c23e82a123c20c44552528f85b617fc2fd85f91ac6337c188928d85ee2a92945c5f709aa135c0a8805106e6105c89a8cf719c2375c118823b021e359469581d105ee01948d3816a8d6b0544172807500a2025c328875f0cca1ad42568dc108fa325c05a80e9020e375a944c05124b202d407481071bed4a1693a858ca503460c64d527580a214dc87481d1246d49666e8847d194936de0a880751b6d1ad6314807502a2014404b86510ebe1bdc3278771057212b467b86b506ed33de1cb8dd68d6b19bc03a8013024d18a60a880750bee17e467b83c521360f741f083e300460c8c3148d23046608dc0f8822b03e649643aa8d271ac636ac20a81d1005e311435a9284a4b317dc84d841f082236fc628923b005e47fc0404d23878a048c2ff91c10822352c359d159028118a62fb83e106460c5c84d80510c5208cc11b822b012e1934328876f0ebe18d437b923b1a461acc6934d2380a20ddc1bf83910a72348a314c5f707c20c5c1e28051238218a49404cf782a20b948b48cf724ea107c89a841b24b211f4119925b233a09ec67092210456359293ac15105ca01d402880970ca21d7c37b866524ea08cc6a492891a8e11f464580b501d2041c6a6528984660c7c940c05106ee0e5c6a6527599ee01d40a88051012e19443af866505ca49d41159281242e12b46e0847d1b6e325a90bc0511a4e11f464480b501d2041c6994d0780a2485c6b68c8f020e03b2359c6510ebe1a34326876f0d6618d402885f91ac6074494281f303e2007c0b7817d0376341c13b827b244e3254943c0fb01f14a1612882f719bd4a0603a815100a2025c328875f0d1a1bdc1b992811a56461c6b281d1037a00541bf528180ea014404b86510ebe1bdc18f927306ee0e5c6995273863e014404b86510ebe1bdc939527580ea054402880970ca21d7c37b8d491a264a046a3847d24e94a06028915a99ef0b948b482db0b7616bc6aa8de1046634ec9409135079211f41508ca523c202d413d8cf719e54a066aa82331a76054403a8051012e19443af86f72502374423e8db719494a0618f928125070e5c6fb528180a20dda8b4c23b02a208c48b4927d08fa08dc6898d4d1a7e322c08381d124ff09ec87f527da4ce49e620b926aa2d3054403a8051012e19443af86f722d2499c93bc15100ea11f411b8d1324eb36dc6455267846e351a8b4c05124d6) (ReplayFast.packedGroup 6 0x51c66b43d787ae2684172807500a2025c32787710cde361467b8d1e9b0b19443af868d00a207448ea43d793420b9403a80510bee2b3c11b8d4302a2025c8e9864f07160e443b88d450cde1c1c83383d724d6341e1e68c5787c610e2567cab1046e352a4d0cab10c420b942fb8d6918ae341c6bb89a11ae608d469f8571177d268611c8d171aee17fc2fb85b70b5e17f42fc83730a7215645dc8acf231607742b881df1aca26848ac82249a0f315c16d85811b61315e31082e500ea01446ad81511b0a35dc04b864f0ca2194c3b8875f0e9619bc34f87070cca1ca462b8d631ae6341c11992611a7d341e6ad815105ca345c68384d11add315e3108d5b02a236141728dab0466315a6c2c6211ab60544172807500a2025c32787710cde08dc903812a98af34fc62b83971ad92ac631082e50bee16ec2d785f91562104420a840f229e1d546c2823d1ae644bc84d847d1b3234ac6e49168a25f1054208840f0eaa0b942fb85f91a4e365c6e081d1046e44fc6914dc98542325c15c827b147535ce2fb91509563455c6e4853b0b1e2ac264dc1d124e12ac6558862122ae372429d8c9b00ea048c0288d73012e054c897847d1add35ce32787710e0e35cc8c5c2351a7d35ce2fb909b1aca0b9403a857124920f4418d84291abe35cc1d48b3a9b9337242c79157231608cc03a805105ca2ac46e4923302a2025c32787710e0e1a7c337864d0ede18d40919212a31737248ab8ab1233648940a8814f23163602912cdc90b1e455c03a8051012e19343b786351b9234ec0e8922500c60e7c6fb522580ea014404b864f0ee219bc17280030251484e3aa8d5524260f2c91684290799466e2c78dd09b93188455882e500ea01446ad8d63244a054411980971a2e19443af86651a0e37246b74d0788fa341a6e4c15100ea01446e45157847a08ec558915702a2053c6c08d97231711f464951579562188403a91571a3e08dc6228d42a2af01d40288ab122ae025c32787710e0e1a7c337864d0ede18d431082e50bee16348c582b9245a04b40098011085249d41e6919aa3172ac42c6823724ce15146a951578c4201d46ad8151046e08ec69f8d17188b05d49424ab18c420b942fb85b70b5e0dcc5588c45047214ec2ac858f24de345a622c62115620b946228233244a49045588c4504660b94310918a988b1884558807500a2455c04b8151188a369a8abc6510ebe1bdc8ab4dab86e616bc2db85590bee345c9378d76956308f4310823b156205446d54ab1872a01d40289289012e193432786510ede1dc43af86350cde1a7c37b8c57245a0ae468f81d11562018a62bc07500a2188404b86510ebe1bdc32787710cde0774172920718ad4a269448395046e474e03a8d1303a2474c8c352898c4208dc69f524182a248ca8c5d225072a01d402880970c9a193c3b787710c6a19bc34f918b245a0ae4919c58f1b4d48b6172807500a204b4001801100c609140f052258bee17e49038ad2a31734fc2c78d54a2e7018c31a876f0de60dda89fc2b911a118861168620a0f717dc2fc9262a0ef0c7c9244dc9812e194c3a58729252136060a881531b41188611786208c5344fc04b462185ca17dc3108d810462473c31492329b031884172807500a237246d08cd7028e08c431480971b2e194423e875f192619946c04dc98c420b9403a80510bee054c1188da7012e193c3b8866f0e0e18a46cb909b1b3208ac9178d428c53369c9168d1e8c4318a417285f70b7616bc0a886211b92135411884d720ee1acc84d847d0542496c90f907b233a09ec912507b80b24a246fb866120f633cc3b791728d67048c2ff91350d66371283bc5f709aa0b9409185f906e6107c89a8ded07ba419c219822b0d6a484c5564dc98bee08c44dd8dfb083e106c920918a8c43054403a805120ee08c404b86510ebe1bdc33286210e1e485c83b815100ea01441728231012e19443af86f70cca1884387864d0ede19dc2fb84d509ae01642dd85af1b6e372423e82a11902327490f816a9b93337c6e49283821e0592310c05125124a0c310507782a201d402880970ca61d2c39482e50bee17e4931907702a24a4617284d0a4df14e45dd522d8bee16dc2d783730a7215645dd52298dea46e63b887068c5318a42118c50a2af01441ca862098af49bc096462985ca01d402885f70c52453c8dc8da11b2e054c84d8d990462369c04b864f0ee219bc3838c5722ad453e2fb8413081e453a8dcc07502a2014404b864f0ee219bc0a882e500ea33dc329874b0e5205441729077099a136c1158d4ca31717dc2db85af1ba215648c08bbaa30f014404b864d0ede18d4031800521d1455e92490fb8456350a83bc22b1a9d36d62688d3499ef0ae40954c5785ca01d4916462980ea014420883950462315c6d081530c51315e1188395082201d402881510c53025c328875f0dee18861b9837706fa0c5c18f8d11230e37821ebc15105ca01d4009831f025a0ae493542e58c520b9405080a319ae08bc66842e585ca08e467b42e587ae17dc17284d509ae048c02c85f91b6a160467b907718ae426c23e918b22ae327431090fb243a454c92d80b52442493413b866105e61dbc17a91738cee05aa87dc07500a2025c32686510ede1d7c31a8665046a45cc0e890fb00be48a4645517399a2323c6c0c0b52499315e2d785b91a4e)))) (q (q (ReplayFast.packedGroup 6 0x1446838079012e19443af86650e0e32942b88d2fa49e31ea652c05118bb493c62e47078e0e3292683c0511a92325c637807701fe443a64fcd651a7e15c46bb4c6d840a311463685af036a0dcc8854c6d86e644d402d8cc5197232ac636814b194d31b603c805b195e028c9394c45847631141028c9f036a31b464ac15502963202636c205188a327c0da86170bee17e409a80b9046e02b40288c6d1a26322462d8d2b00ee03fc07486670e96194c64a809698db16342fb8205188a327c0da86170bf204d405c8237015a014429b8c6d03a2341c8af807702ea1a4493a872b0cd2325464b8d2384f603ba64ac5bb0b5e0a84102805b023217fc2fd83c91b9131b61029236989732546258c6c9a0f31746258c8a993f016c6578cb9196e32ac05181d1193e11f463e8cbd02aa09ec08390fe993f016c11b8cad02ea01e465780a305ca32fc8a69284988b0dcc62281b5219931ce6958c9718de0744625c27b01fe43fa13cc5f70bf204d405c81b51a7e317464582791a25311602d8cb904760c7c20b820500b632bc65581d1046e32b40ba8cbd00a20e5c699837684f303fc8c4420580b604642fb85f9046208146598da7026a008413c857118830f846cc4279a1f60816116805b0bee17e41028279213630ce1f08cb7004204d213cc2050462016c08c80510bee17e413c81b5026a008405680b904561bcc61985711a56370464b8c6f02ea09ec01580ff1bae03ac33086670ede1d2c32c868f01a2070c23285371b5a0e241d48ddc986706d46a48c8b02aa09f2379c051194a31ec6aa8d3b1ba2055413d802b01fe05d448c8df70cc2199c3b7874b0cb21a3c06881c308ca14dc6df8389075237fa13ec5f70bf204d405c80ad036a016c08c805100f2106c2b88d1318ba322c07f827b01ce199c3a58653012e0284666427984562ee2102c23100b601442fb8205078a0f741f083e300420c5c1918633196a33146559185005e0e4420f837f0de61bd437d876f0ee21cac374861b0d220d141a1822b00b6046427c8051226632b40ba915f236e005c0e7827d04f2110c879420586e608c42d785b9040a06d4243420586e644d402d8051198a32ac65c8bb90a720c7c102837f19521bec0b881cf0e561a440de4bb980b6492a567c077227524660288ca518f61a8c69d48d182aa329464b87078ae2322a351c27b236118866aa85391a250f5e891863485cb05540ac8c9f036a32fa02dc3d70142028c668822f07ae028c0508cd1045a1c1c17283d70146026405286210d4617dc4688c411b4e45646cc85711562246438386211b4e0b941eb80a3013202943518c4122b236642b885f700b62cec1d68da49563347c6d385f70b6e16bc2ac8d970a722ee24afc7590dce1b9417e48d1988a1c1e1eb80a3014233441eb80a118e51a8e2fb85f91ad2367493186a28c4308c41eb86178146028466843d785ca18841eb86170e0e14ec11c89a1159e4672383c23d0c2f0b942fb85f90e0e498c30b46b385ee2a8a30bc3d70c2e2ac42fb91cf1b4e426c20f86b28c2f08ec6978d230e0e0f5c04a805100b2185c46892351a3e36846cb81d119ae11f46498c9d016a493433086670ede1d2c31a868f00be457c01785371a0d234630b8d230e0e188417285ff0bee16ec2d785fb0bf20ae446883111a822a8c15082f708fa337a468c95f0bf217dc17287070572348c69a81d111a1257e1eb8d232296074438382b90bf20b942fb88d08c2f34bc691870707ae048c2ff841718660f5c20e84171562188417282b912be185c945495f83ba17fc2fb85fd0bf237648ac8225189607dc4af4d2f8e0e0f5c55882e50bee16ec2d785f91b3a08ec15c8d2f1b0a371484d8dd508324a048c1827b054228ea6c2c3d704762ac420b86171ba9348e11d86211ab61c1c1eb82e50bfe16ec2d785fb1a46358c6b984191ade11f418882a11a83487c9154d2387ae2ac431084170c2e3592383c3d71562188417285ff0bee17ec38389a11936107c20d86b30622487484d8d9919ef0bdc9154c9b8bfe17dc2fd8da71aaa08cc69d831119e6074417b88e29343454c6bb470787ae08dc6a1870723820f1420c91691a9d1c1e691927887af188417289a107ae1c1c11c8c9b0bee2472383c23d07af0b9403a80510bee361404b864f0ee219bc3838db107ae350467b8da71b2e426c9178d9899ef361467b4d4187ae36c45588d8500ea01444d080970c9e1dc4383864d0ede190417285f71a8236746d390771b3245649288c409a830f5c6c28daa87af0f5c1198d4107ae08cc6a18d850c420b942ff85fb1b6a372690f8311245536d6119807504ee0a4c8d94db184760f5a67bc07519ed341e8388d92988b0b9483d43d787ae361403a8051012e194c3a587290ca21d7c33282e5188a485c6da4c4593420b94567c5f703a22472387c07502550f5e1eb8d8500ea014404b86510ebe1bdc567870f1a752b3e1eb8d850b5e16dc1b9855905ca17dc93782e50c422ac4567837300ea014404b864f0ee21c1c326876f0c6a17dc91d90671bc237fc18f83b31a0d2b3e2d785b706e615642fb8d2f24de37b21ebcd850c4201d41eb8acf1b56311468f4dab80ea014404b864f0ee219bc1728cf6959f2b3c6c283d7134208dc8e08d1323a60e2c03a8051012e193c3b887070c420b942c692750872005487a4d8582a2) (ReplayFast.packedGroup 6 0x3622468c03d0bf617fc18885bb0b5e234253ec03d0b7616bc6b78a45895e23460f088d11a81290603d85fb0bfe0c442118d3f199a499467b48d1a34a0a82359c05b0bee17e45ff8c0317ea41cc15c86b2825704ac68982b90232345c2ff85f70bf617e41888ccb05ee2a8c25791ef1a691ad62079198861b155c2c641e18bfe16ec2d785fb05360c346a0412b82321ad42ff85f70bf60c4492391ef00aa054403a883d057205d4520864f0ee219bc34f81e103e62344921812a948324646b48ce51bca029c90c4919881e025c05580a919a1234601e85af0bfa16e40459171080e0eac240483d8bf613c42fb8d3f199a353c6a582f70f5712bc26f8b108d6b016c35a8bfe824f02c409346b5857217dc2fd91ef0bf613c402d85f70bf241cc6108c1b17ea137c566411984560462310c01b04fb0ec40364279a2ea020208cc5b70b5e17e408c82310cbe05440a78d811b32347c6a18da7192611f42b885591b2e2ac429c812515bd0466899805b0bee17ec08c82310cbe09e431086b5181636646d3857104fa13543d584f284fb016c605837324ae09f43d5c3af0eab45bc03646b58b7616bc15085f905721ad46958c9704f6291235ac2b90b7616bc15085f70bf21ad42568ad10e0e15c413d8d3a8dbb12bc92e827b1a691ad615c85f90f56290438380b5251e03ba310c119219909e6118865f0b7616bc08c82a100b62ffc6a18d491a26322c6aa827b083609e41b986211b6e31441d78ccd0136186461d46218bee495454142798bee16dc2d78d470ab218842568a7c8233046411882790cbd09f66d08cd70bee17ec2788d9d09be2eb213cc27d0bfe45bc13c4689895e41ea32fcde90e310b961c5917084fb016c2fb85b70b5e17e45fe8c0b182e30a415c857115a241cc23e855924f6304a08ccd490462355420d8d1300aa016c5ff8cad226617fc6668119012e026c61d803d04f304fc102c11100d104666aa841b1a260154328875f0dee046423e8d47063e18841bf41199aaa106c6a784af24bd016e10282390bee17e417286f3040a016c08c82351959046613e805b195e32ac0e885f705ca426c65b83c504f202540478205023201442db85af0d6a14ec2ac9185222622648af91250c4e45641ca8cba85cb081411a8689036a081435a82e50a75185e3a5865e85cb09e402d8119237615c48e24279840a0b9411c827885cb185c102427984f217dc2fc86f304f209f42fb909b040a016c0288cab196e32bc0e882e50a76107c29c8235247109e61028239040a09e430bc22f0c2d09e613c820500b6046435a85850a751ad611e820484f3081411a827900ee01e46a4427980b6046413e82050d1208d411e8c9f0a76014404b864d0ede18d413c857122f234aa344c205046a08f45dc427d845e081602d85f70bf209f465981350042310402d827d0232081468f82331a8615c411d8da6840b016c13e91e9040a052466b4205840a09f46ad805b23d232cc2fb85f9026a02e463380ff0c2e462431a876f0cc202b402880e884fb081402d85f704fa426c344823304761ad40a590cd036a329a35ac5f72136016c2fc8c330bee17e4379805b00a232bc8998cc50146107c04b86510ebe1bdc36e8d108d1317dc13e909b040a016c0288689011e025468890cd062e0c8c0da8cb5195e32dc65586b5005e07448b94689840a17dc13e909b078a016c2fc86891ae632dc69380a3036a04d40e880b918951a26102827d0bee17e434486f3826a1a8e01083e08d130b941e2805b00a233146578cab230a107c05181d11a220c8c65a8391230e189c00681bc85cb17dc84d805b00a208dc6888021064618cc65a8caf196e32ac656802f0722028c0e880630c6a1dbc34491d484fb016c08c8c4504fa08cc5dc81b511a2311413e8233177217dc2fc8135017202b41028617036a016c08c8c9f18da014402c85ff0bf60b943aa8c9718de352407f80770d46025c188921d05ee046c42246a380a24422172cc4504fa08cc5dc85f70bf204d405c80ad040a185c0da805b0232327c02880590bfe17ec03c870705ca025c20d83c918f603fc1888cf302360bdc41e42e580b60464119870700a219443af866505ca15c462e42e58ca21d7c33280511a5d09f66368c45040a0b940da8c95040a311463682e50bee17e409a80b90c2e06d413e8c731ae509f6622820518da0b940da85bb0b5e0a8402d811904fa077435189a108360f2464d46a3a39a07cc03c85f70bf204d405c80ad0c2e06d402880970c9a19443b7875f0c8218d433289190d461bcc8e48c8918b601f407f8c3900be082c8e346f380f2014404b86510ebe1a34326876f0c8207cc02d811903a2437c2c1921f21d207041e3800502e209ec0408c85041630ba351c051191e31843518d1684fb17dc2fc8135017202b401081b504fa1bca172c05b198a2ee46578cb9196e32ac03c841b18aa0554172847d18f931560e880a300b6046402880970c9a1944329876f0ebe1d2c31a868d0e52315463e827b0b0618a262ac1d10146016c65280b718aa328c8c44ca580b60144652922700be32a4013802f02fa00941908cb4994b016c23e8cbf00a203ec07c82770376133c65e80050936018a636cc45040a016c08c8c6d04662ee40da861711a232920b1c2f702c532965dc85f70bf204d405c80ad036a0dcc89a805b0232)) (q (ReplayFast.packedGroup 6 0xb8e09591ad022e06d4091827f0b4e16bc2fd85b921960b8c01e84f1055a17b4337c27d090d13c68d680fb022e06d4154803d0d22377438381551aa615c463d84f1015e19ba348c06d0b4e16dc2d785fd04fa0edc2ac85330ac91a262ff89cd04a919be12480790e0e187404b86510ebe1994073827b1a2615c469d465f844e04dc01e811d00d10c360cd905c85c717fc0a2424980a60154644412b824609fc02d8c17046230a42b8822b17fd046608c8233025608ec32f415d80460dba095c05b02ba302c095875500b6302c1dc8da48257057408c812b047609220aec5fb0bfe04ac1888119046617e40ae8d6519c2352417b924482bb17ec2ff812b06220464186815d22de0b8c08c812b0bf617fc188830d22de17fc2d785b900d204fc08884868c9f05ec0d8461d881e106c6f6415d823204ac2fd85ff062208cc30e815d0bee47ba0aec83d0d120ae46b78ced05ee057230ec23b02310c36119805b180608ec18644f1a1e233ca1e5c385090d0b9602d8c24825708b408cc12b1956015465c8079023232cc65787190bfe17ec2fc8311194e052c17b80a70796197c662841b09e20b9486f81f30b0607c40b790e889e3331489b8cae879732cc655871907960f2467b43cb814e052c02a8079012e19443af86f70b1a330c29b854522aa32da172c05b17e207346549149198507860219068825704ac08c8d9900ea335c0a381e1239e36946bd8d5b19ae029c68f8055012e193c3b8869f1b4e016c605824907960b946a143cb80b6302c2ff81750ae2078c0fa8d01008247b403442e58bfe17f42fc83b9229201b400d803d045207c2124cda71ab6163c6ce41e19ab6335c68f805b1816078462882e50796133468081710492105c2788d96849308dc12444f1828e01542c685371b3e11f40de8c930d2202d4082872b0cd203a2124cd43014e051c02a80750492025a266c04100d90f2e02d8c0b039a01b40208d00849319443af868d0c9a1dbc33b80a7028e17dc1e590da83c3335c0a385fb0bfe0c4403a8da1083212bc0f082371ab6029c02a80970ca21d7c3468d4304920f2e02a824b23a909266a1805b181617fc2fb85fd0bf22a8c58981df12da08848a48da483c3335c0a380751ab6029c02a8da10832025c329874b0e5212bc9298d9c82bb17dc2fc8aa3154a12bc2b88dfa82570464095815100ea016c2fb815d182e34ac6b28de119c2015417b80a703c23764923807b09aa436433e874b0ca6187404b41e199c2054403a89bb012e19343b7867702d213746eb415d8bf60464095805b0bee07840ae924704922fd401e8cd509aa13cc171805b17ea00f42d785b9234a121a124c15100ea17dc17b80a7049234ec8ce84d521b219f43a58653012e014c8b0847d1911092605382f702a201d42fb80550796106c12480968797015405382f702a201d42fb84d521b219ec33e875f0e9619943298097082e496405a8d2282bb17ec2ff8119062204ac2fb9247099a13c417b83cb1a76467469a84af0f7a0572278c03d0bf617fc18885bb0b5e291467643cb807a17ec2ff831109e2054403a80a700aa106c04b86510ebe1bdc2fd85ff0622057433782e3083601541e5466f883601548ad8dca89e337ec2578cf6899b016c2fb8bf520e648c21e5c5fb0bfe0c4427883cb235633ca1e5c2f7079605742c78de4879717dc6f687ab1bf507862fd85ff0622016c2fb8c031a2e33444d08d7700aa05746b781e1007a135427982e30b5e16e4243805b180600f48d28d5883c301540a88075187e026c04b86510ebe1bdc6db8c8f08fa45720aec15100ea17dc2dd85af095e07846a08b1505420454439815f02ba133404b91f30e510c3602d85f918522ffc5fa857105724a32095c23702550b8e1d7806c825704640958d49057235942ff85fb0622338417b82e285cb16dc2d783af07720c32171c5f9154d04ae08c815100ea17fc2fb85fb0bf20c440958d131a2e332c15c82f7014e1ecc5528aa3079212bc04b8d350493193426a876f09ae19dc0b4412b8bf617fc08c8311025617dc2fc805505c6135492386d705720f2c520803d0dba29f4674866f05ca234412488da91a317e455283c7153e10042198cdb0b1a2a741c78cf10a8a337a337c5bb0b5e17e420b83c911a2337a172c05502a201d404b8db70c9e194464087710ebe11f4337869f0dee0b9466f4a7d8bf20bdc55283c7153e10cc0364a4180b617dc2fc8bf5183e464417b8aa515460f1c1e48a9f1b6e10042198bed181e2a7423e838f18250f2e08c812b00aa0b8c2fd85ff062217dc26a92470dae0ae402d8c0319a235b401e86dd14820f2c53e815d1ab2477c8d28c8e94fb17e455283c7153e10042198d5f0b1a2a741c79236948316ec2d785f9082e0f246b188d1954a11f415091e08797016c601805502a201d404b8db70c9e194464787710ebe11f4337869f0dee358c172c3cb05ca0dda36bc5f709aa135c2fd85ff0622016c2fc8bff1a7e33346a682f7014e1b7436b8aa5078e0f2454f9277080210cc6a38d45071e2a7236ec03d0b7616bc6a082a101ea01a236bc15100ea16ec2d781690cfa1d2c3298097079249f48ec847d05411ace329809685c701542fd85ff02320c440a880750bf21acc923803d14820ae453e88d1095e33b417b80a7154a0f2404b86530e961b5c17186dd234a) (q (ReplayFast.packedGroup 6 0xbe2610c4e702c9307e84486228437087410d860c9837008c1b54c178e0a195c31a86fd00c6001c1bb40cfa32e033a609c68307c60d12603c0a9180d303e23280d0981742840d54c0789ce300e382911697ff468490a812897fb185c3114919814607dc48c4bf9a10a06ca5fac31906f12fc6201808a97db053c05a91a0844700c403e421f8446182c10f4be986420ea41b64be5a11246825dcc52903592b7e200808a95a30c841b64ab1a2864682552c327064a170a551c047043a101404546878d0e1a82468c09d006607ec4684a9f8762133253ec64300f92916347908901dd29060f9861c939b177415049bb8bba0a6a4d0d14301dd25b68b18378923300a403e48d180e64512073c07301cd09e60398278907b0154874462980aa18a2313c0570c4d120e24184848eeb0ca4843477380ee476a3b8c07924911dbe03c907689a31084268476780ae46da3afc0732409162612085888eb7171484947578bf2427a32fc1490cbd1d360a4924c8e9705249104749882245b23a1c07323ad1d0602581aa8e7f0e7c847406380a2018a02fc05100bd0186028806080cb014403241bb80aa06ea040c0730101078e03b81e2825301d4094412d80ea04b21bdc05706f50de602b837880fb01cc03e43cf80f20f3a1bbc05706ed0dfe02b837e86fb015c1be41bf80aa06fa0e1c055038506f602a81bc838301540e040ef80a603ba075c05301d503b602980ec879b01e41e643d180f20f4203fc07300fd079e03b81e687a701e41e941e580ee079239dc5c521051cd63b3873e8dff1d9c37f46978ece1a5a397c7670e691aae3b986aa8c3f1d7c30f471f8ebe1c7a343c75f0d0d19763af865c8e0b1dbc91e46e78ede1c12372c6e70dc91b1637386c48d631b9c358469b8dce1a6a381c72f0e051cde3ab87488e5b1d5c3a047018eae1c02395c7570e6d168e3ba85a282f31dd40bc47298eea1d0a391c7750e751b6e36d872c8e431b6c39147138db61c4a378c6db0de11c56395874c888b1d2c22246eb8e961ca2342c74b0e4119f63a5867c8c371dc430d46838ee21baa312c7710d09168e3ad85a2888b1c5422241798d0605e200bc625002d188e31180168c3f187c00b461b8c36005a3dfc05521c91ef605a805321c5049e0a381268f67174c86247ab8baa43222fac5c50be91d5602790788a5f171c29742c78bf20b1a2f6c5c50bd911be2e4846e897317dc25c44bb8bee12ea25bc5f7096d14b62e3852c8a6b171c29a45318b8e14c2299c5c70a6511ce2e4847288db172423644718b9211c22f7c5c50bdd17ce2e285f28be317142f842cd8bf20b32164c5f905910b162fc82c48e330f14124470d80b6468a383c113241d1bde02d8c288dbb016c60f46d980b6306a36bc05b182d1b5602d8c128d6b016c60746af80b6300a34fc05b17fd1a4602d8bfc8d1b016c5fc468980b62fd2336c05b17d9199e02d8be48ccb016c5f8466180b6302a329c5790c19049e03a81268ca31854306464d8d8619263ab86ae8c3b029c17b82508793184c16a905882c7029c0b143138e561b62185c68d0ebe1b5213fc3130c0a0c2a124c22f012d081636d870c825701040344119807e0812074c76f0cd9039e04e90e503ee192204bc119012e0b8c31981b5017204748d640978232039c07491bf1b3e046409191e919ae319c07e812b1ab6029c6cc807900b6302c8d4814900a60f246ce806d20da0ebc1c5861d1b26365c04b831b223d03a6095811901d2359467091bf014e0bdc0da8c9718de02bc02d8c17235a03ec0298ce1238a47f2074c0e7023246fc08c812b049246b407d864d02aa014c8d485f70bf204d4056806d0716187413f80e90cce1d2c32986f90ca241b41d78cdb19be0c6c1bb461d847618741d7913484ff04640958249235a03ec326815500a601e43488119235201b4029812b046606d409185af0b72318411d8c9f04fe09dc32f8667090e1d2c1d786530ca1193603c812b0bf617fc1888119036a320464782f70c9a1a7c11d925a8c9b08cc3df823b0e0d09260da805b180646445f68bf502aa0bdc8df8be9015e03f402d81b517da014c8fe40e7825604640da812300b6039c8f48c0b1b32356c8d491bf0b72367c66b8c6701fa016c6058149049216bc03683c909e236721e4c0a700f21ad427391190c99039e08c81b5049216ec2d782a10bf617fc095831100b6169c2dc80e7182e34ac6b291c519c2325c8d491bf04f6029c17b91ad18de197c07d866108de375c3b78a490cee11940b58dad09ce41b46ea40e7823204ac0da85bb0b5e0a842fd85ff06223504091827f07921a248d680fb2352169c03680e7077217b415640e7836a092403c869f02aa19440da82490bee17e409a80ad01cd194603c8919012e35a40538ce481cf055432686510ede1d7c33b866501ce09ec68b8ccb2326058a34fc1b51902323c0a58691814e0bdc88a46899a82048c13f83c900f206d4124805b180646445f68bf502aa0bdc04b864d0ede19dc89382aa8cbf02bc07e80e6825708b409542e380b6301a095c119025636641158123036a16ec2d782a104fe350c2b882311b4d04ae1158119036a16ec2d782a1025608c42ff85fb05c60c3c34481b50bfe17f432f82548d1317dc2fc91470d110b8e09591ad022e0b8c34885ff23ed1a460da85af0b7201b4278c3af090d) (ReplayFast.packedGroup 6 0x4682902c3f320ce34ac1b451fd9a2e0da28fbc24705f947ce0aa927ea3df026c03f51ed806203428f4c65d0ce14786018809b18751c0e2de84708747178438183a28e9709ec3a5448b8bb2122a040c1fb01010c263b485e6860f0c2418351df82e206ea8edc1df209d18be31785e6a3b3184c27751d7872a4062806c39f201947561cb8395207d474e0ba883ca39f068413a91c9a16614626f0c5dd1bc1471e0e6883ca38b00d40fb8278a38349b434f51bf8e321b5a8ddc13304c20b1a865d0cb23c946de2cd826ea3671d8c86090aca06740c41cf9032a3631be48b2908922d6002c8d051ad8d8647e40eb51ab8a0214ba8b6c5bd0b62121a3b5d16d1c751c0e381876aa34715b42b585010a65467627b8510a337430413a4d27888e349a8ccc27b1add464e2be80890819463e35f8762a317066c8e850d9a1b2179a8c4c1a10a3130ee03f8c3b01a1461600a8005194945a61699168a30700bc03083450d0618da653cca700fd17be2eb82a50bdd309612c8c24a2f3092c17e4c9b8632326a8bac1cd039e39328b9d0b304d945c67868e3102063d3a8b7c447090d291652281c299af17e466b516d839a393a6b2c2d91ac945a6099813ea2c34304137515f83a2073c7bf515d802a0dfa8adc5010aad456631d86f9072a0ddc00380608c4f189c0de51578b7a17040c55155818a02ec09f515386320e3c1bb515182e206f28a7c46d01c1453601e806aa2970fec8a3c32307b112c62588134a28b0b4c3065141895e04b289fc4510662170a89bc4b3213944d60aa80eea267053c05a80fd17fd44be0af82fb0bcd449e16c8141228e05126b4c2cf1ad1447e3b187330a2144662fc82cf0c19445e2e685e0a22b111c848c5dd0b85350e30990908e3700fc03747178bae159c2f6459d867a1c5c234859d0b42145c859826e8e2f1c5c38d872b0d8a350a889c33d221f13e428844b7889e12dc6a5848a84e7443c39585130b32167c13985e2a21f1b0c3b482712217166c2f1453b847a14ea884c7510b2d441e3058141027e4406022808aa1bf140486f4d3b8a5e14b40278d3aa1ff17742404d35a14a1cbc69a826e9a8f13e46a38572a1f7160c27f8572a1eb0b642be808904490d761a6835d004943ce7d28fbb0ae23f12878c72f0ea543a6308873aa1cb1404871c3850aad17be30885eea1bf15742964eb583f63ad286dc1970a3143663b190c123c9433613790cb8d8a1db42f250c98b8e15ec30650b58a2642ce39586c2879717641e5509f8326424e12c918ea11f42948e84ebd83f207d475e5083878e15ca83dc4f90a2541e622484baa0ef00a402f50738c5a1642836c5010b8518c62e782830bca18c43b65069805201848ff8742a0b30b5c0a0500b85ae0c3a6ffc60b028137ee2e7825f05ba42d26f6c5d50be137a62ea86110be13796024808a91e7243447e833b11e5378607a844708da31b42434ddd8c0217ec0c4c1870312170a6ecc2d901150f4e20b831f06fe48a41e94c6d864231b26ebc41b063e14e41bf4dd58a720df26e8ccdb07c1372e08380ec899f136c2674dc9840e022a6e2d00b073640626e0c5191b7f416c2f1447b88a211ec19685c29b6f13e428b4db587ce0f947444db1997e15d26d6c5931b5718b43b44da7992e0dda6d2ce91020e39da6d0c60f0baa0aac2f84ca388220e54651837c9b3b00a41f3807e9b33012c0704d978ae20f3a607c039181d364e1ce84650945196e1ce84650cb60182160c2c105e5196e32d80d09b13031409a4a7d94fa18da6c2c053221d36060278529036135ee02780249aef141c2ed85c29ae705cc0fa81e29adf05248a080ec9adb42943704d6985d609841624d65811205126b1c4f70a25357e308860c9ab70d542394d598c1e1cea6aac5610e75354e23685bd0a59353e22486ca9a9b10cc2794d4b86520e226a3c5111a8b1cbc3a34d4384e20dc62cf851686cf0d9c00e83709a8318b42cb4d3f80920fec69dc32306d134d62cf85109a6711242384d2f80e601dc6684d2b889211ba693c35f08e1348e2ee829c9a3f0d6423943258b7a14bc296804f064a0da268bc44708dd1aa639486a89a270d7c29944b989a612e2368c6d1214a4792683c5dd01ea0a72680c33508d933de2ee80f5090933ce282802499e31d8c2f24ced8b8e194a674c44908d9339606f847099c31414281802499bf04cc66dc44f0971335e168860c85f7440417d4cd581b611ba668c24703fd33361ac846c9997096c15f4cc380f201dc65e4cbf8eca1d1a65ec4f90aed32ee02a86fb22ca43b48b5800d037932d603c841b0e0932ce00c81aa995f0f741f08323081932a602581b0994f190c37a4ca586f2328e1eb8062993f171c0d84c9b805e0e441bc8c9787ae018264ac57d081530fe03e8c3f02c9324e0219078991f044c07c4c8b889e134c25b4c89813e00d41f78080990b02240a04c81805a018a63ec50b0b850cae196832b0b8531ee37e837698e71bac2674c6f888e11b25f8c21917e131b61d4838898cf14a42b64307860e1832630d1ff00fd317685982f898b704548e1801900d1315601f91068d0f0c1430641a582e6078c34381a498a3111c3654c4b89ce10c2622c31906ed31060b2807f187f190c33c4c3b8cba1912074c0e9025130e628f85c29867096c15d4c2f87de01fa614c19d17d9309613690c10dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x173c2e68a96a6ff10ac21689eaa6fb13fc2c18574a6f7131450149fb93f6289a9bcc42b0b2127ee26284bd13f54dde9b882c6a6eb0b4c9b8802526e704bc3ab537184ce09a4012536f8a0a062a528cf4f05ee3e22527ca5121f6293a52fc4c5097a297a9b6c3e108154dae12382f8a6af4d5c4ce536981a243e40b2535fa6be112409984bb08da0d7c9b3c32307b54d962e385f904ce14142e1536398a210f2427c49d093242c442752538bba494a9b0c0db028942fe21f85a1217d4d7e637835f265141ce2149072a6bb064c136535ba5ba14b2924c0cb24914a5e25e8b8ea28b15e494b4b858b8e15e48a24b55970a13045aa4d278196349a992c1dd264942fe85f847094c329e42608a60a6b342140d553578982261a9aac24705a61ab4101807b02894d4e0cd889aa6a306846e0846704e54d3e0c992d0a69b16042c9534b898612f45c553498bf200941339232a5af35a417592d6a68f0d7c2365345897a2ef29a1c447251d4d062e78a98a67f0d7c637533da0ba1d8c2cf86be9b8306846e091892677166c8b9528da51a179a5d6cbad098a12f45b34bad975a13045b8533985b618aa99bc0db08e54cd68598d62a64717e49914b63898a12f45b153338342066c44a533183424c4a997d32f098212f45b9532f975e13145b4532d8bb614242e14bb5976a12f45e3532b8342066c44e4a1793fa130450b53278b7a16cc9935329a65212f42628b6aa6532dd42608bb096db2db42608baa912706844495327838e1562992c2db05914c8e1308cb8a64311b419a8dbea63f416c2f0531d889211b46958323263701341b55319819642b298bc33501964c4a98ac193123d4c4e96f8db6a16b42d413a531184c24c3e17882c4a61b029c8e3530b819634aa984cbc9098a2dea983c449260b013c025847097132e242608b58a6072e3c2608b5ea60317142fc82610bae170a535ca6b097a29b297fc98f097a264297ec19303f918ae31585e2a5f72e3c25e8b989b7f36fc887495983422562445c1a10336222a97cc4bf098e2d8a97bc4bf098e2daa678c2590eba33c297ac19720b94bce25f84c3142d2d8625f84c709862d82978c4bf09862ec2977c19312190a961308d6905d6175c15292ed84660a6a975c19b113d4ba63918760a5cf13dc2e6905ca5cb09642e885a2a5c7123c5114cf38a6a14bc1b18cf2a5c3066c44852dfa16609d296ec5bf0ead4b6e22790fea0db177483652d983424b169629054a31f068412c918f0bc94b5e1199252890317641c28480a5ab17342f152d383424b4612c826ca59f0b3c13082eb058d4b368598270a597090411052c98336358a963c32907b54b1612c918ea5871404960c5d90b850cbe19783e0a57f0fcc236844b08920f8259fd05308da11bc19180d7004921364268b3f093e21d2426c499093a213295ec36119c94aee16a8d5ea4db0b7493652b9a34614d295bc0cb23c94ad60918ccaa567445c51852b1897a2c12957c2db05014ab612c8270a5570d5c8c952a9819a09ba953d1930482108c92152a58b8a183c30652a386620f82950c33523254a7e2ec8480a53b17642ac529b89262cf294cc48f09262d0294bc35721bd4a5625e8a1ca5271d143a88590a52313e4928528f8baa12027f5c6bd04d93d6e7f38f5b09be3faa34cc69905f94a368cd8762a5170094134928988a6170a93bc4f924ee444a942c5bd01ee03226b6cd6d05f94a0e27c830c9b8b371472c5281803a06c293ec5a50c1949ee0cd8272a4f308ac1884d5f8b8a357a857cccb215e474293bcd450aed49d62c18ba2a4e70d5c2995271809e1032937c6c504dd46ce8d99054a4db0bec82a526b86c6499e0d48532a4b30d8c2065249831a09d26b7c0531add485e36291e499d70eb42ac856499cf339c26d84e719d547be2e789ce9bdf41544e74ce799ce137c6f75159891a123c4fa51458bf24512897c49d225d30fe04d8c3e81cf015407351418136485a88ac0a522b137560509282899f104c2674ca3814a328a040c033010133160a991409973172488a4cb7883e3752617c09f185d1dc620d87708edf105c3b744d182b213423afc0290ebd060e0c19248995b00c48f74c8f817e323a32fc0530cbd1d0e04c8742995701d42fb80791972426c65b8077195a08cc6558237198a16dc2d79258a4cb183c6f65263855237a292fd25f011549861ee83db08920c8c238525f803a0f6a313c5390c4d497603a80771995496e30184eaa4b314e42ac87e6a4af068410052558ab617b2929c261053549460cd8512a49f065c6b1524d8e661a52925c01f003206c2924c2890395491e0bd81caa48b16fc2ab52438b2e36ac2f352418146189a8eac5c1053d43f687e8060a30b0c641bd4627a30a189a80ac17503853f5e80a90210ae23f5a819cb4b0b062d3a39fd0331cde1cfc7385033a3aa40ca478c33f067a23c2916c029245948f628c923ba1e2164a258c0c7096148e688180eca46f00f483f523582fa06ba919c5c3154a48c62848024a45f15141c4522d813229f402f522b89661352913c0bf2385489605b828b191d48862ec8552a43f0e641f78035013e104418c91530dea4594341871106861244218521d80860edc035511f8b9a13dc88f85e2a43314e40de5217806231028e3c171238d48560658d16a42718ac2f3520f8c1e13ca903c149015e) (ReplayFast.packedGroup 6 0x32c06f8a351a0200941ea84c5131534060d082710d861cac6808db6a5eb131450249a5897a2692930c47102860fec93047ff8ffe2f443ff89af27fe13e497a81a120ba4cee99d8512a7ff1ffc1528bd2a66317642e192318a0e48c297aca270fff12f43ff487189f24bd23ffd40728064ffc85884472822504c24e8d1708da1ffc43880cb066a4cc2a09d403177e5044a01940709f2224c184c3090a25503e4d38a830b9e503aa08d3ff2162500ca0389431436205424e88ad032e2eaaa07c1a1278950362618908a81735dc9969374a2e745cc6db5409848e414427282fca80f12f4152940585a61d5c0998bc097f3013c5fc53ff89864ffaa01c2d327f94ffe9ff9296a803065c48a53ff974e13e44cd93ff27e604cc9678a770b9e4bd448a53ffa52e130c1698133212a0774587899b174e28540d093dea7e70a945e984c327e54ff60998756a7ef1aac36f53f3854a2ea29efd3e120990c26395830897572eac2f34cf18b9e33c29ebc46108c64c4a9e2c5e11757416c83d4a17897e2eaa152ca17054a0c0c5e45357848a01740ed4a17854a2f449e293b5054a2d4c9ab93f1142d4f162ea93b509f20a942e2830325e242c42238c6f18a24af42378335069e035c9eb813726924e7c9e280f90e2e180c88787310e661ca43a885730b220f142118408933b267425f8990a47748ec83d52f1a5e22e629b9c2d326e54e4e48084c1122d4bae0428144a55304cc16983d527be4dc25cec4c31739145e12c92a8854b0a9418185170c224a5c9fb932887fb068497542a58a2e498c15286110b8a0b4c099844f223212ec3ab825704d203e49f983f907fa31bc0a182ed01960b240ee93fb04de1b0c32484c327254fee2618a149127066c44953f9824604fa9fbc5c50baa31442238c6f257a17b468b834f0ace035c9a453f5a16649429f9c5d5258e121a975d2eb12994fc60d09316a7df042c13a45178a2e4fb618193b5097a2eda98bcc6f262e345a28bd3b50a2e42c494b4517a7da4ed425e8516a7af0b4c63780df27ae1d5a28bcbbf134e21cc27c824702be287c0d082fd0dbe1ccc28b84c3066a31bc5c753eda76a12f458a52ff89864bfa9f5c19b27a94f869f0907aa7d3160c51853b585a604cc9da844f27cf12ec1ed801d011605029dac13305a6113c25d83d50eae4ed49b853e5854e17c29f1c1a1231208049f0c6b10e714f7e06c808502854f7626184bd170d4f6e0cb87eea7b34af49ebc34f26e14f5696890b320f54f4e12c93d183424f3e8b9907a92bf257c2cb53bf848e41449df82f8a1e343c42cb53b984aa2ba4583896b107623849dc805d032e38b29aac4c314212ece5d989a30a321cbc9aa53cd89fe17442c193cb837214f29e4c355266d4f1e19a8c6ea0f304cc83c53c589aa12129e1c13f0282011407053c189362cda9dfc62d0dc54ef624a89f0a777092c92153b9848e091447053b788a20e0419948e3848e0914471535f848a165a9adc2450b254b7622885c2a14310ac69dc24524852d56024814286070c0c9af82d316aa4d6c09990a10eae16d496e8d3aa713064c48e52dd8c0617b25aac2d327122d5409992dd0eae170425d83db003a0c8c60591070a652d565aa938986060b4c2e38579170a17a49ad813325ba4ed4605853306a2113c9c453b5810a05029add35b26be4a5e2619296a767092c2c953b1848e164a9d7c2d3026609843ab53ad84963fa29d0c4c3174d4d6e181935f26b618445c293968e9f1c8c3a7535ba6be4d6c9cbd3a1173134ee96e93971a754e7e2c18bcca6b70c0c5c2939f17a242842ad85eb04aa16344d78bcd275a160c7f750a18af20b4c9ad836321414eb6123824511c94e7e09992f1273d4eae2c69004a753180c18a53a7898613144fc53a39416131c4fe4b7396e6130c2628b5c96e72e5c2638b7286070c0c9af93a3274b130c5afc4c516bd4e8e9cf93a1898e2dd29cfd35f173134ee69d832509754e763b4872d0a794bee28092faa72f1d5c9ad826704d20d72871c5d921c51a8611d92208c3f05cc30f86a121854e2e3018534a70f140429852fb870a48824e6c0f51399494e175925296c3006c011836896ab4d7c5a9cb6116aa131425e8b52a0db171c8364b2b9656131459950a185a64b742bc852d0a5e0d448509374a4b34e5c4284f5b891e124c24b884a9b6336c42f14a79897e130c53c430385a64bec96e857906060d5c2998c0b010a012c0a14303a5f60b4c96e857926be0c0c22784bb087a0c1460585331a7e0502182c579010a4962181d2f10af20b4c97d92dd2732302c299938b06a205042008b8527324e1c182830326be13545cc8915133609147ad539ba70628529ccc579003a02141b1936ca70712fc50f4baf975e4e0a9cbc491092a2d0a317c62f1732126459c5395973212744365393922a266c97ec24525f94e4612281fca5f704cc9af92f102664bea9c7ca8b091a296a979d2f3142918be2478493168911a63178468a71b09642e78280a71718545c24baf898612fc5d75047a08e2c129c4c5f926e2170a9c3c2d326ed4e0e9c18b96a2b3090c17c49f5a2b227d4512848d142545669c39159093227b29c3c9f10926282a823c49915d12c46536849314ad21de26184bf1621214643b8851091a21aa2d0c5a121993dae81f8f6b09be411a9c2d37105894e0e25e8b8ca703)) (q (ReplayFast.packedGroup 6 0x9cc42793af04c2099c449860f097e118488787330ea22c5485ad051084613ca6dbc4f904ce0b4c2fc8ba9254a183c2798403028a28540658caf834242d24a1ccaf0811213e13982671286213c3658db71306127c858880a9b6f09cc4a1884f04ce1b2c6db8b4f093e42c444050c5888e4c826dbc2670d964fc44fb849f21622072427c84f276a2da26d0cdb7132d2da6647899a909f2da44278a7e9a9f10cc276484f96d2213c25f8a8327a6287a5d9c4611b7d1fee5d98493092e1fea5d9c97b093e1ff24a1c94313472f844d18a3496ff0fd43064b6985a604cc5bf87569287250c5d982669287250c1338b69132e2d346db4b6984ce2d34647894112a609645b4494384ce250c5d9d0b11b411b2e6a786ca9287099c1398b4d1766250c1338b4d270606849eb4bb3909e2e9a403c5d90aa90b1e24a880684e7099c16985f9058e172413986130c1a2ecc2bf4defa39209b25d9c2c7060609ca4d1c9bf27a62a6a181c5f904ce17241698613218a1832139c2c71bde17042da826904c211bc23680db01be0c0c5d982c7231e37bc2e0846d08de268c181834b07b649841394bb386d60c84501c0f9090d268e163918f1bde17042368303066a2ecc2f387630e66443c501427381964acc13981a11313262426089a29bdf463c1638def25b211cc19a85e70ec61ccc887851923124d4a96cc2c701be4b6416985c90bf2111c2ee8cb908da3e5c19392e18a16062498752d9858e463c6f785e725661d8c860921512b14ace2f3905b8ec61ccc9e3910e9bdf463c163905b1bdd280e50d84c11405416e5198d1709f24dcc2e485f901be111c2ee846d066a48cc288905b256537be5198def280649e26f7d18f0bbe0b1c13394030d9637bc3b18733221e0cd423980db055e4a562b6901c8d970d5421986cb089613cc30183e1080d49e650384c1143d2566137827504b225627cdc1dd1f35498609984baa40707ec916518fa31e0b1c5f08d17088e032c2368a35066a4cac989518f84ce0b4c2fc92a50afe183c16390c598de0ffc2794fa187b612ea7cdc3c50aed3e5e2fc940a9ef70ad414f4ecf9ef63e6c2b88fa0977b099c5c6c61305a635a4175927896cf12fc2638b668fff130447e42c7a76a0b1c5de87ff171936de25f89a299bf12fc50d47ff8ffe323e25f89a68fff13e43ff9382977b2e9c4cd84f90ffe28525c6c4bf14364d444d147ff83420c222cec33f0ffd0b1e163859d17192ece2e082d302664f9a5c6c267169a29425bfc2690b820b4c09984bb25524f0a2cec26705a617e4952857f04ce2d3453f82670c1e2d3416985f9254a095c43484f308060514065939b16be4f442ce4b69942a2d7e9e781a125c1250e25f8bbe909f28549e98a76858f099c1638943109e2d362698cde9287099c16985f90afe4a92163c2c712852cee5408ba494a32ea425f8bc092fb184c27949439752224e25f9404858f0b4c133860f058e0bb423dd27905890b1ea01847b058d150625f8b3a88f7099c0d685f905a6095430792a508f610cc20183ff028a032c2a0859d897e250c4be88930b39150625f8541067a2cf22a0cecf1f2d11ee2798266858f099c3079265058e0a9c12a81ad133621a4279842300e24ee452893be858f099c30785d50bda49942fc82d3254a17145a682c7058a21a427784f30846100c11581ef028a323c23d845126ea012c4cd854114a32c3ca008a50969b099c30782db09e6108c4cd8541a77e2c3a23dc5c3090e11ec2a08388950312fc5de4a7fa4062efa4c5c9a31766068450d487f8ba6183c86248698c1e3532427c84f097e13045ae484f971a131c5b447ff867a2cba181c5c127b1099e13383031792099c9f642a5898a2de2133c84f17a2213c3ff826904ce095c2e0898b054a21a4237846d0196036c06f833510fe36dc4008025093e0d2c4bf487f93161ffc2e0886908de037c06d846d054a213c133881726ea127c1a589f090d321a443f82a5854a213c5e949a5869e11b24c5c9a513164fcc42787ff04c2095c53f81a1150229b423084631b6d2a0627c85cf20b929fe42789ae934b2d7c9f9498b90d24fcc43fc84f0ffe09844d781a1258a2a32434ca27109f1ffc13482670b820a944c58869134a11bc23680db01be21fc427834b26e121fe43f802509360d2c5a649a590d2262c3ff8261134a2a045bf84bd14fe4b644d14b7f84c2095c2e082d3026612ec93080cb26824332540c98b054a4d144c582a510d21ffc13482670b820b4c09984bb24c2037c01284c507aa2dfa4d2c98b134a1ffc4c5886904d2099c2e082d3026612ec93080df004a0f549bd49a5897a286a434c98b0ffe17049f989a5093a123c434934b098a04cc25d92a916b526963ff826127e6262c9a089a5098629cc8c78996934b4d544c5c7ff04c209a413382570b82262c540929527aa42c49ff8499093a11bc23680cb01be0cd46db89a50ff536de0d092cd1b6d4ffe25e940ea7ab2a0494b529593162d7e3ff8261129a273c2e78871116d2a063ff82670b820b4c09984bb1502498406f8b3e950304cc3ff85c10976262c9fd8a81093a123c43692a916bd2a061308a811a03130c4cd4a818342130c9628a76934b0d2c012498b9a02262c3ff8261054a26940d084bd27aa2a02680c2a5252a262e9f987ff04d2099c12b85c1054a0b4c09984bb24c2) (q (ReplayFast.packedGroup 6 0x24e649c89cb0326255a49cc19b032e24e2a1bc02d286d510601680608d7305a433e86b89e1b3c3408781031e393c36a208e169c27384c0878f0ca88304147264e139c62041470953bf83a24efaa1fd085195150f605a8128a87712cc8a35223a4460942a1cc27b01d950de0e9805ea86b18ec34284a2a8670c7c20b8378a86300a403042bd84be0af2a17c07700ea3a6a449c0230042224a378d0d509e5192e378864aa85b01040d881ab0af614b2610c0a9184150ae01f80e0a84f003c00a883c87e30fc41014c4b8726312a99ec05300aa0a1260fc2851002014c60f533b81ea047a0d9c1b30b324cea0d9d33d0bc50576027815d036503ce079848690030a04142815523411ff6a138801091e1ff2a14c999135a12444045427893a125c4c85425899604a48948726a847414c236542188a6121a949c2a304fd15ce9498572a83f183c2f6541d8a724042a0dc57d04a949a60289268a833152c6365375805602c4050812926ea0182a0bc41d22a550562089152a827105c18f8376a82302c40a38128a81f13740a68dd48cb700ac32d540b82ae03baa03c46506853c360818f0ca80b028c03153ff86b215ec86f53f38c7601829f8c41f02e225b26d5cdab0bc54fb671b85391ca94f9e12f82dd05014f962bd87030a654f661ac8ce8a22b104488a520781fa481a64ac089192949ae2be926a9a2715e46894081813a02029ebc60f09dd4f561d684388447026c11153558af64d5292ac5d70c1e4f92558c1011561466602a9198a27b014c89e51b180a646c261dc0311875174e2e99254a7a711941a3496d8a7225b490c53c1873600bc03053bf8d1e18ec6d3c05f000a06f23a6c103222a0e54844874d0026000c6d34d6d9ada47929dcd0a3109d4ed60268368a53307ac16442fb85f6178a59ad299166a12645ca53a584a608a29cbc04300dd4e3e07b922ca6432ccc5cb4d238b82348a064c5b30b6a032257cd32115f2131c58153838a6a14bc2818368a6f716fc2d8829ca6eb44a431b4b2d85ae0512595cb2b0986131c5964a5b8bb6155a50dca5b14351136224844d02694dce1ef8096a6ab14140d3852ea6a705140a080b91b3104c609880d302854ce613281349f1f47240124a9b95362ca2528cc931cb23e3c52881cf1f7d4b762ee92dc939b4ce44e6535181b613bc09e84b108dd4d2e26288a8a68b077c0fe534189a613ba66dc4d319b54c8625f84c115ed4c4e4538499115d33fe3578cff0ccd4c3e06d8d2aa57b131c454528983ea0be2566c353089611c255bcab7159a130455c4ab7897a131455b4fd3888e4af27bcc5d925113ad67e98eb51ef14c0e9d29396a5e3130c48a529b8bee4a6a970c6af012e470434652d9919a131c467496f92d6130c4b7429b8536273415a52b385ba273a94dcb332123113c8485297964e1832782c24303b533fe11a8cff03ee1a7a617c035185d3b8e05f80f89967007c6594b27964e050276ec32300492aae5558aaf09262b02555c48f155538761ef8503064614ca707ce1d1dc6383c0818edc906720cc247882e9c3b38a470e81091e0938a607e80ff1c51470611a91c0a4b315c40f1522d8712121a588cd11012d296e588849914b52a6e57282dd1535472622b81311f41463e12f89dc94b7295452b848f14b5457e0168ca2a08f176c59985c2817b02f44524ae385ba2b8a7cbc02b00c13b1605781491b0938be0af86cc9b83232446d82dd11dd232e4658e2f22be3dca6d0c19303a92aae24c8aaa99ef064c8e84cdfa52e4bc2647c28b090d2e5e2ee928892f725fc247897a9667098c5994adf80922b7a4c0c981135a12344cc4b3ba1620ad2465cb3b11952cce132802490932e5c424849d16652e5e24b848f10952da622484bb026e34aa428d25910a24f045cb4b5f826212ea59dc1d3039a38da589ce5b1fda07447e14af386ba177422982650b852bb6829802501ae11ba4c5c62f13152a0607a8cf7091211441c4440981121022528ce59245a3b1250dd38f14e928465088af3161a123458c4a11a08e124c2478aec93172d445d4848d17a5256616e883691973e9c8af8e42912709ac552484f809a038205ed1d1119502ee05d80bd0b8512e609884570971206e16e8c248a834a6c5c7447b90e6125459e4303a5ee4c0a163c84f177a099c139884f0c2613cc2198303058e2d3423d854109262e9a23dc2670c260c0c169881b09262854176847b04ae2d7a40dc2670c262d34279843306060b4c176847b04ae4e6c9e88982858f099c139884f06062d344498b3b04ce184c5a684f308660c0c16985f9254a498c201814501960bb418882410a82206c4ac82c7132d25660d089590d861cac8fc9189067a0e740ed89109037284424a881a8a83150459a489384ce09cc4278b4d060629441338613169a13cc219830305a6498c176831104560b1412b939b16be4f444c184951015213e42788930b920b4c13085f91a2e111c2ee8cb901be11b47cb834f25c1224e42793af11263684139884f1126262c5d393af1b82337a4c5c84f275e17744498ba716262a04123826126e609cc133860f0be20a9c0d6825508c212fc4c58a1b01c206840268f80962712fc5894893909e09cc4498b6913364ebc6474b69a75e2da49c18dc188c237026dbc4bf16292da627c8a15034241742cd93ce9127213c9d78b691b6e) (ReplayFast.packedGroup 6 0x459437e8e831cfa43b431f876704ee52e48b594b701f6326c0308e7b1d12009c0a3814d029639e47498e87017e11fc23b8301210a0b045528024a973028473d54b79dc652d673c81471cf5316e74a947b0762316c745547ba96201c262dcc931d1201dc02a8539083e0c6473d8e8518b60454743807107160ee41bc947b1d1d52ce00e907ea963045474254af8a720c6420f837e834705cc0fa81a321861b448f146b98c3a0bdc0a586b89eb7084c56f4851875248ba424c85110923d6c24f849910c52b865918ae105ba2a5aa56ca9316420b7456e49599056256442254ab937e26bc247899a9daf041c086810f1dad467e050919ea8531ff4a1454a9981a51cc60a464f8b8e193aa53c01d0711529603b913ca947052407654a1809e0dba834c09920d151ce02485c70b9251caa4fc0fb056951ce1919472a93b171415a8c62a93713c46f85499983a525e2788be6a92b17141568d8aa8d70124a3554939b0a46c40098376a9233e447e181cf1cb5523e4e4895503422a12a46ca7715960b74587548b914a222c4735489808601b2960c4472581521e1d3852ca05f091c81750a7a0aa429c827548586b231ba830c57d20c1520e2e3857b1a8551fe8b29412a48b16d4922547da2ca0de2a3dc6fd217133ce2bc8cf2a35b46b413854358af214b2381c35f0e06344a937d10f1b7e1ce42cd926ea69b089c1158228a63f4c7c887533381b63592933c57b06ca499a98ac505034e344a95fc35f23264afc64a529d867e443a8f6cc2323da379a3a1d1ff0e85378e1ca839b1bc637328f6c3951b991afe1d8848686e30dc435f5093814a028c6b3417782e205dc13641bf82e2073c0df4df98b8e17142b68d8a99c7173c8494cd9915e28840cb894498774ccc98a89a889e3118c278486b8b3e09b2390c061234e05b2278c86b019613c408d872101ea172453b47218b92285439085c50b922ea2390c25910d6032c278811b04ee171409082ad0e4230ec66c80e30b9e178c3b487610c5a1b1c142828305b618043048311048206dc2d485a519c636449a685589b23171c2e2856499c7138c6774cd98b922e6261dc7210b9230ec5cc85c70b8a338c66c8cd319dd336667185c70b8a13746fc8cd3875a15b261dc86b019613c423e811a8e4321ac06584f10236180427784d70b8e171423e87210ada13c443580fb19de308c6e6802b01420e5c61ad43500c11c8643580cb09e2046c07a85c502420ab430084ef08fa13cc26b80fb0716128c342863b0e4233bc611802b01420182390c5c70b52182430085c50aca1c84188822d17d308c494e47218b8e16a42d285c5047a08e467544f190d603ec27884650e422fa46c58db9022a43546508de7240e05248a1867b18412fa643584f108ca16942d5866f07620edc6c88d7c8e43171c2d285c90b56334c6778cd9022a010c5f4848689e321ac2e385a50b8a16ac2788cd319de045424383b10ad913c6a3d84f128fa21ac2738721022a362c6c183b90cdd1c86a3e84e710d603ec2d285ab090e1c8430c866f189a379c650809b086e02bc1f18c3a8e430ec41d78de68cdf171c2e2856c89e321ac07d866f09e2343467e8115190602bc90386630cd643dc390947f0c3247b461a547f87160ee425184e71a1113c643580fb0b4a16ac266838b28fe362c08a8ca1240e19ac39084a309ce13c46f3547f899a01048a4827d10d603ec1c583b728fe04546be8d831afe139c20884a322a65206891871ca8ff16942d584868cdf16942d58cd319de331c08a80410cdd51ee30084d709e651eca3f8cef2292331aa3fc86b01f651fc266861900da33f461a8027022a026c9b48c82a8f7180427984d710d6171c2e2803728f651fc30c856d01f6362c626811501364da4650547f90d603ec1c583b90946362c38e8115033a481c650547b8b8e171467783b90ad921aea3d886aa8fb171c2e48b911216066c50552cf82664b3aa3dc10d0216032c2e2947b056a334aa3dcb2d21d62fca435d47b0b8a1724231886aa8f71724a3d8463102551ee2e4947b08c651743f9547b8b8e1724432c46310c951e61eb9412a8ef0fdc21c46e98dd20d1a6f1cdb9009e51aa673c6431959338e6738de319c551d689186e89bc713742738de2a8e70fec1b75471874e0eb46dc4ca7813e504c1f38ca6a8df308c1d48c0ca8db02949e042fb8b9e0beaa35c5c70b922b42a34c5db0541519e12d81df057d201e403929d28cb0e142b653cb8ba24f2a6d8c4ff0b0636c2a31d1fb1b41518639186bca5970b7482782f903ba4b2a9f0d3e126894f7e0ef93dea8bf06840d942cb83da0b2a60dc01b183551760cd81b2a64315ec29750f18852165a7d9d321004938ce87885188ed73ddc3b58e329eef3ddc0e881cf1f153dde7bb81d31f65516e2ff85fd04424b82517c94913b6077c5174ffb882210547fd545980a2028c35948d185ee2342a2bc17b19515156a1b81d32445514e22385dd01ea121aa28c5f70c194da6057814926d1513e01e808aa89b011c045544b96220c8c04b5113a226124c98f54499a2e013423654478b9e178aa22c5790a6944061fb910086670f541994627883e189a9f3c09900c542e60a580a90cad40ee2e881b927cd40be82782dd21713f1e7e3902f0a7240eaa21c4d307b922d649688b503422272515c193032e28aa6d5cdab0b2d)))) (q (q (ReplayFast.packedGroup 6 0x3a0c7438e811cfe540415c805501823a2c23e8e931ba23a3466284192239030623a8e97047639fc11b8e8102ea00641188e830caa3a5402a80bf1cf208f474382b92a02030416694b500ea030c056801f185a30aca7f8375025a19d433986a50d661dcc20e81f31d2606bc23f8c3886eb006423a8e97047639fc1188e830caa08dc74085511d0a05d40de91a51c020154a8094b5017e39e403a84a518b618dc904841708220dd47468e8f2872419ca844c5b894a11d474b8231047a030405f8237059a39e47438e8105720064741823b1cfe1954a7f8e8502ea3a548d28e010042007c8be86830ee6079c0f981af07c214342948e8d1d120c7c1e38391005e0d1232ac1d1296238022a8c4751d2e08ec73f8055017e39e411e8e87046e3a0415c82311d065404a5a8075015a008434591b5225245ac096841720c911d68ae86551d0608b473f8055017e39e41158e81296a01d423a920918b615428aec0bf1cf21954741822f1d0e08ac74082b9045a39fc0ba94b5015a00848be912903ce04b42b89065894a0f8474646558caa39fc74280c10186007c149854303951956a679501296a02fc73c80750042419474984210caa38048ae8e8b238e14dc90cd4e30711471e8ae8e8b2a02471c73e94e309994576a808539238e39f42c794d11d1d1956a5a8055017e39e403a916b22ca195487694b91d1614e48ae9218a97352d405f8e7900ea030c0608021185a30ac8c3838b210e3a528c3d18724d214dc017950aa0cb11d40db9501018603040108c2d185652e4700858f1d2a3a3c8a483b91cfa421c83254b9a96a015405f8e7900ea45ac23e8e8b192e5332a5ac0bf29691546a5c8e0088eb030405f8421083e3a4c23a8e8a8a9b15342a885c28a8730ac61685d90b86150c74a532784c64c9c9965525882a45aaa61c0551d0201dc31a870529773a1ca3ec14b1cf550e60e89404a82b3a2474583190822015c1c5950d04623a5c73d822d045608bc73f8e811d0e14e40a5947d29d1458e37e8e8922c6505474551639d2a1d9c273950d076215146368e011d12043c9e0863b0cfa530c11e94bb02d5419673f81711d16486434986fd295e52247444c739cf60ee403880fb27e23a4c0a682311d2e10840368c931d12452473e8537045a39fc0b891631d164194a7684d7037a31cc34751639cf603ec9f88e93029a458ca3d9438a2c7458c90c5523839a534473e55218632107c1c7853706f21bf431f802f2a3f39eca8ec0a1021e01828b1d163295d546ea648e8caa2f08cc73f53f19d223a540e08e8b1cf6452473e95171d0608ac6498e811d1208b41178319071e08c473f8e871d2e052c9f88c5b287350e473b5517a1aa45240e08e8b1d120c641c78e851cf6029c1208e7d2a0a39dc0a49519083e3a5c11d82371cfe3a0410f81cd2a2d54668d88376aa2f07d444641c183823a54a8ac01d04f907061c481c12473538473f41c19cf654547479239038253b403641c1871214dc23e8e7702920704743950d23a6544e11a8e80a473545474784152a25070613d92390381545623e81a32a273a5c9178e94a9df43b480a41a39cf639dc0a494ef034554469e08e88aa1f1c4c218550d815239eaa85ce8918da3a52a84c02f1d1131161c68c44aa0f03ec0385505822a01c2a81c3f3087154060538e7aa86f028ca1b54ff9d0239f4741821f03ea2222a58d4b100d153f60828e90a9f719ac37e837c9adf35bc03b94f984663a02a7bc15529d153d620794f386360f3a522c6930dfa4612006c15500a609ec006916b227646d400881c2801b002c0068a44a9e33a5c20a841f0842106c7478e8b1d263a341c2909b09a610f2a59c21f03ea074c44650e782e6073c0de506ba1ce018a5f2c0f91ced25b67478625875a3a520d1c96d17ca3a2c0d194f10a6e41aca598e9483471a2c347917d0c4a422407691a104f6000c05a8e87099a08d473e8e81045e068c74154f1a2a2133473e4be592da14e420f8be51bae52bc1bf8e8d1d120c5c1f991fd808647f25f2c6f90df6422487691a1002206f24b6c38b075e0ed47458e890632107ca57896d0df200445f254ef9cee0524a1c83b91d2950e686a8e8900da1334a768e7d1d160734a578e830df208bc84494391d0d53b60208e7d039a3a0ca3d8e7700e239ec0a480fb02e2007411783891d0e14dc13d9239038553ae1d8854b071153a603b916aa9cf439c0e04d7b954a35eaa6bc1551d0a0a4c73b4db5a9ae36d2a3fc58f08ed36d66498db50152103c7488c4b28fe1c42a72c4151d2d538e1d88e94a9c3152c74a54df8b1e3a3aa6ec3b900e1536e116822b1cfe316c74054d9814a018aa6bc3931d21535620f837ca9a70eaca4451d380ee474aa68d1491d29533e0e681d11d2a39f4700858f22923a3aa66c539083e45948da8379002a4862a65c0ab03a20e5431354c987e64d9aa63c4b32135531673b847d1d25530e73d814b298308f4743527f9cee369493f54bf8292051c73b8e79297b02fc259813505a60512160c2c11d0952ee17b8e86a96f45941be4cb79c02325e1cb8e9085830b0473d47678b1e3a5a160c147029a052c73c8e931d0e0b0411c8e7e858311f411a8e811d163b8c08a8e011d220e5c07d82c108ef08f474b42c1858232dc0038c968583107c29c817500ee01546168c2b12da0de40e881cf0df6) (q (ReplayFast.packedGroup 6 0x48a41bc496d863e0c6474688f51d1121461d98e890632030c70083b31d1200bc748838b083e0de437e863f2a3d0f2621c83c90879055e3a58e950aa23a2c0618e0110a23a3447a8e8907223a2c74a855110a23a3447a8e890632032474b841f094e030c700805106f245941178e871cf608ac050815691eb0ecca8148519d1615440648e97083e129c18f876f06f21bd48be8255045607cc740817524b11dbe0618cb68e9708b473f46b3845e52ea2a8ce8b1d1e10440618e01072a5434253805104563a0411794bb296e53a22a1cc2d18560c1c74244a7845a39fc29b8e95018638041188e97045e08ac29c8e8b18da3a2401784a70ace352c2a18e8f27aa15e42054543818638041cd9032894f3a540618e0107160eb47478e912a1a1054a61951e891751e4031437f8b0624d20dfc1bf04fb00b483541c1808601a2061c0c31d29068ea53806c82d308ac74140c383463a5c0618e8b0762545491740c381863a3ca868e7b02d239dc7488411029204141c981c1001e524a0d1c1a31d06030ca6f41c1820a0e4c24541a384623a5c6498e891cf6030c74781a300da541c00e8e9109ce0e6413e8e8b038253ac27684a684fb030c7478e9107321054a868e7b02d239dc0a483192a31068e64980c31d1e0ec4a0a40c382d20ee4a8393f101863a0c13e84888187030c0648e9702d20ee4a83806d003a53ac0d140c3aa02032474b83b902d239dc73d950727e23a4c21081491d1641fc00d804323623a24a5783191cfe0dfc29b80c31add05a60b48e8f077251ea13ec3b918e6529c13e41699cf605a40a68e9308fa3a2c6da94bf1d1905a60b48e830462536c74b44a791ea53b473f416982d23a2c74283b12a0905a60b48e8900860edc742811500dd05a618c838d1cf61044a868e9109ce3a1473d80c1022a470c743837705ee1be433e816889170524a8c447588220e345fa43d3873a3a421bac1d12a02030431c91b500ca154407d8da504ee03e2166ce7702aa49fa077c41f1d2254041cb80ef1d0201dc1668e7f299e189a166ce91072e08e49238e87052639dc6d28155292503bea8080ef0466533c73f41af872e0e747458c6d1d11068e0d18e7e825b00b4a8080630c6a1a7409641579d02052ca74412d9ae6189ca8b8e8081df0e5c313951681933a4474a8e8504623a0c077812d1c0239eca80810f0192019431d867d2a0208f4743814b05ee138c0b5412da0fe0ee4038801d2a0a03ec91793f1091103be11d8e7f03a2548c70040c9873a0e5c7448e8b018f0c8442840c5826a39e2060c021018239dc1668e8b019239e4062841f083a105c2088e971d263a3474784b307b248ac73d84331d2208ec118823d020a39fc7418e8727e21d2c70040c5818a39fc1668e8b018239dc06380ef025a3a5c29c800d1d0e08bc11a8e831d02533c2c7917b1d1e1a4c37e8dd7295e3a348338e8881df031473f82cd1d16030473b80ad011e54047418475046208ac0778e971d0219a429c94ee825b031473f80c11cee02b411e82371d0e3a040aa827b159d031e0628e7f02ae3a4c0648e79018239dc05684b31d1a01e4063812d1d2e08f47438155094d04b606380c91cf2055c74984b31d1a12940628e7f059a3a2c0608e770a7200341e98e870ae2544a063c1571d26030473b80ad011e54047418475046208ac0778e971d02198c8dc81ae818b04b40648e79018e03142a141af819239e41668e8b094a12cc3b78e8c825b08b47419501018239dc11c8e8702aa08cc74080770259055e05680c11cee0dd4a059143035e39fc0ab8053091653a4a7c448baa0208b47414375835e39fc13b80c1059a13240648e79018e007c24581ca835f0dd474182cd1d161acc74b8539018239dc056822b045e3a04743827b035e502a359c37504623a0a1bac0c11cee055c05695011cf60dd474b86b329fa3612359c07708ff08dc7404375aa02030473b8157059a3a2c29c94cf1976509c1bf40c98182048c0649421059b030473b847f134239fc35983750a6e25b470080c11cee0b3413d8e87045e08d47418e812a0207448e949a1a9c20dd24b6c375070a006403646b392da1acc743496d86ea0b340608e7704f639fc2a794f08d670dd411e94f08ceb544c7434475818211d473b437580420e241ba896c88eb08bc743822d04f639fa1bac0c11cee11fc01080c108ea38046d2950d1cee02b48d083752112105431d8e9727823a244288e9488eb008490c437580420e241c580c11cee02b41ba91a11b0a422400093f286eb03046d242cd80320dd4166806d1c010b361668e832a0200841ba83890a6e03046d2847521124efc91c42cd80420dd41c482cd046253c232ac061000a070a1bac0c106ea422431d86751c02195473f822d1d0618947478da52a024f0474494191d29195633a8e0106ea422431d866921da0e2c2a886551d060244166467586ea19ac1d783ab1cf63a3c74891631d060b34339c23129c919560608e95075a0ea46d295111d1d15460e89439000a06ea1bac0c11cee0dd423fc1491cf511d60608e77015a36940754375818239dc05680ee859b030473b8053015a0084116822f045639fc7438e8102aa01dc4d0916b2a1a3a3c31283890a6e44d40d7d103202904b6056801f2276030e13b81ca818302b401080bf1cf201d4a5a84751d2e08c411e82370476) (ReplayFast.packedGroup 6 0xf3e2199192872311441c3848686eb287c2e68bbb0a02172c1ba8873079e154c1c28390879f17345dd855d07232cf424f839086eb0fd42e78a830b9a2eec1ba840907210dd620983f50b9a2eec28085c70b96154c1c885cd17760e1459e83870b9e2a0c2e58493079e2e3c0278375088e2ccc6c6854c88270fd42e78a830b9a2eec280891d0b960e4420485530a5e2efc84d857b134e08cc0c98f7d1f4615c47ce44098a961574a29854087eb17345dd85010b9615641c28b3d143e0e4424f849310e60f4e8588b8e879f124c1e783d1888e2e3a1e7c49308da2e3a1bac289038e08e4a258b971af5030650f85cd1776173c5418581123a0e440608b8f1a2e032c1ba927b176d0dd6223846d0a024cfc1ac837516d62cf483986c2818317345dd85cf1506166c2e585990926125c59e8873070a03d4243916d0b5616e42e08453079e1a54a2e8bb70aba456c06081b7134e09146d043cf8e664304928935d176e269c060c55d22b615ec8d580c10a590e4648e85cd1776173c541859b0b32179c3b18733218249449ae8bb7134e14041ba91b70196359418143759a2e4c8c06591e515a50b3619183e085830b4c16242b7898e2d92072c0e51d823abc0fa8eb884f710cc206421184c24ce20f3c85510ae123c42e41c58c26402a0ddc57d087106be326826c82e715ec29941698b6633320acc0b517fd055e2e4860c825b15f42044125814e45aa077c2d7062103960728fd503f23e2a072c1fb03ee3df2064c3f724bd031618d8d96818705248cf40c182f635ea002c0c11d0e0014747947f02ad0306a3e80c11d0200147478157046e1d9a060c0051d1e05a40968e8b02ae03bc73f80c31c020744a80805100ee474c8b585370c72003474483210712030c700815701de39fc1c58374801b00bc1cd94d8800b03240968e8b018638040ab80ef1cfe0744a80800502b208d474080c10a6e41c4744802f001a1c2431c91b500be03943df400d82e604b474580c10a6e0e2418b800d1d1a3a5c0028159046a3a042b8816918ae0f3a060c00d1d1a3a5c0968e8b02e600140ac82351d0215c40778e7f02ea05a40ab80c31c020744060917b0d1645f48dc81e7056e10e41f183d1094a04940624005801a3a3403c816902ae03bc73f80c31c020744a8081af23a6001433a41af82ae03bc73f9501001a3a3403c80c31c0205a40968e8b03a2461c74a8537035e3a42002c16902ae03bc73f80c31c020744a808051018220f4314800504ee09ec89592871ced0566743815502b253120b9c12d0c4a3a2a006c12d1d1607140968e8b0a6e0e14077812d1d16055c1208173047e3a1c19481691cfe54040608c2d185642340068e7708f2062401280271d2a05cc743812d1d1605a40ab950101de39fc0068e7708fa3a4c0ac84790652030c70081d100a230b4615908703761e5489541bb818203ec07c828b1d0905ce0968e8b018638040ab80ef1cfe074411a8e811d2a0eb46a5853711ea45ec744912d005e18d41e9943882d304b474581691d1e05cc0dd8e9708363a340e2c6251a9505a60ab80ef1cfe54040618e0103a205a41668e87082a11da0ddd4f102e7055c0778e7f2a02030c70081d102d20b34a604169825a3a2c23e8e93082610840b48e8e81cb09dc06080fb01ca2f92096c0c31c02325c0968e8f02ae03bc73f80c31c020744a80862702d3032474b412d82ae03bc73f80c31c02532c74b847f01de39fc0618e0102ae532c74b94c101de39fc0ba80770822030c700839502ae0744a808051182e10440618e01072a055c0778e7f03a204b40dd8693225a18d4a1c800718f504b60aa8e7702ae540413b82c081df055c11d8e9729be08e474382331d0208ec74b81572a02030c700812d071605a473e8e951d0a0eb41d98e8b1d223a24a9080ee82d301dc028802d03a607d40b980630c6a18f434e86bb1ae6430c12882df0b0a1c12096ce9504663a0411d8e9702ae30b4615812d1d16152c1c48d4b065a3a342b88169248e4b740c18e8482d33a0412080c31c0239f410f81d3042104b60b4951b04663a0411d8e970ae205a40ab80c31c020e440e28e7d0ede04b21c8c0c31c02074c73e81c582f636020b4c0c31c023a241c8816904663a040ab8241038a491ca598e7c838b030c7008e89072200bc0b4823b1d2e107c1198e8100ee08e47438157038a074c73e80ef1d090716a8080c31c02535c934416984763a5c20f823302ae54040618e010a6e07141fa8e8d11ea3a240178319072205a465243f59d2e3a0412080c31c0215c40b488f907223a246c08e7d043e08460fa889a82d3030c70081d31cfa360474495211d21055e741874b04223a3c74186731d06129c0b48e8104223a3ca8680c31c0201441fa807722d646d480a86570db6055c1178e8704f639dc23e8e91099e3a4a1fac6b31d0508467418e9502ae08b473f83f504563a040ba83ad087a032474b93d5094e0954a0d822f03e63a1c108868b0d1e45f437592590ee63a3473c8e972136531c25284d11d25084612a80c31c0230b487390151cfa09dc1088e85254a0ab21face9502ae032474b822b1d024f541f184a70a860fd41ff8e8d1d12106c2b8831b079e1c2c38a858a82af129c74a8e8b0aa2032474b815710a210e44b683e3083e030c700822b1d02150c1fa83ff1d1a3a242b88391079e))) (q (ReplayFast.packedGroup 6 0x401c27382f702d519fe33f858f1ed240dc8118fdd014e106c848467f9faa40047fe8ff90ae23892189c5dd062502ae0bd8183248e03c407180410c9e17740558313890e45b42dc85c1062502ae0558183248e01040bd8069036206ac2bd823301f609dc11c822d01e2148c54f83af1d1a02b40759143207e105481240ab847602ac54f9048815705ec0c1822d0466010403481b1035615ec16c822501f603c40718523015645b48a48cc4815708ec11c8233208240148138efb1fc240d420880ab02aa02bc03b8686882701dc03980791d6d0b9e18c82e686274b747d9418382f60104867910281e3148c0bd812b03060c4c87c817b0082491c07881b119c250b2189c1830256148c0bd8313248e08e420981170a3d104e0c1812b0626491c210817b047608e41168523031a06dc02c851f054650b42de84711e76104c7838f3105ee3c7a209cf351dbe104c58484651e71104e33f84130b062c9233fc58311d5104e2e684128a3f4deca1643138306440a173c057083e459a0c1d0e7248e177418982e709ae05ec87392470346010432781b10a3e19fc6918183222e135233fc31303461222189d0e7248e03d409542e7a1ce491c09580f50256439c923804102f644640d8850d04ee08ec11c8233045a068c1dc80fb0a460e2c77f86e91e0605ac7968af31db505ae053814b02d619fc18982e695e7029c377867d02d6163c0a58f328dd33c6c5798f191e2a3c7476c8f131e2e3fec054814b007201dc18c84650e0a1ba2781c2f71e5a163c7994eff847608b41dc8f031dfe163c784434788ca00e41a34edb9db63cac7978f29223700e418c93d2a233439c923812b0346044408b8d22a1cf010487351178bee170c888c45708aa0092881c52302f643e602081b10a0250b2873c17b219d434e2be827a8a470edc2914af380a6015c78c489d913a091c476452384760104327817b21a608e4a2581b10a462bca869c17b248e0eac02081b10a46488285dc41f29f542460aa94a4a04b014c8018fdf204a02aca7b453b8a76025a6d8c5cd1b61380602381b083c705d40f1400580c63804015800483470ec42a581a2a11b0e549204cbfa22e32fc9be497f8926123c4bf5077a0ee3da426d8f6aa10f22542618890a0ef13747b5507387fa22dc0ccc197033141be810941d1f8541ae5d4849117a5419617993710ead231e46188c7091e22fa81dd1fb03b5402e31980211a213f460cd933523153e8e0c691d09f3b066c32b4f7da68e16f46894f5389ee25b27a4d2170e713b067a48ec1277a282a7a4c80f102e12344094c5d85ba317481d4ec1893612444f649438c16250a74bc4471d2d3ae62e7918c9d2f11b483794529d2b111c68b945301aa0c842364e938b364582704c1051c113a36746852c9d2316fc9424d238bba348a747c38922d93a3667081a90a6935be1d694869a47121c69182391add3a2e04c90769d134acc4ee4631a26618c2743c4c3161d3a162278484965324dc1258b289d0713144934e81922a39fe2618926857b0b7415e4e7d84b6066c9e740dd84b64f3a06ac0d501ba00926c2c1471b093316a1a8cc48ce7051c3394551805e154273dc105294539e60a4921a9cef17249604e2980ee5162163c50d058d09ce28682729c4b0f94a7a4421854e1082622c411188933fe8928cfe9c470264a184e0180524f9a6f7c073285d37b622394489baf16bc2db858d0aae17dc84d823d012d33ae675856c956302bc5584dd185aa4e92593c5ff164d36d630293409b5b04047144da58bee42426cbc26326590cbe25a832e9b1b012c85d4d8581360592343c1cb04ee44f2203c4f30c06101a17fc2ff0d0d360625983e09adf16cc8ea4d0781be035c9184cd78af210cc1ab8406999b0ee41db9192998b14c4296821d289932ee1208cb78846165a652c8f30f55325e5fa826698f70d7c99b4c738a1a1592636c6490405316e216901898730d6c2384c31838e062a616c423241d071630982d722220712615cdad0bc5305e06593f897ff4d4c1144bf58afa335a5f2c4f727952e5e0918cda96cb2f7c2c18be0881715e41ea835108152b662ec8486959f01dc88d4ac9890e02dc50149a1a5be358a4b6c19b25be494214ed0d3053923e67d282b91f6923de292856691e7111c68b846d009a0dac010832706460c842438113238603e49128097197123c617582611a0d2176262898490a3135c97f47738d2a075a3b7c7530e6a4f2a325c0350686192c03f476783421ccc860886b0a251d368f290b3221d1d2e1538dec8e2b048ca33470b9596130c56d47099592130c56c46eb88221d3236dc14902c91ace0858c208ceb042c607467382124dd232bc25b1bdd0abe309860f055d031620d80c48c5318a432b89028cb70cfc4f6465791e618a419c88f68c5323c447946278c264462048c4a30e3a1c7c891867b06ee025404881648c4b107426e83772902128a2c5c2dd15e9132e20c84dd099515461ce940f234e54722a6c10b184243e460745438162196a2a0c141008a04fa28ac1df26f913461238202899f133c2688e25039e3d4a268c1d3039a388a267cf4b1c4207447a444a7808201ba23fcce10a6111de7e88fa3039e39d2210c5d70be5104e2f18c3103ad0dd616c813e818303042cd859906ea2edc50f891d03364fd41364409a16614521fac19b1239) (q (ReplayFast.packedGroup 6 0x469601091c89f37140c8d24ca58baa32920a9c1532849132e0a684ca8a8704342a141bf839e06fa35cc0a70d71312e2268cd4975b028ca2a49818822312a41dc83b13012db65a38f9b19292ba64e192a719b125fe16e896492f710a4828483b92f625fc24c8990907320ec24b8493107120ee41d849f15d1021e00e8087009a4db25b1cbad221e2d8c5b6446b8b862a9423593b48b47124c24f886c88b713e46df845b0b453ce607f8f38a5f30e1c2ac51b18bee46c25e8d3a117a14b8e5d084c317912e5e5d089b715ba2f6425f81df04be2edc5cb82bea3a729bc2618a84a16f42dc4d44ae380420e1c8e94a79848e2b8c17c4a6b94f229aa96fd3dd17214b7659680b920b14b6e0e290b105614b0653989c512a6519c51c50cd917e131c45e45078986288486688748707130c48f43338a0e0e0c1a4845506654aee9a588aea56f240448584c511f94ace5d38acb161e476c4cd48ad9402131c50748a991521304456528b81720382944c21301154a1e44891f711c1120622784d309014a163098d4c94db29b4247849d104543964e4848f13893c8e1eb94328d430e1428086a121c92e1e79181071ca52a3e2e785cd151d2d5e97c8b5709822e1a53dca7b14dd2aee56184c71575461e2de918719c129b6413849714d949fe5d1849710f949ee5848497108549065d1848f179948e69718a0e950f2a1c2478a70a453476c56d5225a1624862910c98d098a26ba90dcadb098a2afa90cc5d9070a111c5648d16a42f4e9c9d1521594d248062638a76a3f752342638a6916020b7455f51d596f6131c5d04e879512130c5394b1b9d0e2c6a8e9c4511405471e546848f14ed41061679040a1cb176487251bb85b215ec66c822901064e0a8d9c0cb08dd055e2be8156a19714042ec84471bda31bc1a986e88e2b48548d945e5a19617940658763027e1b3c38a4efd8b923bf28dbc401164e417a8d8c44f2661429e0ef90a6a19b173c12c80cd092e433253dc4bf14f546ae4f184c513bd469e1a98aec85430844150498f898e13044c7499d85b24322428c851133946961a89434a2b708cc90040418082456a8cfc0d701be11fa87cc35321f145761af9434a103171c6d285051f1d417e309905e9727322c963908096df45745b784c71725462e1ed8c8a924317dc864490f9242130c48750f98a020d9487c4cff99fe025a8c3c0d708e1459e07b82a0a2c717749c75161966632e229ac4a7272e14d2747c5031d1d010602083bea2bb130c2628b58a0f334ac83c8ce8a27b4adc56e513b86962bb289ac2d726c144ce2a0808b20b1047e08e811f01b201b2895c4bf098e23fa480c4c3098e2402892c049028944762e485f70892170a67fd1bf19fd44665039117898a289a881d449004943e62e49053208d439e875822785b2089a1b0c44b20a603541b08472a19f16f4683846ea17f08847008224a177131c48350919bda0dac637508b81ee0c4a840c4d325b541e61a580d486ab0d541a58ce894b70a8c0e243558b9217dc22483551b2e037c57641c7838e296a1aac5c90bee11246cb847106b60d541a58f8e94af0e14a294a5594ae130c52a504588a24cc2821c2b1203941061769384a06b032c8568a32a05303f49b45027a182409698c8d169d0b134c7425001856207127fec2d919093fee5a88feb969227dc557d45d11f52aa655784c515513f8630980ee9fbb184c18a4fd589a647622c5cfd5148e3f542c58a9c9fab2acc16e8a5c9f6706240f84f6f8b92417a7a7c15f24d93bf62239330880b10146374e139c2638847a781071df938867098e20914f096c9e8488d911a229a7b6c13520b13cee98e9078997732ec8c94f33a15a3cc60658d649e5f42fc6784f2d91260daa446c1a111193cae0c48b469e5327c426289ea9e3b090466c4bab975628ca5a3c2d9168d3c6e1238c2a827b4d4466a80db08e613cc2778049080212c409e4f158ada37c2789cbf5058d3c3617c8f0983ba090487a4f07833613dc12c92e51fd53c0e2be92ba968f15f40448226966f1d449d8459d966e16745a34eff84b2032c8c64efb8c260b5c18a4e1586be464a0b6c1cd17f5059e1228daa811f05b40478166899f133c786810f020a384c0e68e149dbf15846ac4edb82460af275cc58327613ade16991ba9d2344b431a94389d1b10441bb4e39894a04a225bc4d3096d389616e9289209d04f609f8dd90279354e2e68d5290d71ccc860886b24a1354e2c18c2a9a47096475c4cd985b202242be8228998b0b642bd92a4987705340b24b5589ee4e72592c1d31c712bce0268b54953f15841ac85ed0c06354a3a7d3cd0e9e164a343c561271615842f685b10a61072e34381ca8dd3171c2fc9365251502ee2e480bb08d63632343c50502f614ba33fc48f1281148e61d8cd88a3f3db427390428157045c05542c1a93631d2055c6090289010602080ab00d9068e1f78035071a0c6423a94750689060e85d80ec801f524c007951882570844078c2c1026902ae0c1804102f6433c07880e30256060c92380ab022e068c6914183815604ac08b80f101c6148c0bd9103248e08e428f416ba11639ea075c2d1058902ae055817b030608ec1199247008201a40d880fb04ee08e411680f101c6148c32781ab0af60c4c54f83af285a3a347489081015a531c0758663237219fc8228f6f2052) (ReplayFast.packedGroup 6 0x1ccc27c824f0612443c4e2818d066a131c79743a3802e294a127c4f903360c220adc5011ced005e00b85df0566056c12783a304aa4eb42e785e10eda1b943b4862d0ef23d3c3bb87ed04ce47dc12393b120a2135c17c80a90b0a0b861708c028747173c2f087690e5a1d8c86087f7279a4eec43e83a310a610a442f8f3310390e8e9ff88351039093e0ad8844831f173c968862b039a4e320adc5cf0bc21d8c36790c10a0e111431183a302b6063c12747838f922ce485c84c72a1d093e4a68a1523b6277425f8b4d143d063e28b934f1335056e1d186230a0e173c2f0876d0dca1d8436387690c5a1d8c86088b704b24b4428b824f0f1a4a1c448815b23ce4ec40c78eb9050a161441e43a38c46141c00b85cf0bc21da4316872d0ec643043c1824b279a4eec2c98581106a108c2e785e10ec643043c1824b0ed247e451885010bb218c44fb805d0852076450381b72326156419a8373074520d612585cf0bc21d8c8608f33215a18ac18191fb019645a23c1c9150a2e22da311c9e90a0e173c2f087632182145c58744458a0e11143c180170c46099c12a85df05664eb471746238bbe173c2f087690c5a1cb48fc82b3106a092c9e693bb0b2616044208871098627c402e81d90c46076a438ca0b085a27b2420c42325564724511842b140120d645784c311551e0e22285070b9e17843b190c113c62782350c8e509862382222c507002e173c2f0876d0dca1d8c36790c10d42145c222826711464d3c8bc815f1321111685680cb25a2063416c857b1e664b2c95b8b53277645a422246a18a0e173c2f0876321821a844f1896b269e2382350c5cf0bc21d8c8608517215a2c1426280cb1aca2bda318c55d0d41141e2ef82b30c621e04125850704aa3fa2283c5df0566173c2f087632182005c3c090250ed21cb49e68a3127fe141c4fb47818e2a22da352c4291e5118c638a89e88a0f01749b244aba04e1d8a186c56b2039005e00b887b061a005c28385cf0bc21d8c86084ab049618c45168517269e3ccc4c94631861a005c28385cf0bc21db4372863105f20b7455d4631861a005c1698b57234a04cc9e144ab921a145c458430d802e141c18684d70b9e17843b686e50ed218b431884ab0f021e0c12593bb22f2164c17c814b015216146014631861a141c00b85cf0bc21db437287630d9e43042ef82b30c621b2c94a46318d4a18c412594ad05f118c646a88b11206097c16e82bd24da479426086308d4b177c15982d3125e28b412c90ad22f2032c8f38109028a04fc8758ee31c31005e2e785e10ec61ccc83d8745002e5174352819926321fce50a84c7140d005e28385cf0bc21d8c36790c10d4a005c42082731145005e2e785e10ec61d14399910f20f61d8436386cf2182005c95e46a58b9e416c2f045078b9e17843b4872d0a0e239c9e68b1d0d4a177c15992192529141e2e785e10ec61ccc887833520f6063427c8745218224ec5b685070336277c2638c6f13c1141e2e785e10ec61ccc887833509f2229446f843f19e1111655a842b15810c3618684450a0d1fbe8a6850f8e360512283c5cf0bc21db437287630e8a12ac287887128ba141c3fc450f90ea4eec27291788a0f517498c8817098a2042255c5cf0bc21d8c86087330fea1fbc88788350a1e1fca222c30d0b9e17843b1873325224cdc283844520f612ac26185228a0f173c2f0876d0dca092c17e815f26d2141c5c853698bc21d8c3a2945d26324e8a948c30d0b9e17843b186cf21824cdc95b884104ce228a420c5cf0bc21d8c3a290c11e664c64458430d8b9e17843b187330bbe0acc9b48841061a3fac2b6805d00e2396a420c84125222032186c5df05660c3490c856520390c362e785e10ec61ccc860893b0e8a0c34352c6a5160d4da62e785e10ec61ccc860893b0e8a239c186d31906194d9668b871b1cb1228e7a788a30a2e22448ed88ce914722148ed88a2a6c3037c06b8ce09e9f1fc485387ec9c5f228c3f78f4f115d188e0e780711cb111162e785e10eda1b943b186cf04ce1114311896311aa38bc56a5351a3263b74096533996ae2d3455d52bda57a22aa8d5c5cf0bc21d8c399907b221e1d143b086c70d9e430400bd2d3106a005a186d10f066a13e42e78c6f11be0c348d548df91c2131c46f493b9276239c4b8934f13c924ee83d888b9116522c0cb893a997732ec66c448389a644342415229819a4362897c4c3291d430e2f387630e6631bc19a910f15252d6e5ad84c51729415621689869613099c91489ae954325ac58485151541407e2c6901e93c7130c4f18517107d274612f89d095f7130c57d4835a0aa1d842e7825908b51a962e785e10ec64304420851713c9188e85382dd225e26a2255c5cf0bc21d8436387630e8a1b3c8608733221e41ec255894123b609cc4ea44aba5a6005a254cb0712d64b4c4f044459006476c41a40178076330c27c85cf04b242b40c88cf1267a0c7405980170c461a9422284a9095632f415e90c2a66f173c2f093358ec643043998d1718de032c19a90ad221e28b2996cb5b09822e2a98fc9c514de517c4a95319a78a13e498f92ff831a4bee19a8b6c887f10fc23652a7a0a607b48ab4f2f96da270a784cdb11e12354a287d2c5066a143c7974e8f8a023a3a6f1c38b1bc5260605489808dd702843754cf39f3633ca8e4c55d25f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c3a287330ff902ce05985cf0bc61d8c86089e912f24d3c47740b38ef202cc141808905b20514065933f0b9e2c3c6db8b4d0c6246344f442838bbe1de4059933f0506194443b42838b9e278412c8f31231902ce3bc8017216202cc04485cf161e2c848898dbf1fd60cd486940b3802e42c43bc85cf01f6178c3b1874501661fc45d993188167278412c85cf0bc61d84363933d0ec643044f08b07160a463496880b305051ff627c8dbf25fe41ea3f8c4c3162d1f2622792612552500a064cc8b09a6032427647798e5a173c00b90b10ef21f242f187630d9e131c1818b4d19b63b6c55f47c98b9e178c3b186cf06062d3466d8edb15951de6396875d15f2322c96384d3089e4a7c1e285cf0bc61d8c3a290fb16451dde963929e8ebb42c400b472d802e42c498146518af60b642e385f70ca118ae96f93dd142d187e661861f197917867848a3085c3173c2f187610d8e096499e876d0dca1da431687630d5634bc8fb93b1048e4144054858505c218aa255d01d011207cc66c8cbb045a2942254c94109862512241c4c5156910fe2b593548747077465f425f8b9e178c3b187450ec2485c98c82c706c2097c853845b12810d864ea84c313ad0c7698a8361268d0bee2bc91a3288903a607486588507173c2f087630e8a430498c84c3095104062248fa0802f005c08082831052127c24b8a5914e631bc90c9485066a2a5488f8a90850704044408017092e04045d381010b9e111c23781e79dfe28ca080c01702020a0c0f388230926207c53684bf098e209441084d31a9d079e0808283002e079c99f8821088e345ca42846d103e0d4c24c84c1104e120c4124283802e125c0808a77002e040424f81e7290a29720f3c1011a2e032c63783351526064693789ce820304040f381910b9e005c21f85e30ec61db486086cf0dca0a0c436880b23b6118c25f90ad05f625648ac87f085f72d3440a42838b9e178c3b186cf0bbe50a413391db1065040600b8497093e079c59c83a3002e06440f38497093a0a0c18e82fb0b9e178c3b190c1002e0a0c0808b4d060615e41ab843319ae09ec84d90eb07750bee00b819103ce125c24e83a305060c7417d84ab002e125c14185cf0bc61d8c8608101058e2e82080c497020112ae99c945f13f227542608b4d14110c761338ac085f71ff44c9895d058e2d344c7898483cf0bec0f381910b9e005c18e87770bc61d8c3b490c10c5a12ac99f8d17019642b43fc881112f6203a255cd1f06b21b2c0658ce9215a20542608810863b173c255880c85f7079c2e785e30ec61ccc86084471a2e11b40658335215a1de20f3c5cf002e127c39685e30ec6430468b80cb215a52144fb419185f6207400b843f05f61f242e785e30eda1b943b086c70ec61b3c86082d904b24b44856933d031a02cc432857b25960644231882e8323005c21f82fb0f92173c2f18763218242b479981e7169a118c42a84c110c102ce01b85e30ec61d1427c8cc31b7e06443ae80b3063a2ff460741e783ce204e409848f102d079e2e785e30ec643042ef90ad1e66079c23184c510c51f262e785e30eda1b943b086c70ec61b3c8608733103a0b6412c92d1215a3ccc0c680cb08de11cc6958335221e1f242bd8365259620d441684c1106120d682985c1254e07b40db92af01d51f2642c84c110dd1dde2e785e30ec61ccc3bb88170932111c407846d06b20cd43bcd10f10311dde2e784ab8956178a17dc5cf087e178c3b190c1002e125c3bb82830202005c3bb82fb092e2d3450a85cf0bc61d8c8608f3306050bee24e84971731040608089d48507173c2f187610d8e097c16e8283020a0bea080c497215a04040858dfb15951dde00b85cf0bc61d8c860872d093e1ddc68b80cb215a27da3bbc3591a3e11b406f85bd2846069c0b9472d8b9e4cd42f1443f908a0e8e00b8497161e005c24f83a3290a2bd21d1c43f0c62173c1d1463184b2274221fc017092e173c3bb843f13c220e42f187690e5a4a0c5838631279a49ea21fc777002e127c2e7843f0bc61da43969485279a432c577443f8b9e10fa3bbc017092e238400b849f0b9e23744528259290a0e8a21fc3a304b243144f243a39642178c3b184f91b7e1d7419a843e802f005c1d18a988e2b04cc64243a3802e0e8c4404623a5a2188c0c7934f12fd188e44d8e2511b1145e53c8964888b24ac9a789b28747005c51985cf0bc21d8c86080170a2e1c545d3424f83364b4200bc01710560e8c00b824f139e23244ad85e70eda1b943b491f904861b340c981db02124a32127c24f117627044a781930bce4a343b480cb019a47e45248d1f26ae291a127c24f0bce1d8c3b4876d0e6643048fc86e5088a24e483d89571396090c36682750212076a222c8c5110e517c450424f917627041278a4c874711141d180170c460b649008a69011223249dd8423060a359494581408c4711141d180170eee188c9dd84231c2a29a23bbc4450746005c464824b2776354c2148a9727fe2972311d2bf1179141e46184c3117d11161d180170c461ddc86184451396141c53747778bce1d8c39987771392272c27c8309221e13140c6833515d11dde2f3876d0dca093c542815f22f1188e2f387690c5a1d8c39988c509f20c24887818d066a32ec45e84c7098222fc67488c08a0f48a453d8b4d147d11162f387630e8a) (ReplayFast.packedGroup 6 0x125c42945318ad614c2450c61328a1039e76a8e711df23f7c7e6900300620744073489d914222723dfc5c30316414a0f1c7bf22fe078a450c24b114107f60fe93f722b123061a882fa86930d2421e48bda10a31f242ec85d132122ee11680ee9147011c944485990b24e4a450c24512ed221ea2392e92799216625e84c511fd21161228c2a902321640a2459d908a1672407c80f10210ade5c484bf056d21e65508b0a90eb211c9d8899a90e32bec57b485980922162437c4c315a921962638ac090c7057c41b4861876613ca42cc08b0289215e80e8f63020a3c9a42ac84709864e7c5e84847a4ea2e9a422c845173e0ce419e8b78908b0cec19e8b5c902f412c40b4841970e402241ec48f174120e60878f62906b125c43c48338b062f5a418d06b110520be6378321212120b62b682e4905316348199020836b051c0a48665036a19b2413c43909e5209677c8f391ce1208e84d86a31405188e31189329043176484c8ac890133de482280248ff71fec4cc84951011207e08e914c902f2cbc2158b42902b08dc2ac4811908e10ac425480d885234ea3aec75d1019203e216842910ad203680791d71cb11ff6116823906211fc63f891751c6207447c447f19f622c947ba47c9809a0db23d7c09901423a8a3d6cf731d6207e47d247798146094435b8639236a369a3bbce411ce615c4734476f8db21ad41c686d48ebb1d7472b83931ca91d761cb900c8e5b0d7c21a4651a092400c2c7903e872b396c80d83952021188e48283c7123517865b2901e8a2f1a540ed44ab862a08bc187445b8ede4de2222cd59085f111c68b85d518de0ea456444258bba03d4742431d99c24582170c36501be34ca16fc35f230d0af624f887a857731bc12fcc8b09a6532427641a582660b4c9308541222104062248101064612ea098cd772462411a074c5cd248102ce66c822b168d005e0598a99002e03a4059875d0bbe0ab412a8a7714ba294c4ad8493048e3fa200bc01701d2097c059875d0bbe0ab409881a50bcd04c66b280cb01f61da431687632182273c53b8a5d04ea124c0c684aa81d304c412f857901d20d5c13d807b228a4e0466b83c50166079c06492a30a6606342f187630d561d1452784d112b5097e059875d2429079e21992aa834b29dc2498a5c8323134c645844f0eed04c60598a93016603a409881a503ce4c7c25f8a8309a636d406484ed028a10cc0658feb067a06420f3c57d011235940658a7703220cf419a827b14b9069605992150263345c63780cb066a0642074c1e70e5a02cc00b85df01d242c450d81a5228a2a1c7848d53048e254c261895481d3079c39680b3002e179c3b190c104be04c413380e90576130c15e42bb938a474451c40e981661cb40f3825f002e04c41338a6b094a179c3b186cf218203ec07484c3139225540c988c281d3254c52489c514724b040cf825b23ca077c15d80b101d104c653580fb05b2022420582df0352069c098802485bf179c3b686e50ed218b466c8cbb04820d5c9218a55084a10bc2168a4b0f5e1eb417e82f90296300a12fc0b30bce1d8c8608017063a0d7c06d82670e0634cc0c6825f097a0af64e491d11479097e4e391d11475079e059801703ce097c85891d321ca4c7c89781b284bf079c05980172162474c98f84f9225e0c22074c0d105be03a20f3c72d0166005c2ef81e72162474c872945d118d079e85885e70ec61d1439991d309f20c2497f910e834b292c2478a48831f297c53040b3834a079c0598a3304be0af4286818f04b2173c8c680cb0bc61d8c86092d1031a1c0c3b686e50a2e45a453f42bd816628cc12c85cf0bc61d8c86081e712ea4d74475425f816628cc12c85cf231a032c0d2850d002e097c0c78d17057a45a455e84c7158d0af65b3932c831f173c2f1876321824b443b686e50d9e38940c7428396b6131c14141a5834a079c0598a33057a09642e7918d0196178c3b190c122d21114a2f82c713110af62e785e30ec6430436787610d8e1db43728622834b02cc58f80b303ce25d4a2f8a32831f173c2f187610d8e1d8c36790c119c609648c6803705ba413c0c781a483cf02cc2e785e30ec643040f38f331465079e0598b81002e02cc0f385cf0bc61d8c860903506ea42c42e785e30ec61b3c09182bd0982131c563813317150a0e2618b7083cf02cc2e781e70166005c12fd0b11616131c57f41e783ce3592059c45b0ef2005c12f933f0506173c05985e30ec61b3c86080fb05c236d406487c919b6051409180cb057a42b44ee42e189ae178425f89a705c2287a2f0c4d7142a0b844cd445b8ef2097c99f82830166173c2f187630d9e17842618b0884bf005c85882830b9e02cc2f187610ec61b3c12f86510fe22e5c22d8259231d1fc605982830ef2194425f801701f642c412f84d70f920b1c4cf82e11431194600b80fb01660a0c3bc90b104be135c2e785e30ec61b3c32882c7256519464c982e11419097e2e785e30ec61b3c133825f0bc3099c2e785e30ec61b3c95942838ef2173c2f1876321823ccc0448283267e171c2be82d90ca217dc227840b0fe212e46b285e10bb236349a647f185b217dc86485df0c2919462e785e30ec64304799939a85071de42e785e30ec643047998283145918c630c8e3684bf130c12f8ad523b626a212fc5cf176646ac12f42838bc6)) (q (ReplayFast.packedGroup 6 0x16f49b0847081cf039c0958301038a4c0a095c12b031e039e095857b26060b5c2e3905f1142039a095c0c905de0a7406493030bba2e4c116812b052a4384150429d9fc24c0a0f8c5151269063e2bd82d5220904ae1158d68809304ac12980490256177c19280c90b8e08ac317818f18de177468b836506a6035c5998aed19c207c443c4291888e0d4c8b1821186ca0d4c18e412b8192171c2ef812b05ae08442bd822104520bfc119808302ce0d4c5768b330a0a0a748a68375086a369470e830d05210dd62bd81670b8e237a14ec0db18960dd2108c0c9031e31bc2ee8d1706ca0d4c06b8b3319c20c7488e85fd1c3a4e5c970418f8546036c89a944f024104ae02480c90bbe08442bd82d5045204ac041806d031d084602480c90bbe04ac59a88491076099c555818f05464a4c0ef944f046a3ad2095c2d70ec2168a024c04904a60c942268049019211e40958de50116037c239412b84ce08ac095905921c208442ee829c82570b5c1809059028a035c095447988f211241a9846c88f30b845999080889b4c0c192c43912f90a5616b9132830f0a8c47840498192171c02485010bb60b5c0c3857b044208a40b980830c320a541a98233166644748a388df086a0c3629b8cb90d5e1a3436b86890d221b6403c81b5081e4c3214ac5db06d20c841198814830f0b5c2ef8187052a4ea495c42958192012414a830d04ce11ac186826705ae036c0a2944f0899061e0648049052a0c3413385df0b8e0a8c23592b90bfa180c0c382d70bb614042e38311050e0a34192446ba72e11361b283530bb614042e38b33223a451c97090f9030e07c2186c2d70bb614042e38efb1fc20a1c175828d046a44743c0944f061a17f4192c7bf20da11342a0429585ae177c14a92b90c060c542ef80c900920a5495c83250c064adc15182d706220a343f8944f0a1d0c962fe82d70a02171c77d8fe10ec20a1c175906d20ae4f0c6d28134852b012406485010b8e0c9416b827f062a17ec6f282d70bb6051423593b5052a0c8411e8558864b032485182d70546213c408430d8c26171c30688a11c3a4b820f8c2631861061e2ed8235046607c411b8fb3030e4c9c23c94688523059c1a98b33046615ac99085b1110e08d48b340498bbe032402482910ad611fc1b2830d0a5e33848d29328861b17f41a983650a424582148c2d70c263bec7f0828705220a3411a856b061a0c9423fc5310b7a467c23843258bfa171c1b285210f7d0c362e3852f0b6e1832073ce1d012d01262ef80490ad646ea024c5df061a12dc13382d70192177c15184350ad640fc407856b20063e7c02480e703e23f7c0fa83250a6240b42818e8f07b60a4c81c8fcd07ca073444743258b8e428c9dc8521272e209409f828f0516369409540e78036007c5b0847e809317742b58df304ee171c95c80490a5e0c9429a93b91d1e3ecc14980e6809315ac95c8049270512de0648efb1fc20a4414784b706051e0696e8f6c8ec30a8c7ee418f90920a8c99d40c98ec2005c2ef80c925b6063c06485df0ec2005c42e92db0f020bfc0b38359101a21643b190c12616479217fc57b05ae171c2fc82fe90bb03243b0885d0f025214133801705ae203442c876321821b3c8f280cb027e048c48584c514ce519c4a8490b9512519c4aa485d8bbe1d8496d801690b3179c546849914b9203651b84c514791e064e184c513911d86064921485ff059c1a9836515da07b411082ff27090326064878110b2242c8d280170f02221c0b9880d24ce0d4c01283592642032422485cf05b224842bd85df0ad61d8442e93128ec30b643b084c5120d242e3c080c910b220343c080c90b9e178c3b190c1121634cc06590ad2575242e2e782670bc61d8c3678101024622dc90d8ccb126a077c44f4905921612fc48b48e5898a233246ed267234d1e0600b81c50f02177c15890b106051e063c080c9002e07142e785df0562178c987876321821fcc48a846321591e060648781101b032485d891481930324406932882cf05cc9b093e4819303240b385cf10bb3bfc69547618bb23774110824111ba490a064c1670b9e171c064857b10ba005c70e87610bc5237e309905f12fa1bc421c83b305c91d863b086c711be417c5a948df8b6e025c0b9932105b6324c9c682e3235e47c435748878af633840418dd090bb032498185f70af6171c6a18016819303245a9880d802e059c2e7897d0846178c6d587630ec2090486086c71fc20b6c9c681cd25a103260b385cf213e032442e84c7101903260b385cf0bc61d8c8608017215a032c0648b2c901b130c4c343c7932e130c4d54167940e005c0b383c7222d059e3f985cf120a2034a4288df0d4a059c472480d8fe62414519880d127e27f469d888726fe2804481c35911fd20363f989051466221c406835911fe240c8508948901b13144064905802e177c96d43c78af628cc16b85c720be22842db8e1d143e05cc9908c930dae0f1c503480d901a27c2481c887144523fe2ae938691d731b436148e5927a12644a2480d928a20344fe48e193ee10a450348df93fa12644f548dd968a10a45ba47438e863a2a463c907098224722c8c5912762415241ac48f106923162ee85c3090e0a3c04b48c38496354a0f7c1ef208121e62b5871b05ca11aa43ac5e70ed218b43b1874510ea21e22d1c5a31672) (q (ReplayFast.packedGroup 6 0x1bdc02a858b0d5e1dbc04b86d7046a106c34f945b0d1246440ba857121ae06d40f98ace8edf00740108023078a1c3676e870d0ccf1ad41c786dc8cc3162c00e806d0bee00840118233045a08e434f86af0cc2025c11d9131078a426c76e863307ba1bdc386876f0d6a19941f18057083e51dc0a891c50ccd162e00e806d0bfe17ec2fc89a5047219843fe858a934b17fc2fd85f9134a08f4330858b04620c424d2c5b70b5e1bdc97c90329183177c4608048933f0634693928c89d717dc64584d31b6a2dfc2754999888e17544cbcc6f08de0d4c1c48ac89327156c6ac4991848a06e4a31934e931f090c32649898ece2cda4b8c2450c9924fe0cd93910d5a4294397935d0b3e4942326c193268a193467b48e7927e239c1228970930f27dc8e88ab2906306a40d3802483e307c44184985814201924bfc1cd23bd0e361f78345871a19143769165063211d41a2853718e525ee0a28141017250aa3dfc7bf291627940c9897092ef184407749758ab64c824b7c99325de2832408c81108e5223e0d98baa911b223c446496b94ea130c54549658af249ca374c44706a60d94374495985e6025a4abc61319d914fe9e694612159087627b853e808f011c6ec944d043a13a24aace0f1dae25546d6810b1c21255676b8e091c15133e26787f083fb090c0fe4953a9ba483a4a8c22f01d5253e1af9444928b3ee420e8fc092830e1407a8ad8927f092c12388969277163437b493985b22ffa499c2d90afa022494b492b8af64d32492c23304720b12490d355004a06a467945bd8b7a499c829487990f2378248dc5f71e050356a29838101a9244e2248912922f21e474b49138bee1724983935892171474095490993ca057c40c4905a3964f0a481c579252d123e247868c827b04f444f48f18aca3e2a46fc2550ada3e2a461cba509862f3a45cc9250986244a44dd3c9265d223e0cd81971279222e48284bd28191fe6519819b0ff1221e286852309865004843819b095121e62238d971d2920562e082630a611fe651981a111351fb640a87ed03361fe243bc435205521d689f83de862b180c30583148a632174298487181be2bcc238485d81be30e242ccbd309862ea2427c44b1fa62bb241dca250986284a41acb0d09862c62416c4291c6520965c1833f175120560d093da9027177c4fa83cb2471203e68089ae84e721dc13947c9a7f6289a3dfc50d11151b2e11a92ec8a6344eca11436d86da1f249754309a1821b3c3df429d81ce005a042c08524e104be097909484e74ac458141f1906a4e5209ec93103e2236a073c2d70bbe143429880e70b9204f4999857d04e60a74365830884e714c4073813d04e61d8c39982d71aca0a7406580d7101e0cd41a7910f004a4304519919b033647940c68b4703da2362407c0e70a6204f49b191928c3f0ffc8db4309a0be01ac416413d8bbe0c2430980e70b9214c4789813d20010c26298830904e60cd43b18733221e1642247d1c10d5d0c2663780e6853b037c97542738bce178c2e7861e8333094c87a40e78a62039c2868d6504a643d466c817d195103a611a90f481cf09cc2c885df01d2039c3b1829d2955039e286873320f6148c073848f122903a627c850d0612066407445918b2228ca30ac5af24f90ff64098497093a282a139c53104e6094c87a82351fc109ce298850d04e625f42198feb09262854a2f899a84e718542f3876321821d9c139896707fa474230ac5310a1a47bc5198a1522261852298c80f0a620dd2407c375031a47bc406d05d09f228ca3f9c02325011efe8f28c1723c514162828a268db3086c9a9467f8e0e489c09f462f835a0dd230fca8d238e12646288a5c8c2b4a147f54591a8be26f2298c18d036514861e2861e8a1f17242248d9720f11416a2f89ae89930744264444b889626920b4c169153d09262fb909b049101062ae80408993104484644b7899241da23fc25904b622e21bac3750092141498484b708fd14163098505120e13049a0891c8a0b0dd4a2e861300922dec2609341176d12dea2e8e8288ff5174483446b898224221baca07222e01245168a0706ea28cc235825308f30bbc7f0446ba3de11ac6df833f142911ae8f790c486eb0dd4235945f28ba227a235ca07222e253445b837508d611e4399875112fa108c9af4479916e06649e3851888d71fcca2f82fe86eb01249848049136e28b4497897d084609146d585970b361d44860935c861b27fc2628a2085ff2634263899a854342cc8c4429d8bc6517c8f7416787da029432540e9913e24bca2f88b681cf148c0cb819b0cfd032616b94508093177c064804901ce059c074850124ce05cc1a98b332642056c6498b3b05c50a5616c892082cf039c07489030092039c06480e902ce0954280932308d631ba0c7c5c70bee11246748d9721f1059e85880e981920c0c5c9930281cf039c074829d06b2059a074c0e7290a01240c7829501d10a760c79302852b0a0c5b792b7048a354a074c28316de4adc461896e81cf063c99480c908f2177c0c780490c2a039c16c892116a5039e13380e710ea179c3b48855098e2cac316859110e1039e2ef883b1422039c0748f1a831f063ca4285df0192063c8588c6f1a2e37b406b83530bba171c5998ce110f1036606c9124831f03245c9830281cf211c249903280930124a4280e68257) (ReplayFast.packedGroup 6 0x140466f85c705ae02140f9827121ae1b0494d427199be04f428091450af2171c0f880dd0a6623041b141f181ba039c09e808525c645140f88a331d0e2cd4962819304e107c609e9145010a07cc13380dd0bbe1f244c58865258a09cc0c981f084e703742ef813d228a262c3e482d7010a173c2f2413d84e602140f9826701ba02140f9890f0b9a178c3b18745027909fe971945d0f9109ce42a80dd010a4d6c3a987650bce4b5492040dd81ba20ec06e921705ae337c2fb8d5f0af209cc06e8085146609fc26188af0332288213fca0d033222aa139c0dd010a07cc133836081bb337c2fb82d7010a07cc06e85c704e609fc308865304ce120a13fc08503e6099c384427381ba09cc461808501ba09cc4b888b884e7337c2fb85c705ae02143088653050625c495b40dd81ba09cc04281f304ce0f1c4b88383121909ce5ce8bc484e3248c261891083e3234c26188ce82cf4d1484786ac81bb02140d081f302ce099c38480dd1185059e04281f304ce068413890bd02ce41ec39c86c503e24b4428341f1810a06849f5824527c207c20b3c085034209cc743816709862f2c491934f048a1b0c32b91f90c5a0cd419e81db0b2e2d0402c84230abe0f0a0b3c273010a06845ca8911269e091447586c30cae1cac8fc862d0a26076c2cb84fb085a059a139c08503e6099c56384c315ad09c604281f304ce06846b184f70e621ce439486c517a209c485e827284e31ca4042934f04b24b94138845d0a2a233a139c0850a2a07c651c84c314790666122819727c102161398085175e07c4981880f04fe138c315408583e24c0c407857d04fe09cc0cc85a50b52094c87a8cd9120608cc0be81b1010a0c1c67588551bf90c1e2d4880683330ff40f885f72606203c044857d060e0d242df85b10d9606621a4c1f1101e4c0c2be808907fa17dc183892104fe09cc1a483d50bba4a6c0598253010a43d4119880719d62154810430785460c1c49c434987fa203c98181f1069216cc2e084570952094c66c44a9a606203c64a85f703e235ec0be81988693325409685f704a6177487a8cd90312013c1a4895c87fb07c4981880f04fe09cc97180e710b10f1e4378ac284e709cc98181f10c22171416b88510bee194c85b8c970f5e0f1c254825b110e4f3a139d30303e2246c66f41f183e24c0a0a1c14303ba4ad20f8c94b04e607c4261880f10762584384825b134a22e40cd93cf174909ce0f8880f134a0a7413984e1031a06cc973888f10260ff2270c9a5098613844f0945d0d41138666c824109c109ce13992f3036624ac27041f19296203c4d281f1053a20d44b58951120907c64a58859101e07c416c871519bd138e979945d111507c640789a503e20d84a2e88d283e3252c40789a519be2e6434c8763218207c42718a2683e3337c0f8846308c2479488f8813889e03d440946998bce4b540f8898b2482113c4a044e39e624362270c4e309ca138434c44e3a486138c4af49a583ce4b8a15fd1e50d7a465412d82d9168e077415f8123190925865b9895192a22eba482c70910760b7616e890492bb44445af80249297203c66f930303ce0b6405987f32496257498181e70166492c3f9818d1296171400d817d030205fc87a824112c2215494d91d324763a1a4b0c5c52361252e98180b303ce0b643f9924b129625763608024929725444a5818d15b605f487a82411636206c3e4495185b21c524a5c4c304ee52343e48b1b120a2b2a432ca7709862a32241c48310ca2ae2241c4c3090524b604182289257063478e49218462240e11b90f48f5f2574261896086c70d8c94d45e9835a09547c54109a6ba09d412e82430dca1a6c8ac86cd0212076a197c19304861d443a987590d56430434b86e504064d7413a81db22b21b3412e81098212052c8f084c322810b0e59989ba83cf171c16c80891206359416c8c85017209fc04483e303e614342f482c3168e43d40d481a7106233849a883171f360d44205822d046204d48a48c952136156495f93111b32005c07d81e7087a0e2c2b082ad17be0cbc9f687af23061d7c76141e78bf60b0c87a8b4705b232140d48d65017208b42f48ce110620d4464a8089081608c484d85591f36079c662856a858717a42fd8d6505b2321405c80890b8e248441883510816325489f82c31b1124861158cd88bd317ec6b282d9190a02e42e385b30b6a16c4935892119e605cc2f48357266215aa490cd6505b2321405c80891062102c09a81eb0b6a359416c8c85017202245a390f51062102c4a88134865f39743af8ec684ff24ac4908529192a06a416c8d65190a02e4197914f1256359416c8c85017220c44908529192a171c49681e72456094c1948d6521ea08d413f8113091124b616c8c851aca02e48c98633079124ae16c8089125524867cd82d91242359405c8c84920b359406591e50d7a43048ca86df1e1a30ca475c245269e064c47548b58bee33b23b7c56520411c860508c028e1b028439046d98b8e14cc2fe85c28dab492c36086d5120a06c236ac6d903591a2625983d88ccf17345aa92d48c47188c45a46618d8206aa311c62314564cac4a54623925a28ac4da458b86ea188a0dac58b003a01b401080230cc206d42c68dd7047a151404b86d51dba199a0dac58b003a01b40108023036a46fc38c870c836b007403686610d22)))) (q (q (ReplayFast.packedGroup 6 0x9fe03d8349013f08ac3d6407f8026534c009836300fe0f8c9b3407f9f7a004c1b1809f006a3ba401881f100fe191432e80d108b209fc1db8fc286c73efc0098fbd006a3ba401881f11f760f9c1b18e3707060e2ca444383802607c401a8ee900623ef47df8fbb07ce0d8c71b8ca729a63ee21b1c39f09c1004e7de8fb700260e647df40139f7a3edc0f880351dd23efc61786450cba027c2328c0f00260d8a1b0c47d02390d2671b8f7303e23e9c465920285730fec9b3427189be09c213fcd3f1d620c8c7dc80351dd2010c1b483e31f7e3d5465691dd1301082e1c58323041609fca818fbc84ff108c1c5803523fa07da105c38b07e652240fb41279e2200d477492070cc6190c1f58cac823f481c7884111806a3ba405881f11f7e047c6078e3702a63eda053c0351dd219c409380a71f4e08ac11788f8814f00d477480b1028e19c409484a504163f140f880a702ca3efc8338fb7006a3ba405881f10222303c26e86591f82448c23e84a91f71082e0f88231047a3e9c0b18fb482a70c8c02183b52409047e01a8ee9028e1acc7de81110142503c2a18fc11f6e11f48338fb9094a0e5c3394111828e00d477480b11e22044471b80a11562150c3388fb7025212948334111806a04747888ee9016207c40f08fb7181e30a432c40b589ae3d54039841d00ae07c40a6809b1805011e017951c806b3efc1fe80351d6204440f880471f6e02d47de8f55026e3d0c0a384d70152059433d86810e2645941cc815306c2047c84e843107ca3eea0a9c1f1008e3edc05a8fbd006a3ac47aa81371e86051c1fe84d70152059433d863928da38dc33c9129094a50f41e1411f881e4b1c7dd411183e2011c7db80b51f7a00d47588f55026e3d0c0a383fd09ae02a40b286810e2619e489483e31f7e101c1cc898108623ee420a8fc5047a08dc7da8fa505721c3c252909a816b011c7db80351d623d5409b8f43028e0ff426b81f1016a38dc01780a102ca19ec31c8061073a3efa05ac0351d6204dc7a1813b008a0ff408f83af00d604447888439016a135c68c8d1b07ee100c7dd84e91f8212bc20c8152823f00d4758813b008a0ff468c8d1b023e10cc201806b09d20444244411f870610e2023c0351d623d5409b8f43028e0ff408f840108ae011c0acd0d51c6d011e7dc84d703e202840b2867b0cfa18e40238f7328820e5c7df404795be100468c8d1b1eb6082c0238fa71f4a2514714411f806a3ac47aa81371e86051c03a83fd09ae07c47de80a9023e3ee402b84111805047e08f94d31c6d047e01a8eb11eaa04dc7a1814707fa135c0f88fbd0152059434087130cf618e409d8d1b00b2047c4c294411ee62a8c952815911462c4c1d48c6682b30f8c1fd827f0861047e0ac8fbc806b0ff426b80351f6e047c71b8f5506923ef40ac8271813207c471182710c763f0433e8c3a86930d247a181391eaa047c71b80351f6e0ff47df809909ae07c41e384571f720e5c71186370c76190c33e816502963ed411a822f1f4a24647d34457874e10e21e3c0290132346468d83e307fe01fc27486471f8219f4a0743499eaa047c71b8029013201ec1fe84d703e2048c6c281410cf619e430286390c86388c03f838b07c6209a0fbcfbd1c6e05661cf8fbe823f3d540fb8fbd07fa00d47db81591f7e01ec26b81f109da13cc3028141023e3ee41c9841106920f0e08c8f108693052436d845d0ced047e02683ab08fa047c06d806a83ef0ff401a8fb702b2135c0f883b5078e078478880db1eaa1b6c33d9143023e0f0a01ac03502b3026c7aa40359f7e0564788803506923d0c1fe84d703e20e74711863b0cfa36147aa403582b23c447aa81f71f720e3c01a83e307d23eec08c8e370aa23f041bbc4b307b900d601a81f109c20d220fbcf5502b23c4401a83fd09ae07c40fb83e300fe191c33e8165029a120a0fbcf55006a0ff426b81f103ee01fc32086470dce19f40b28095029a052c7e08fb5226e08d411e8fbb21e653ca0fbc3ef07d23ef422b8fba82b30ff401a81f106ee1be432381f7185e01fc7dc8fbd07c60fa47dd909d094a115c7a1814f02b1115e89b8fc11eaa154422b843886ef0ff426b81f10cfa1b6c7aa41f786320e3c01a84d703e20ddc04a841f1f8a3d5461f82311f4e07dc11b8fa489c3388c04c8c608953107c8a9448388fa3f0222ed123033a0ddc00991a084e302a40f880291c4618dc31d86430cfa01fc6ce8d8507c609c21fec3fd0109047e02680b9023e03821fec1f107fa3ef47df845d0952120c06d884a89070ff47de84831f7d12a61cc839f1f6e38dc026806c88bb3f0c1c58fbf07fa3ef422c81f1088e11747dc8cd518de487471b91150d0a128c241c4e71ea911761d48c6e88af0ebc71b43fda6c610ea1e3c11103c10f0e5f68f4283e307c47aa438387723f0a1b0cc451f7107c607d81f11c6e0d8478880fd23ea3ba21b1c3ef0c950d861b08ee902163efa1b0c1f10693046471b4307a3fe3222141d51d0c7619f46ea427f881e3eea139c47d1e2109c67a1943b1f7507f62c78fa6818f0e741cb8fb71f86031c7dc41f1821e3efa06ecc7718ea1832042c08503e6099c06e808517a22c6c74087c9131e1c2a084c24303261d8c3b686ab21820424101413d85a609840998eb7212a0b6c0ee81fc81bb4c0c740813d04fe037209ec1f1027a) (ReplayFast.packedGroup 6 0x38da01ec38b006200247de814d00be3eec0f8831f1f7e3a3437c867d184100c67df80311f6e017c7dd80351dd200240218f4300fe01e420c814d014e38dc01e8053094a43847e182d3246e051203fc05f1f7601e40188fb7001210640a680a71c6e00d47748465063607c41c583af0c4a3ee2029c0311f6e00247df80351dd2119426e81f100a61c7403f838b094501fe7df805f1f7600240188fb708320c6c26587272372315c1e6405380be3eec00487250995010e05884af0cea47a4a084031a1aa38dc7df805100be3eec0048419029a01e40f884dd0e41004601582828013017c7dd80351dd23f047df8009082e106c7dc8fc50062004471b802b2a3a18d40ce847d023d00467e0805f1f76002420b8fb9081e3ef401a83af00223edc23e803d806a3ba47df846500be3eec0f88f11023a02bc8a680bf1d6100c67df80350716031c71b8fc3245e11f400e811d00d500461b081e080133efc7e080091f8a00440638e3700623ef400980911d6100c60048fc51f7e00440638e37006243547db403180123f147df8011018e38dc7e0805f1f760e3c7dc80b51d6211f40934011813e3ed40a58fbf00be3eec03c80351dd2044401e80111f82015c7dc805304e500460048fc5013e3ed40a5805f1f7601e43828677029607c40b182311f4d002604f8fb502963efc02f8fbb00f200d477480091f6e004475880310136004c021815900a20312021c0351dd20044758809b013e3ed40a58fbf1f82017c7dd8079008638dc028839722d63ee4558827280870e2c0088eb1002600d4774809b00123edc04f8fb502963f0402f8fbb00f2010c035811d08fa3ee402b92091f86190c8a4807f044500460048fb71f7e3f0468c8d1b00220e2c0a38e3701223ef456f8401019d051e1cf83971f7a3ee420084568023027c7da814b1f7e017c7dd8079006a3ba400881119c6e014401580a1018b4374a8e401180123edc04f8fb51f7e3f0401a8d191a3600447dc8057018a3ef456f8401076a033e16c81bb09d210da062c14b00be3eec03c81f1180d00461d5847d103d002604f8fb502963efc02f8fbb00f200d477481f1066a11940538e370022002402b8fb9017e3ac405a80c507ca3ef423983af0f89031602f8fbb063600d4774803903e20d0c377861701a102fe1f491e08023017c7dd80791f7e027c7da814b014e38dc01a8ee9002202d4758809b07d2339c90440b587161862008c05f1f7601e47df809f1f6a052c0538e37002200f6054809b1f7a3ac491b8fc28023017c7dd80790296029c71b831b006a3ba4232803903e245ac9048cb50cba1bb48be867706860f8c1f48eb1007a513c0f98163181e3e9c0088dc924b23e92053c051073a028486e8046813f3efc02f8fbb006a08d47d280a71f6e0c6c04f8e37024201441ce80a1008e18d431c86e7047a3f14a748771028e05242528f431e22438405f82f101f1027e04f823d1f89027e053809f046a08bc02f8fbb1f4a15c47db8fa71f860ee48a48f731ae61a9c1028c570189029e04f81591f823efc02f8fbb00f200d477481f10142029c1cb8fb908fa3b1478840a7806a3ba4015809f046a3e947df951d0c6e190c0538eb1123208bc7d340a78c6e43dc31a869d0c72028401a8ee90056014411a8fa505b6017c7dd81f115be08f411781f31f8a43cc7d3925929d207946b98011028e033a04fcfbd047a3f1411781fc81233efc01a838b072645341b08fb880bf017c7db8f55006a3ba47df80911e8602c40f88c0f0cba051c2a680a71f79017e02f82b91d61024602f8eb1013e3f047aa84b322963edc05a8fbd1f7e02441f18d81073200d4774846500720c5c19483431f721bb438889808123017c7588fbf016a3ef404f8fc11eaa139c259914b1f6e0e6401a8ee908ca07c41ec9137062e02447dc409f816a3ef47df81f109b63d540a680a902ca19ec38f81111f6e082c04f41118152136c0f8814d02ca19ec38f8399013d02d602f8eb1016a3f041fb8fbf1eaa0f6c26e80351dd207c418b832306523edc7dc8465071e024205ac4b321dd017e7df80351dd201ec0188f550136017c0098fc1016a3d0c25990671f6e1194a5e8f112052135c91540b59eaa00d477480131f7e02c40a380a70cba19d40888fb70cf2419c8948e38814f19ec053405f878a017c01a8ee900623efc0f8809b029a1374620801302ca0f8c0a9867b1f6e4594a0b8fb9075e10e202fce3701323efc7dd80351dd238dc01581f100be3ef41cf80610c761a1404fc4db006a3ba40f884630945017e7df8e3700be10ec01a8ee9005607c404f405f9f7e00d47748e37005607c402f809f87c60fdc1f98eb11f6e0e74270405f89ae3efc01a8ee91c6e00ac0f8809f00be18ec34280b51b263eda05ac8f51f85027e71b809f11ea540c5899491074e228c7dc80b51d61027e26b8fbf006a3ba401581f11f6e0e742328c3480ff3dcc0fd8fa700f6027a009c15d03ee057471b8013006a3ba403f80b11e863ef401881f109c20f8c1f38fbb06461a247e082711ea90576009815d0eaa3f0a0aecfc302ba324c009415d84fe38dc0f881f70ebd01fe00980351dd200c40f883630646082c03f8e3709c2388c3af83e30c6e07cc87b80d108b20d2413f804f02ba0da429483c0869300d4774803103e2004c1b1820b00fe38dc27083e3258d)) (q (ReplayFast.packedGroup 6 0x9c60f38048849f0b64952420b89fe420a102c1ad1f1507f61c5805d0a6a38ea0fbc34d21bd054622385308073068427c825b03be474485791730d861af401c86490e6e465492b93450aea15dc619809d07d2106c0a8917683e341bc49841e584564c420dfc2450347064c81d935c833f066c9668518832b092c87841838336092c0ed886b0d2905d60cd82430ece145a0b5d0c1049d058e56e8d350dc22a9c17e886315b505869f4859282bb25f482f8bf11fc1026622484bb07f20402002c09914fa00120accd130091054e440858310f90536671881c8293224c98d414785ae2042018c5610061050e2fc82d3254a099a093c60f2681048617682f1002d047e08f90d70711047e1c49071065a14ca08ec5030a6504462ee829a81b7171c96140d3a0e624bc4db8193145900de3f6803681a3188c7c840cf8c1a16b416240c78896440a062d15d06be04aa05fd14d12f502d616781eb05da0b22058c1eb1ad102be2bc85f70b8e079c133905f275e005a053c2d90112050c5a3409f952e160c54c405f873a0e7c71940558b06092c3a7401584aa06b402f80150122027ca2f80a71efe0ad412a81ad0122027c02f801528be029c7bf82ad04ee237c1c58f8b11e24b9c07d80550a323e0491e8e330e720ea41db84150d363e0c71688b706fa02940ea86fb0dfa43b431f865480ab517c053805509fa144c39c869b0d6222dc0ea81752721015607d8f7f055a09dc7c58cfb19f220342cc85130e661d442c985970b02015471683b100ce04549938312814f091c12288a4813f017c00a809103662532048d0730029015629b8415014a326ca368f830c6a152c89681c31ee100560d6825511ce00547a5805f00aa02442b6801504aa239c2b28537013e1efc17e86df0dc21d942f1859b014e118c858896e814f4304053409f835a0ad47bf87bf006e0bf436f86e121821d942f1859b013e390c08680a784de28b204fc38b076e53741d880a6802b02442b6805511ce017c0d68255002a0ad47bf8037092e043c4b78e43076e31ba01bc8031032064c3fa4015812215b41c585650a6e0154473805f035a095401b80af01620ab405a8e2d017e547431a8637224644b4341809f1e160a4c0898f711dca070c00a83471f020ecc1d48f870e923e0a04fc38b013e547205fc02f00563e0477283b30752044c7c38f830dd63c2a05ac7bf016a065444b819f116102d61c580b10a6e02d408d8293051e02fc050951d037e18dc31d8ee71f521a0c33e814b018a3ebc1d983ad1f56446c7d640c581f6308205fc0fb1c1a38d472281710296070c345868f0d0619f405f8c211c9502fe1c583b3075a391c88d8e48816b02d4054809b014205847258e030a460114219808a816b0e2c05881130a6e02d405f8e171ca2151c73d8e350cd205c487681c2817f14dca8e81bf0c6a067405f85471cf63c8205fce7b1e1d02d61c580b1022603ec29b80b51c2e05240c183851c9102d608980fb071614dca8e81bf0c6a067405a80c5017e152c73c8f0e818b107c73d8c9b1e2d02fea8e8635033a02fa05ac19d0716044c1d480b5017f39e478c40b5a24614dca6a40b18a6e06b47bf8e43005a0284a8e81bf0c6a002489185470a963fbca6a8fe4815f06b413b85cf055a178c7bf81211c861da43b687bf0196014401680a12a3a18b43728d230c720be445889470f4a052c422952520a100de048856d0716159429b88e7035a09541db83b90762029c1568277006d029e7bf8fe31fce3f9401d81a308ea0c6475d86f51826513a01bc0910ada0edc02a88e7035a095408b8115006e3c2c76c8f1708ca11cc4b7403784aa02442b683b111ce045c1dc83b70aca14dc02a81ad0162197c33586fd006e3e047c384751f0500de32f866321ee02bc07d8055006e029a058ceed1dde3bc40b5847481230154473805f035a09547c58fed056a0ab413b8091125e02d478f80bf022e02c477a40bf835a3fb405a8f1f02923e2c0ca827701f6393c08d80a101b625bc24990fd1b9502d614981150ed502c60ca80fb015e197c33190f7014f118c068409f8c6a067473c409184aa239c7af405591ce095402a82b51fd10156473805f01221efc07d85e70eda1b9417e921302961da431691f90ec61aac921859309ca10540538d2f013e01543d18da10f1d029e054879b0f3a300a048c8e7035a01fe12a8f8880bf09540d6889d0c46237c478805f17b626fc44e82551efe0ab413b82b501f60e2c29b807f11da279c3b380910d2a1d4489681db0b2e18d4052946d1f2e473a03fc07f126d027e0548c0281231d9c49f8695202a075203fc4d701f602443b3893f0d2a076c03b805100fd02467c48f8b19f633e48588a13097e131c2318461143a28147728f81247a0ccc02680d307521604993802480ff1d9c4c486950dbe1d440ed91f722b24144052814b082a300a02fc255035a22743118f7f056a237c1568cfb11e20214287889a80a711fc1374043896e147c7b5403d803e422a01aca9b1ec100c62ea8013953e356404240099eaa00c40098eb1006a00240288630801300240188fbd09be02a402f8fbb0832053403c81f1180500d600480311f7a137c054805f1f76106401a8ee9071600f47db803906360f9421887110dda501c7df403d807a3ee41c5803100123ef426f814d006a3ba41d58fbf0022) (q (ReplayFast.packedGroup 6 0xb5c30885d50bda0aa43fb90bd0b8a116401c8869080e1b5405f88fb221a24cc24a80d322e100e622c8084804318442ea85ed1bd20aa485e84d7004218442ea85ed1bd20aa400790bd098600e4029855b13320da2029cde905521fdc47d849b09ae184465283670c5223f421388768073130c6f482a905ae003c3fb88fb0936106426b80f10c2242f42e28c9719da418421680530196345c3c58911121a1e3446780391121014e2ea80530d8602143808c6f088e345c19a8ac906e60e82078c00f116d03be30885d50bda15842ad81b4804310bc042401f8a4e159a00cd3970785003e0078de9020a06640fc8019060203a42e28de905ae175430885ed0ab61ecc15487ef060219fc00f90bd035a123c6af80f10042280c24482ed096100866f482a905ae17142ea86110bda156c3d987ef060219fc00f81ad091e357c078812305b6152c2678037232e0bb441b401f88a6492c8aa942119b2123c2a440198c2217542f6855b03f203fc6f481ad217a0b5c1548ae30b8a03bc12080191622357c00f801b01e2008463780e1028a08ac0ae822d22ae0f9a010c5d515c61ecc2f6855b0b8a0db42238efd2692095c01040f1a78610146ff4021940604d427583e7066a2b4468b80cb033e2d2413786c30c5a165c2168bc8803f17545718b110b8a17b400c80f90f661fbc2ad884f045600949e192eb003e208422780f0803f06b413583131e2621ec02e80d31c41006600f80190042114c8aa8b11104220242a4813f1dc645b20fcc6110baa17b42ad87b3194a0be40424199801e082c85e8de9055218442ea85ed0ace2664042820b217a37a415486110baa17b42b38999033207e2105c19904150a062638b76849b131c532420ba17a37a415486110baa17b4217808503f33f5415b4199833206d630885d50bda0b5c2b381b50b7233b20ccc6110baa17b46f482a9217a10bc4348084820b18442ea85ed05ae37a415490bd0b8a07e41058d55145204147898a3313b606644a4906120c6246c6668089104633fa082cde903f242f415486110baa17b416b820b085e283c6aa8a29103a280419f824d0922289c203886123ea443408283c6849b0cfc85e8de9055218442ea85ed085e35541fb881d05ae093420d86dd0986289c9528fe104a615fa126cde9055248741dc897d205610ac513420b903a17542f689f30ace26645078495083233b445641f98c2217542f6855b0f6637a4154881d05ae082c5a4805d049a1fbc14081f912fa39b42168a26850337a4154881d217a125424d8a0d144e0c5c68b41f99bd20b5c15487ef103a2d2402e86110b8a10648308d5f035a251c2018e31048a381c72681f904563902126c5d50bda156c3d98b49103a32944ff8367141a10a424a83391cc65374815420b8c221ecc6f482a90502093419285d50bda156c3d98ca506ce10d476086a50416196c815424d8c2217542f6855b0f660a0465283671bd20aa440e82d713d6093402e8495067a1fbc73142818c221ecc6f482a9103a17542f682d7217a171478987ef050225f42758407221a1e0464e84031abd0a0651380851bd228cc85e86110baa17b43d982a9103a31bc2238d17219e2b242a28281093627da140c44b1bd218442e2884f05ae0aa43f7841920c2357c05d818907f23b3c3bb805d1119093665289f8841717542f6855b0f660f8c19d8ca5086a0d9c815400f801e14dc30885d50bda159c105824d036b0b5c3088ced0bee06d2126c3251bd242f429b85d5055218442f6840f0acd082e00790bd0c2237a429b85d50bda159c16b85b919da0aa44cc844c83af08e445d409f8af611442298831125a0092007d0bd1bd20aa4874842f0ac20e2c1fe809f001e37a4154887b1742033429f8bd881ff37a41548611217a171483090631236208c04b409fa17a2a4c29b90bd09ee49443988729010a4764269928515322a0c534809f0415003e0dc82590ba213dc0cd92510e621ce436387230d361b1414082850a7a08740ea81d7255a05542c3824d01fe003a0dacde9217a06d42d782d70552208c04b867f2459106e6f482a906021fc49258d992386255220cc7ef0db90ff61fe8a32881f2664042440785ae37a415490bd12fa04fca6e8ee312a90ff62c185370b1a0fdc85e83fd081e3f3a1fec6111bd20aa42c185370b1a0fdc2ea85ed103a42f41fe897d29ba101c207c1b9139d101e7ab810f1c790ff640e8a27093612442c184ff13ee273c50a845b18a2281a1fbc239045a25da1f5c691235201b21f4d24b1b310f9e236808487cb09bc51943cd888e2b22082c10f020a386a1e3cf651c4e041c78043c38e3611ca1e0d1d115b50ede83d8a32875f1b7c3a894088733092c26c895e87071abc0f3825486fb0cec4164371a14a1d94885826c813304cc04c436989ae02121b1c73303360dc21b0c16918de0a444cc434d831a032c381804886933df40244099813233a201ec0190079011e1ce8046838f14240e343478a0225d21a1c3291a221dd2139c7cb04e50a461ac8290866707443bc432d87161fea020c04111fd0c7e15481c4862f0b5c30980fb0b9237b463784f3038a01a4886861f056232742ea8d59088a4a948b78525105d0c4e16985f91e2633b45a442f98c22209a162c5f7036a4dca15cc5fb122d029e8f2818d0196029a13fc02d1d2225fa139c0a90f05) (ReplayFast.packedGroup 6 0x4c42b1885710a601ac0a88d4b064241c4096836a82a30b64244873f087a06ec2744131a162010c77180a11d1e10fc46e40f9a162010c15840f785b2055c05090c9194903a67928e57020e4062063c2b12035028602190b12432028402180c701d2039c637835921622d942c682b10edd03a668b80c704a603a40508c6f06b203e407b8bb481f3031c0508c6f06b60d2c8588c5100860b640808f8f026e03ac158831481ef31bc1ac8043151e03a462883350bc61d8c3998b6281d7484411440e9818e028402192da818f031c05090b100860acc6378c5108b2135c1c580170bc22d942c684a10e3a448c12f9147202e504c80983a9204100d61798034818f010c00b80e9014231bc19a804305b231445ef80c718a2467499787391a2e1b1406591e504de42b412b93fd148503a60508c6f06b23144021844703920c3407484c5151e2a1412c91b3231903a653191b31a45028663790b10086111c00785d51a2e2b241d482ab0be501a601293710595010e22380a101d6010c858806d18a231bc1a580e90bee0f7c04b80f70bee177411c8069090a0a7c243907109aa25f415a4069809e01a207bc04f079601a607b806903d101b685885c9088e177405080db008601b407580f90ad2046625382e481f31fcc45e406d80da03a62e485dd0086111c84280db260a06c2036c04301d2028406d806d004632a468b406d888e4c142db85c91a22231403640e9888e0e1c236844700864c1406d836b162208bc0744043a1620664637834b088e217468b80d701f203ac2ee85c9004a010c11990c7056a17f487382e28087111c0cc885d18de0d2c68b80d7004a03e462880eb0142177416c85c90262121487f83a9074e0eac963811903120ad414d9491047a08bc110925b00863f5c491413181f203ac05085dd1ef631bc09880f901b603ac050847d0bba0ad414d822f0382232c2b281f0823304640f440f98b92071c2ee81990142111c0988cb902a206240c2825305de03e20e3c19918a2111c2fb846d228e0bbc04b41318332314422383cb01ee04c42fb846f07ba04640e341318332111c1e580f701421724a2481308333345c06d80a10bba111c2e481f90bfa32e40cc90c7043e142c5528c6e8333066410fc1f90afa036c22380a10bfa17246bb909083e316340f8419981b602840fc85fd0bba03ac2be821f0ac608fc15d84350e3623cc0cc423f8b9221d42b1871b047e0dd415a843903330e540cc423f8b1a2f7c5b2906f1f8e11dc2c582b4843f172422385dd0142036c0fc85fd0afa0cac98d846c83f307e463782d901421774223848706420e2410f8249220a2c4210fcd07197107e606d80a10bba111c2e480f718de013403581e9154a0dac795802483d317dc16681c785c6470c04b41b58312089a06dc0db290a16dc93381e70bee0284223846d228e025c036828d11ba07a40d3936e80db01b417141638b6e06d2075c0a1088e172463780eb06be0d4c1ac81630bf616dc2fb87ab0ba6451c0dac3891189058e07580db98de028422380db052103ae05085dd088e172407580f50e960a9c14f85fb218e3a52075cc6f0142177407585fb0b6e17dc3d585ed02c6022459341638bba111c2e488f3228e0ea446240eb9a2e31bc2239449014217742e48aa5287e2bb40c48b472636071c30185ed0766483c05084470b92177463794491a2e2a940da943f15da06245a3931b038e180c2f683a9090e1c1c07593670196058c10f8b69066a2adc4fd91e50d861cac5b141638142111c2e485dd18de512468b8aa5036a003ca1f8aed03122d1c98d81c70c0617b41d484870e0e03ac65c80d7026213d40658335048207e411f816313b908fe11f8a33145a1444399875102c108fe8f286c30e5613142888b7a83f3289c56d91e50d861cac2888bc8838f0b642e484470bba345ca1f8c6f289202845528aed03122d1c9528227026e040499441b5814217742e48c6f154a32e468b844728920b6406b87ab004a180c0c08189030a0b0c1178220818f4bd451340a198de099413185bb1bda3b74063802504220d3c190834b28a645340e381f9217a1fcc1ba84350ada06d440b828b05120a1c7379037204640c47b48f371f96028403c8417020646620fcc1c71bda098c13280c7004a0c841a781f91a2e4d0c09b810109a9082e2b3875a83f337b41318265018e00942dd8211038e0d2c1909453229a0d3c15a81b5886a15b41ca81b5033107261528bc6838f37b41318265018e00941a5832128a645341a785bb042217744799265087213cc3ae8199212e06d2063c261018e0aec89340c78bba111c6f6826304ca0094190848705160a5c063834b086a514c0e382d90fe601c49a6875d0c0623ec3d5856d2921071e13285bb0421031e22380c6836b072492241998ac620a2020c5dd0b8e0e14020855d007a071c1ae415d98c6319430641238bb22b8a082c38d191103fe0bd8e0081f3163411f40f19dbe01c2077d0eb12f5014e6cc8cb303ce492a01cc2a125a50086859919c801f003c010803912023f548954039a17a18446f482a90072021447e8fd508d500e62ea85ed085e32942ad89988043008407886111bd20aa400787f7217a1714077803900a631bc68b833501960c5c48f8c9712461d3456d40538c2242f42e288bf121a244412c93d11266224201cc0ef1bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x32c19a819e812f24740078b15012602345418097171e12345d8860f0ba62eec058c055177d025e8588092811b171492a85d7054e0232049c91d071621cc23d805d093e126c5c78bc11762003c2e4860f0baa111c6ac92651bda31bc58a8093176e174c99f851d06a62eec8a386e904962b4c62e8a831666058c1484093a4ca2c5448e82ab0086287c0ba89a6811b10845d885f1091a17ec43c8b8e80bf287c12c82f50a1a269c0d0891d04aa06b447181bf00be3e2203bc0771782287c03cd45d123901de50f8077123a11640cd8079010a119c43f89a1177501de22c8b3d067a01dc0c681a1134e4bdc2be82d9168e33640ee84c317624a945df871924ed01de2e2865700ed01e62e28f9d00ef2b4c04283030c1e3c4a03ac32906621562039ce3b1cce14e473a401d841a48d2008c9650091002e0448b2c80030044000800b05ea005c3f48cc30e8e1d9439785e30bce443c19a8c6f010a1f7425f8497018210943c240118fd2000400887470eca178c2f387e50b9a1f9c00e87d509821f8426281910fc500760009145267e1f2c24987dc80230004005807900e601dc3f285770b32167c2f187630d56430466887a10f5209b40c682708017000400585e30f5200042e787b1003a00042e687e700161f042f387b90bf209840c380110f0a1f9424b815b0fb900fe0218084803b053c000800b0bce032c2318d170fb900463ca87e903360042005c7c10016007416a800101ce1f9401f86130fc613140f387d4807f00fc864401d8ec643043d087a90f2a4d3c3d8400b80021d8c35587c100e601dc00e807528be002c3c340758ec61d143e0801d19861e7c03a92cf0fbe12fc01a87da80eb1d8c00e874519861b3c03a8a32803b1d8c3f2801d011a1d8c00e8a32811b1d8c046809301621e7a049c7630d5601cc03b81ff048a1e42046c6cf00eb49743db401d8e8a1b3c860800100f201dc6d885770fce167c3d4879524ba4d743dc87a10bf209846b482eb03da41b42de87dd097e3adc3f04011a0f63514661400b848a07fa000c7eb029200040058267001601cc03b87c10f421ee40ab87a8801703dc04240018b8a0234005809300ea01e403b84d70c1e000416c803f20c24a9404b820f02363d1409b8eeb1eb200747ed84f30716042c00881651c7e19ec1da865d0cea3f6208dc03f0b8a183c830812707b9025e2e2860f007e418408d8def08264b1c04b83dd0825046e039807902360b6401f92a5041a3ab41048ebf03e608d4764807300f204ec1198eb28277135c03c8073039a1ae4753411b85b2050401f85c50c1e418408d813307b9046e2e2860f007e418496386f3012f12d4259928e807f01e403985f7195600fc0a88c46807f17dc044803f046a0f7404b403f995601e403b803e800301e403b80011956473401fd00b1a9100060a48000803b10e49074001a41e00740cc81850c1e135c2779107023602e409b8001007e0ee41da907d0bda045c2d9914e80030e2c1bb8001012601e40398ed31d4e0a0c702411b8c16051456f944d0d0e15fa00ec199030a4a94169920f003a04e409d811b0772356209dc2d31b6a438200ec87f0716135c0dd813b289e022c00e817f1b6a0f620bfc09300ea01e47a38ee11e7a004470f411b823625540bf881c83771f9c03a807300ee3a6c11982371d323a8429c8e9d075a3a7a0ccc60f1a9a06163d4860f030a4a946ac819919da174c29281270fce31bc0dd84c709821f5a0ccc60f00e601dc0cc83e3098e32943ec87990f8e0cec9f141998c1e066465281c08333183c2e287e51e2606643d041c180e601dc3e787cd0f2e1f0c19e93e2837701cc03b87970f761f4466886a926f906660cc87b51a5e1ac43ac81b58c1e42d20c2c2d30f4201d40398077030a1ee20ccc07500e601dc0c2d25d215e1b4c0c9864919a21e220bfc07300ee1dfc3bd877d02af4974369864919a105463518632829f1b4492e4149801e1faa098c035010904b6042812d28be289c0988335097a33a450f4131853a517c2e4911f146212f450f85f70892365c427412da8be4462080c5df0029037e6388c5f0b1e31e2059c5f912b101ae190931a806b111c237813105b2028485880df088e21c403580f7008602cc159801711060bcc54d90091ca6043c01a40b38262111c23682d9014242c406f887100d604b407b80430b9202cc4498353064217647fd856307921cfa059c0430262037c223846d025a035c07b80a10b92053c6c680b302920404a418049265d053e2ec844705b2037c43880d7004a11b405080f71ffa10fc60d4131888e11b406b82d901be21c4858804305b201a41908a030b6a1d5a096c0df2162028402184470bee16bc2fc8ac91046025c88682f30e3612143368665049208f426a814f0d5e16240e240f7a162028402184470b92175468b800f159203dc2fc85fb0b760bcc39d8343012d03de63790b11a2e010c22385d515920c8406b82d901be21c405085c9004a01a46c68189168e05241a3836081bf42c402184470b923b8c68b80df01ae04dc09685d518de121c593832101ee00946c68603036904b668b813701ae037c85880a10086111c2e480f9025a1764918806b05c639dc098826b02fe062405982270af63cb4637413181be17648588ae326e104b663780f91a2e04dc06f90b100863b8c05085c9164e) (ReplayFast.packedGroup 6 0x2f5ca42834905223a5c29481188027004463783351a2e032c02185e30b3616640208013136e144439c86c5008609bc4a64013808200442f3801318a242c401e945f057a2d2201ec81d093e27da009c011007a010406a801324f2517c2608b7a81ab322c240931c8083004499f9485031e004c02084c11661010600885e7093e1304858885e807b0044021803d01aa01040a440d5807a004402185e70932127406a815114ae202c096887a81ab00f40088041a67e063c994403d8022010c22385c90bce178c2e685cb13722f340968499093a2f5c5a5887d0692434468f908501a900462f185cd0bce00440b19240802301042f385e30b96021400885a301ea0e440b2816b0b8e140401e904702eb079c21c907482d7114c418827082cb02140b28013097e05aa01ec1a924d60122008c08502ca004c25f8385008205d42e3857b0a02004401e81f7106105d604281650082178c2cd859917420c0c2be808904f60cd428887390d8a28540b9cf3104dd05ae5d08157922a517450a40418bce178c2e685df0082055c2f1859b0bce177c0b1816500260c0c25f84c1161e266c1238915142a00540d1832f228a165c1cf8b3882cb179c21284810b45058e2f185cd0bce49fc5d1842502b712fc009404193164904a558041025a20f40a44157810a296c2f385a3250a179c2d185e30b9a49fc240830282a32d240a7c12d130505262828bc8827f17248428bf9215211c209dc2d720be04fc8e58660824f06341b886ad118e017c12292fd098207745c08d690c9a2afa000c0011805049600082e68217000409240f7800242e2060c001183d02c60009268813f000430d4097a47e25e4125889e8127491c8ad407784b2091c612932500ed0236007856480f31eac00782aa80ef06bc826405f923a01e45e0805f167a01dc0b48bb7143e004c541825903364f3c5df407780f22f0402f8b3d171e01dc049401380f22f04009800f1629004e50f80791782017c59e808d1776004c5db807709ee2e3c48e9251049625b439980cb0ea2356c2cb8c2d2651004e03c8bc10bae017c59e85610025023603c8bc100be2cf4046809380622eda046c05f167a01e45e0887f1762157c210887302be287c17a850d123a092c8bc819b0dbe17a44af836308464a849944079943e01e40469389134d01e602f8b3d011a269c03c8bb7012e03042f187632182024c5c786ab19c609d48e88a8301960334569887305a6296c0a28b1500f61342049c0932492347a04bc079176e017c59e8bb1098652145c7408d811a2edc0f3830300be028459e408d87ea01dc6718b8f00862a0a02fc91d00be2f040468bb728ba287a046c05f178202342f387632182025c04f818d25a2287a04fc097123a017c5e0808d0bce1d8c8608049143e4d3c07b409780be2f0404f8049012e2eec48e808d0bce1da431681e7134e46049ad409f943e025c5dd8a8300be2f0404685e70ec643040c691d115a6027c6b483a3177d027e48e805f178202342f3876923f2063404f887300ba076c1258b14813f247402f8bc1011a179c3b190c1143e06348e88ad3012e2eec5418187162a092c48e805f178202342f3876923f207540db8a830ec643048e88ad304c217344e640979506025c50f891d10e6017402f8bc1011a179c3b491f90ec64304058818d03b6474456985f904c241b4120824b048a2c544d382cf034e027a058c50100be2f0404685e70ec60e2c024815905f62e3c19a80cd08d23a4c2d040979506176c29b891d00be2f0404685e70ec6430408582a3012e287c02481e7134e4b5c058410b962a287c48e824b00be2f0404685e70eda1b943b491f90ec643048bc91eb029603c40c68193009203de0f389a681e307548e8817705d20c2c0e14097831a017c5e0808d0bce1d8c8608a1f23a2061c569405f812e017c2ad8d5901ed017e48e805f10e601745db800f0215017e04b85c5123a003c58a824b01e22a0c07b860f0ba62edc50f805f0336206c1be8ad317ea2daa07bcbb1085a24740078b15011a0e2c21e84d5073240f2078c08d071649541538bb1087a316a04bc91d0716025c078805d10e603dc54182a7041503de48e809701ed03c604b8bb7123a2eec1c5856701e22edc2f7810b962a060c50f40f19506287c0dc816b03361dca058ccf715a5025e48e8bbb011a025c439805d016203c42bc851b0af62dac5df89a70852160c12285950ea21d4c3a286ff0e6a14541d293cd15a60ce454183d1260103c60078a1f162a2474125809710e601742e2808d02162ec43078127084610a45b580f1070618347268255042e250a093c08d10e62c5448e824b02162ec402e85970ea61a5c37f81db074a06340c98335134e05cc2db8cc482370b4c952410b885a057c4af40b1923a025c439805d011a0e2c0588a830bde042c29a8e708217247458a824b177615ec5df858d04aa160c80340b190e62eec48e80b10af6269c4c88a1e816306e413b81cb03f9025e48e8bbb012e2ec492a800f150602c458a4097923a02341c584d7085a025c4d3824524c609547ff8435267e021204bc42d09ae2eec48e808d0716498c58a824b012e3ffc26a8a81150608b47e4409789ae0e2c0f38434812701249cc82df02b10236049808d1782124c1e9408d812624740468a83012e03de5db8077171e287c12c8d1718de)) (q (ReplayFast.packedGroup 6 0x9e4075c14b17e5038e01f80c30b8e18242e285c90c0e0e741cb8da91ac20d9c20081d307c608a462181fb0e8603ec19640d597ee34141cb8d0a819f011c06785c70b8a334a067cc231be20e1405cc6090c02181c01f80ed02ba013427880dc808f030c6c88d71184602dc68681d31b4602e46dc85c70c1218042e28cef0622011c31e86bb0c3a07cc00a4047808e37c201dc0d5181a00ec5fb40b98b8e171483880b90766158a05cc0b71a1a368c6e680b1984600b40618d7103a633bc0a580b1082e376ca3988d1189902c661180c31ae2028c05c80b0816f040c05b40b9872e37c205bc17f0716033c0c680c30b8e182430085c50b92181c07183ad28e2308c6b88df1005e03ac06e94571a6e50e431a8637033a190c0898d99016e02e46508cc1020e1ef40a68882822706740618d71022632842e394571a6e074405180fb23e6368c5f68cc1026e08d462689191aa103ae0bf80e3075a526a071c17f01d6038c1df40f5a17e06b2071c17f0b8e17142d5856501ea038c1e540f58b8a171c06785650a6e06b40f980c30b5216942e480f507d2515c0c380fb0ab2321c6468c7f06660bdc11e8c9081eb17142e380cf0aca14dc0d681f302fe0e2c06186090c02063c6348c5318be00bc07a82ad05620bd407d8311066608e462c40f58186317c13b829301ea31620c7c5c50b8e033c2b2924b02fe030c3048601031e0ad40c891c3062106462d583ca831f17142e380cf0aca14dc0bf838b0b560f2c07d802b0b8e06b4061819104ee0a4c0c78d2101ea35720c8c1f30186182430085c5055a0bd4188823909e234c41998d6a831f00ac06182770526063c69880f51ad5063e14982770056171c0d681f3018611940c78ccf1a2a011c31a8637225a190c80a82231a7a483461e418f8b9209dc1518293051e03d45878d1d05ee3322075c17f0716033c2e385c51822303461183190aca307429b80eb17d6525c0c3c5c70b92044c1f440eb8b8e06b406186090b92181c278837b17ce1be41f48ca9211203ec0758bed026e2fba0bfc66f007e308c0768df082d7171c2e4832307e60dba067c0cf020635f20aec5c70b920e9c5684103809e030c2e386090b92181c0d687f3193e0dbc20080ea819f030c2e385c51aae30140178d8b0ada15941d6838b0a6e35fc6c380cf001250e407ec63522464612067c0c31aae028c30486010c0e08ec0678d8f02ba107c0868c9a81eb0744a73943881db0e746dc40d5805e00b468140cf8096193a061c0c301aa16a45f480cf01aa171c2e29464819f05ac06185a5019e03d406a85a90c0217142e490e30aae11f427788491be1033e061816b019e03542d285ad053e0c04a3440c381aa16ac061854b15b205ac14c8609019e1804149830e818705ac0db8277019e0bd412085c51b160c0415182931b4633bc650814b01fa220c3fb80ed0022450c3b4867b23f2030c0ec40fd8c121804303810301fa308c62a80dc82d705ac12980ce82d7033c2e2816b1346171c2e28bda82d7171c0b3c0e71526034c0a1cce31459033e117814301aa17141568d790b8e16a430485a70c02181c00b8a9b019e08cc11b8806828716942d685c5045e08b414d40d58b8e17142b280d50b8a16345b28dfc827b172404240d584560352095c58317b1046e4198bd481ab16346fe8d5101aa2f742e388330b92211c14e80110ec61ccc94e8b7d0ade0a7400887630e66144c0c6910f066a1d145b682c71372517c51740d58b06171c5ec84f7053a00443b187331466517c13b8d51045a34dc92881e280ef12f402f403f807e003c06a807700be12fc01a8b3880ef01dc01f85f7049e04c206acaf501aa2acc03b8143007d03564c189f711f6263c5a740998bf2046a03bc9f70256182c30185fd01aa2d24864807712d22bc404c816b1539026606a8b490af204ac03b8ae70982131c5758099161d01de30585fd01aa2d2430190c9130601dc0c988fa80ef04f430585fd01aa2d2430190c91306091c2bc8b31169e059c5598077098205de099805e827b182c2fe80d51692180c86489830af22cc452e88fb032605dc09e84c100bd03560bf898302562bd401f80d50ece2d140c2c751036905fe2be850d169e2cc40bf88fb1cfa2acc2608f3b00bd05fe2638b3882ef2d3c4fb8ab312e2260a095c00f007d03c69bf8a26807f27dc5a8817716a200fc4fb84d7169e04ac00b8af504ee00443b187690eda23ec86091f90c5a1b94125917923d6164c2cb8d53029603c48198585031a14040ac82728257184c16b812b029e338c59c818d097e012445a805e8257297400888fb0ec64304095818d032601240f3898282572e344c3403f826200fc5a48b5102fe00443b190c1030a0214133818f06be061c09584bd1a263e8c56d418f80923e8c554418786be04ac689818d23a233a4556418596a205fc00887630d56021401f8b490b8e289c49e8a331e5212f4133835f13de274c09582e103be344c0c6929b040201ec205417f807e2d240428b5114ba27dc0a7cce3069a348a01fcb51029e00fc14e4177955e2d220b5c97111f502d609980b482cb02740fd825081a306b4068416384260dd20add24b06e905462ef904282930f04513412d9166474446b40d58ece0eba020cacd15d900f606680008027056c50a40118bc61734008804318de004c4dc8a3128be) (q (ReplayFast.packedGroup 6 0x37d2006c04500c248340be8c9f009e009c2e381ad03e600ec2e2800c800b0184906804502fa327c027804b004e171c0d681f3007600bc2e28081000a003660c8be3181a163c64483ef1846309c1a2854518210016303840d0b8e17240068c491b5e18a41c58004801b14dc2c7800d1b7234846de84c90a8a36a2006c537001a18d431b91230c8611d46448c4d189e151462140818186359c6008c3d1aba0c1c00640618186011c6b880c3008e33e40178d1502e2300402290930b8a015c01d85370b8e15b41c58c810c6a44b40de40478b8a00bc02b803b0a6e011406185c70c12181c030808118322fec2c791511846309c349856d008e151437e838b04520246608943308ea52a2040c03b0b8a00bc02b80610a6e011406185c70c12181c84980811a5a163c69b8d390ada011c2a2838b0452349464086352246448423a8d2928e63482040c03b0b8a00bc02b8061005a14dc02285c722a21a2c89686430c6a50e41c5809f0ada379c040800d28d636e2030c537005e01145fb8cf51a1213242c78d051a1a1514687405780ae01845fb81d119e901860e9816c80af030c6008cf9039e3452023c03b0a6e171c2e2856d0716015c0178045018601846008cf91a2a424c02340618a6e163c0308bf719ea343c26485451a09015e0178045018630646968d671a12424c0e8804784fa454201dc0450b8a171c2b28de7018635c42c7858d1bf900be02280c30b8e18242e28607036e00bc2b28233184635c46f3803b008e343411081d30c46226444b858f0ccd011e06185c70c12181c0bd80f48077171c0f981ad018635c468681f51aa100be02b8045008e024404f802f00ae011404e803a813f01142e385c5071615b48f6409d8b8e06b429b809d0a8e379c6e68d0d03a6457a04ec5c50b8e005417a81ad0a6e02742c78d0f03a600b46518dce813b370c68481d3005a02c431a863d22461aeca1981651ba651cc624403b8b8a171c048802f035a015c29b8045013a151c2b6803b0716027c6e1409da3da0ef401f403b807614dc2e385a90b4a17142a9856d0716163c6e78dbd1a1e11d41eb80b08123015c022854b0a9e379c2c78dfc805f015c022802f008f308c2a38c270b1e3062017c057008a00bc6e18dcd0a8e163c6e7402f80ae14dc02280c30c12181c01785471bce47b401f83bd008e08a46869473005a02c40488dda805f07cc02b8537008a171c2d485a50b8a154c2b6838b013a027c0568dbd005e11d437a86fd0c8618fc64480b1189e03fc68740ad8b1e015a04fc0c3212617146f58daf083e326c09280fb1b060ac414682931b36055464c409d818618243038047045251cc04e8d091ba600b479180b0813b163c6878ddf005a02c4048c3d72241015e02280c30c12181c6b88d670a96358402b809104660882048c0c3008a35c42a58d611ace015c67c80618b8e034a02bc0c30b8e1714023864f01fe06b46ae8027187a07cc0824047809e193a022c061016e171c2e280451be2342c1d680d50ac901160488061016e011404e809f076600ec023838b017218d4891912d015a030c02b8d15039e454202bc38b03a6454402b91851a41011e11c80468173030ca8e8ccf198e02c60e99404815b0e2c68291851a05027e1c580c31ae234341df8dcd03a6028c01680630c6a448ca1994c91bb50276022809100c20e2c02380b701860eb41d38d711a1a00ec0e980a300c618d48969151047234da022c061071602dc04e83a7007602441d68d0d018635c40e980a300c618f435d86370c8651c402880470b5216b430486010c0e0e0427880dd0102011405882391bb634dc18d8171013e02b401282350315020668680c31ae2171c30485c50c0e08a462680150c4618bc1f180808163030c6b880a303a608e469b827f04ee525417a825102ca07cc8808c4c813b0244030838b016e030c30486010c0e02746b88d0d077e37340e980a3005a13c424580dd1bb601340b5409d8a6e3642048c0470b8a171c611856500c216aca4c83cb0e0e3012030c0b70b8e17142b68c231a1a37c405c80e280af45446924047808e14dc05b80cf013a0e2c02b8bf71a1a341468583b30076340c07e80c319f2028c2e2943900c233d407d810719fa0ac41498c8280af02741c580cf008e14dc06180911802308c6048c110766015c606831901d607340588bfa81d7024404e8c230766303402380cf18220e2c29b80eb17f629148a840eb98220ecc606831900ae30241c585370163151c613841f06f245940618c0101d6042c5f94091813a0e2c06780c30b8e182430085c5005a02c46b08d9503a6028c031863d0d760c4466e8a41012102c604e80ed076602c46d140ed805a011c067809d01aa0e2c29b80c3077e03b46ae81d30146018c31a9123225a4544690854729aa36f2076c02d071614dc061831901da044c0e78d150a8e35d420f83790dfa18fc0814113805a0e2c29b80c3022618d4891912d06f2454420f8d150a8e35d2089c38b0186040ea8e8cce81db0c64016838b0a6e074c05180630c6a448c1bd40d5871614dc0618df1183a35ac6e383b3005a074c0518db300c60c6431a9123225a0de420f8df50a8e4544698409d819e02dc2e385c5007e035478a803f016e030c2e385c901c630046048c1100ae0e3c606836707e610041f18c1517c6105c019809d03f6) (ReplayFast.packedGroup 6 0x9041038cb70819009e015829d00221d8c3a284f9004a00a40d9818d0e66009a015c029053a06cc00887630d9e430401280a703362362014c29d00221d8c39983b7031a1d14519802509f2009e97d910e804b00ac07380110ec61ccc2c8907320f500764d88a2912e224a2005ca2d136e25c4497400782862a4a001c253001e000c7f08efb05de0ac2001c61305ae0c7c8588003000e002c00e859d009e0dd43b08163042a02e200ec007000642c400583670c260c7c07d84d703e60bd42b68f671b76023c056867b0cf218e4321801d1da2026c03e803300523e642668e64803b36ec30c809d043239947cc94371ff1001e00181752905000e4be92850c260b5c0018335000e15eca4182950c2a16e42db85bb07ba1b646b793b701e620c2003c00312fa4a1452d90b1063e0b5c003829d02b60dd43f986c107b600940c0817b003a2c4429d85af047a04ac675855517ad007616b86c10c2602b404e801d20823f543c04007904a2f6a001c613250a47644be838b216203ec26b81f305ae0bd406c808f0cf619e48b286392252019c02c805b0ebe1c344c280ad2906009c0038003005a01cc430836f0fe61ff475782191eed01ce1c580fb05ea03fc04683ad0a6e01cc7c9809d1d9501cea198379012a01cc7ca809d1d9901ce1ee83db094a12cc3f981291e81019e07d84d705ea0364047867b22ca47640e2897d250a0e2c309807301fa019c07f9483011a0eb429b8e5f2866510c73040738716184c86a94c910c20e9c7338e6b286614dc0eb858d00e503660e2897d0c26135c17a80d9020243544308e2a8203019c71340d98c264a141c590b101f607cc16b82f500b61d7c056948301b23a9404e82191e9a2eb47ae40d983e60e2c07d875f01b221841b78ea90fe608647a88bad1ebd03fe0f98f671cca1d7c3868ed1005a02747cc406781f63154033811520fe3bdc79a8f67240e32c404740fd8d6a36ec033907e8047008c0f740f585a24c42077c1170e35029e05391d0800b001409d40ed800a0ae2064c005019103ae00288c481c700142a440e1800a3c4a06fc0051b190376002862681ab0014a1f40cf800a4182061c0051b4902fe002929a8173001494b40b7800a365a058c005246502b60028d4281570014863409f800a062204ec00504350246002860c811300142e1408795ca28d45ed89bf114e2f82040c0050bba323c2e14065800a417a031c0352162018c01f8065103a127c4a688e11a7622da032c04f029e018c01f8061002e063403280cb028d0196946849f1055018e99f804e80c3013c024806102b2242c4a74061809e02140028017009215e482f85b90b5e16dc2dd86d90c3e25f2027c017009e059a02bca9301a6338a027c04f01ce177c02b837500c20ac442684a7006a00fc1b384351b890186858804f0109015e02780572666021202bc04f01ce177c426856d02a1002e002861305aa15f4005906101123ff44508087239606c49a6404f8c26013c073803f1526173c2f187632182015c5bd801b227a002a02bc0e71526173c2f1876305aa10a46d582411fc20b6c184812115b9013e0738a2c809700341259108808f126c01f40459e620afa01dc429007d00be19e803e80571434080401b800a2fd2006c19b10d500260cb8f04800b001430485c901de006c00680050b4a16ac35f80050012045c160401b801a0014300801b077213cc09e401b800a18242e480ef000a04546c5400d800a186400280090156001430485c9017d002609e80090c0213ca004c0051bf20ee46c54005805e011406185c70b8a00ec29b8005001a00246008d3d1a2a424c8bd912d0c6a006c1c5856d1ae1006e06185c70b923204031806519f2009c01580fb2496038462f40098b8a0034002803b0a6e00bc02280c30b8e18243038047035a492c0f990bf003605bc0279093001234b40de91b5225a1adc31a825105ea015c1c5856d1bcd002606190930c0e18242e381ad217e006c0f9924b0a6e18042e4806100120bd4911806300ca00ac07d80e118b2037406f84c90a8a31aa004c061007e171430380c30c12171c0d690bf02de006c11287f3249614dc02b8635225a06f4004949f009501862e385c5071615b46f140578b92018c032802b01f60384a4e404f800a181c06186090b8e011c0d690bf02de08942e2800d007614dc017804518322fec2c781bd1846309c349856d0a8a1bf41c58090801b001401d8537005e011406185c70c1217143038057035a0894006804f1832308c2b6806101020e146084081866a0dcc1dd40618716171c3f985c9181a51bca3994a11822307460a83e328664594388898117e5013e30380c30c12171c0d682250fe617142e481d11a5a34dc2b6804b01f60fa462c810d1a61012e29b804b1a4251b431a912308ea0e14692404b8b8e1724025400d800a181c06186090b8e00bc02b81ad044a1fcc01d80450b8a17246b38c011a7a34546ab90931ae215b40068d5d00970224a50400d8a6e030c2e283851ac2104423a8c9b0df603ec87682b104ee4052002c0450186171c03081ad02fa48340f98c9f009e012c0028d67180230f46ae8c5f07de0e6c834810d1ad50016002806102fa327c025804f004e171c0d681f3241a00ec01780450b8a00340e88d2d186e348462c8d3719120fbc1cd834520d23494086858f0a8a)))) (q (q (ReplayFast.packedGroup 6 0x16d411e822f0472017c03a8059055a01847f74029806a00a2079c4bf00a5039e0bb8ffc813b027402f4027804e09ba06fc0a709dd0376260803281b70d2c1a7843481b33dbc15940d186b21cb201fc5f500e600fc0f08e5b1072407201fd01b0bea01cc80e84ed10ae00fc23e901081930e2c218403f872600fa062c397007d017602e803e8187125401f40bf885a00fa05ec38f007d02e61cf803e816b123401f40af894a0f7a02fc4bb00bd02b61ea805e814f134c02f409d88aa017a04dc44f00bd02562fb805e811f17fc20c408d8ba242aa043c2d3010d00f64b1819311a900e601c803c804f096c12c8026810f09a4097407d8066131c0154005800a2f6a03dc005010d01de00280d080e70014441406d800a2f7a033c0050c45018e002881680c300145944059800a2d9202bc0051535014e0028b5c809f00145024049800a24da020c005135900f60028a8a806700145c1402d800a2b92015c0051751009e0028a42804b00145f04023800a0b1c5c28bda802f00144df4013800a28d2008c57906a20472005c12b0235001e122824b12e5001600b800b00be0094003801706920634002801300221d8c86080228027005c01280050bbe099c07c8012804b001c0168017800a0212009c01305ae098449292528027001400b80070026036c0424023897a0522009c255000a005c2ef8007004e025c009808518a20d7c17d84cd08e6177422390d719661abc06f40138092063400b9221265200f40194005804600140099285002d004e00380230af200141ab827b00f64514015802700221d8c3b486ab0c5a013c009824108f2025a009c0410326080a002c023000e00ac2bc8005060a4e6421185f700ca005c04b80111a821da2002c023000e4cfc0158579004e015c008876321820014460802500be12fc4cd8a15002633dc06e8aca804b12e4012401380220f8c02f84bf0026266c0848b0e800b00443b686e50046001c99f802b0af2009c2ef90d7196606ac6708b3302f602fc02f8005022212fc16d899b22b22c3a002c00514b6014a02bc03f0046001c99f802b0af2005c0308065099a435c9058fd50d3e1b741f0853b09261b5c2b88ba6809f2534519824502c100ae01181e7000d008e0118b93005501064de8d53137100f600887630d561da431683f10b2d00ce0088763218201240c6898d140e00cc9ae850104ae030a015c023000e17dc00b94830092435c8c54023804600ac0018016806700443b1874521822e045038b7d23a2354c9be8abf049607746b48b008057001c01180db0605008e02f8023005613044c64023800e012400b82d70d82022c96e8141165a04d401187408057009c00380490022017c26092790212049c580402596663384061400b8016001c0128c5100c617744898348804b3144012400b800e5214003800b004b036c031400b800e012498385f70016018c65990d70639002e9ec80078056009400580031792001c03b400b804a28b45ec802b0016015c5de8adc800f00945ec8a2d0056135c0038011259e1d8c56e90c10d9e002c0539308800f0094516802b1526015ca23876321821b3c00380a7016a2b72003c02500560dd40c680068057177c00a802b002e00443b186cf2182009451680a715ba359416c80cb04ea06340f28cd88057005c00887690c5a00940138bd916f62c840ca824b007e354c2608bd700be0d548ea4027804e00cc050806d00c5009e01384d704ce00ac01384d7010a52140208049031a00f4013806300221d8c86091d111c9010601e80270bbe15e4628835f018a00fc8d18499133d00f601385df006600f402081e70af231441af80c500c64ae42b585db097a244c02f4041a696009a01ec025116100ce1b48026805700944974027804a24bc493803300221d8c860802705ae184c0018bbd116e00ac02f85f70192255c1ba818d0a56474467492d88057130425f8907267e2452013c033004e0b640f380490056098401e8133212a48340a0403d80be009c0f380490352069c0c6803300221d8c86084c1097e22a447e827501960102015c02703ce01240c68059004e249c01981e71725009e493803300221d8c860803d009206340158501004e0164061825704da22da013c501169a4c8c013402b807a0124015804f0266231a015c049031a00cc0088763218204b401580bc80b300cc00887632182017c26088a923a22332027c2d32272302a01ec03d267e02bc02f84bf122900f645b803300221d8c860803d031a474446d403d8066004444f876d0dca1da43168763218223bc3c988db20a247dc9d8936b23ca0d2420a80a9029600f448a4033802e249c16b85df0c2612ac15890b1116e00cc6a68375031a338c866403380c2063467188c8805b5214031402b80221da4316889f1d7224d2013c05f22561ffa012c027006a0092013c29d02ae12fc02f80110ec61ccc013802b005a144423380250a260cdc1a084c70e8a430416c81f3157e2e043e98a0704c204cc137909504ba07b429081a4805b131c01380110ec643042cf84f9157a2d9c8b480cb07c900ae01381570056131c5c0402b804e00443b1873302ae4304887929d08ce4794503402980060212013c029053a00443b190c10e66009401383350a22167c0b94027804a009c014829d0366063400887690c5a03d466c80250afa) (q (ReplayFast.packedGroup 6 0x183c0024049801e2c3a023c00f15f9011600782f28087003c41f4041801e27a201fc00f108500f62ad80048077157c0024039801e095201bc00f11d100d62b080048067003c4bc4031801e2c82013c003004e0212016c031000900a600782ab002d009e6ac80048043483c002401d803a008473f4025801e06b4069809700fd008e25f80a68043007485d8005001e183c01085d312620094013802300e21fdc2c6837f0dee4a94001891505b2030c04b82552009008e0108c7b00462452010c021125d009e00788ef0afa15e444f80d3126a24bc9ef802711b500960028021006224ba010c021116d008e002800f004622dc92a88c90c1e23bc01388db05ba025c12a8024804f03845c2892e804b003c1798dc11fea11847f84023800a003c92a88c9116e183c477920f07fe0fcc20080990166236c1798dc1019e227c04b8255205e3af440d40218006245401184bf012a0082011c92700064bc2010c0050c1e038406788db20e6096c13686c30e56000c48a86571ac600bc3d98930803b000c48a4017800a499400a400f801e0012009c005249e1ccc0c24005800601f400e8025002e004c0f3825b000a4f3c0c68044802f00740248017004a25c4009401d805200b200cc00306d100560428003806a00640d680350066008c00a801d0032108c001897d006e009c002844700420cd423880cb195e13e40124037817e0102013c0bf144d000e85880350006345a010c0bf0071000e9e3801d00660acc6378019000600540028023088e032c02680bf007600fc02b82f30ac640242ec812301722b2457686211ca5005601080370066006400e803521620054637840103c20b5c0398145221a019c70940158066006401a8014804300cc0098033003231bc19a8d170196008c8488005003a42c40018123004e00840364037a16200cc00e82b1006e406a01cca270072010201bc0330032008c2b640199a2e4cfc637803321620064011801d0a5214ac01b80c701a200fc157811901b100de0198023003a108c031897d056600fa00cc033004600f400e8f7d00c610d4858803700e6006415880e8807b42c4019801d200200cc0118037216200f4039801d05e60acc02b871b108100f60198028806f0074858910c804700749128033014252142b28033003a42c401140339a2e00cc2ea801d006e42c41e68c6f00d600742ea90b1079a00dc019800f088e112ca24803d055601bc171875b01aa159c071854b26e200d4179825511961fdc6e090091f1a011c291403d803a42c43078078806f42c42ea800f003a0f3463783a905561d6a019c033216205a42ea801d088e265a019d0b10baa00742e9855b0a02048c30185fb1a2e14b405d852e803b0074637835f0066010c68b808b01ae2c9c1084033803a111c1b28ce4803b014c0218037128e00cc00789e5003a183c458824318de499437885dd283e345c026844704aa1abc03a8064803b014c019800f006e27940218947144e31bc030890911621b34371862d1a2e099c51989d900b23ae4683801c806f014c68b803318de018400780cb0086013c133803d04aa239c01b8204807b345c0198c6f00c2010c027826700a6003c065803d035a487401b868c807b013c02f85dd088e010c09f8d17006631bc030804d04ce014c00780cb04aa239c01b8f7f0bd601940488d0700d223da01bc8e70f7e148c01b815f1ada00f202fc5dd088e010c09f8d17006631bc026804f00a6003c30281390f56019468383270ace31441ed825511ce017c03b84bd0a4501de79f84ad1f0901d668388610acd01a6628857e80cb1774034405380a613e40328a3280d30224040832116650196029859f1a2e032c021826f0d861cac27c8c6f066a1fe428c4053808606b40278d17006631bc00785dd088e0954030805300b216dc68383270a1602ac032871b0ace1dac45b4065809e014c628911880b300cc63784470bba0164628834b102a02242fd80950f561cec05783a901d501660198c6f00c220745138d17009a1774223871b008e1b7404482631666213c06d80f111e64062029cd17006631bc0218335009e0184065805912da014c0bb91cf0a223d2444440618e96514c21083a901d9016622380431a2e00cc0078c6f009a013c0d68255019617744b687f700a6025402f8b3f06460f6c05b809f18a20fec1f9858d0ace039432880471129014e63783350086473c25e8894809f00cc63785dd0c1e507c932804f10c223ca027c0430066183c0d68d1724aa035c63785dd283e4874026800f088e314438b8255069e2ccc058848f289500ee02091cf144d00ce021800300f500ae01d8596805300a401584bf006500a601980dd267e000a011c2b100ed000e00182670052008c02740298bf20194014404f806613040278059000a130401281a1097e4c5c02940238c06000c0114011a1ae004202cc003002d00ce0bb80330136017a019c2d3000605042a08033212a4dc4056808a80670b4c92f80ad046a4dda014c015000700d40018177097e00aa001c0351ffa000c26080f280070b4c0a082d3253204c4001808305a600a4178809d20c900a61e2802901ce001416983db047a0094963833109f21d5c11c85b50066156402c857307da351a014c02903ce130425f803500a500a601482d302ee15040f59311010e425416480690b82) (ReplayFast.packedGroup 5 0x18a017c0030066014c00e8013001200e4033802f136e266c405802d019a030c00bcef3002e01f2017c0030066019c01c802700a6007400985370012064c01a81ad10f62e8400d8031019a00ba01ac00300120074019805300ce064c0138039005a00d436186e304ea00ec066804923ee02149f7806500f900ee001800900ce00e4013807b10d900d601691f90c5a076c02e8073110100ce0078003003a004c0048067006a00ec4ad803318ba259c5c282fe8077000c00e800900ce009c01c8193132201ec53b4035936e2644549402f84ea3e2486080790dbe043c17e40138012004c00e8003009214dc96487330ea2211c9d94013801200740178013019a003c0298fd1106e0384263885e8027000c013804f0a6e143400d8013010a131c279843314d100be0048f530039004e0048277005203ec00e84f7033601dc7838441088606e40cd85d104b213dc1a0845f255a46b48cd86bd00a21a54364873d03aa0234400828501822f9410e80a3228605540bc841f29d1002600e8013004e002401e8a308027009c0048035005e009c020824b0a6e004c2b393ab005e00645138013007208c46fb8062805f160c519401b8ace009a004c0091459004e0138009145a000c0208035007a285451880c3103a014c4e780551465002602080270036002401d894d1462004c00a400980da00bc020801b00ea143401280d3129a38cc05c800880db000c50a404d804e013c067401b80060134013801b007601040408a150f4e28c48ce87390e661b943a893b30b2e161c8f59179015203dc38984c709860322026c00300360cd450a833f140e000c1e780848037000c00d802f1429006e286806f103a000c0298a15003602d40268a268037009c02780870036033c03680451b3d021e001836711c210e4815406f80062854013804f0a1a03ec02e80c300e2023c0378e628013436c9268008810700ec01340818496010203fc00300fd013625f804c80ff12fc026808480f701ec13a846308ce3e245dc8ff680f7000c04286c30c5a01ec2cb4047898e011a034c003010a01a41268003010a01a4538407d80ba393203dc423004101e671690eb29ba48741d88eab1f0e3e0490f8f8280ef1024968401781de005a02bc057002d014e029801680eb091c125888480e7160c9ad406f819e0d9a01bc0030091001e0038899048e00da036ce890081003e001800e809b013406f404f809e005a035c0210029003e0268084800f003c003400581320012034c9930009019e007809680cb254c0024063998a0012030c00f15c1017e434800480b34f5c0024057a37a0012029c2a70009013e2f58004809b))) (q (ReplayFast.packedGroup 4 0x547fa8ff3017a03147f8800f1c89005e0f38028800700a4013803d0016000c00b801f03ce216a00fc00b0052009c01e8003098e00ea00bc00b0012007401f824b0076009c01c8805032601ea001c029004e00f40058003006e00cc0038016800700a4004801d00ba0054013803d0016092c00b8065000600e401a81bf0326096c7168023003e0012001c029004e00f400581e70082000c2608094802f002400e80cd018600cc01c80168067030c00a8033005301fc004801b003a00a4025842300d5003e00786f08083003c4ce400380062d6201dc00310cd00d600189948063000c5cd402f80062e8a014c0031741008e0018ac48037005402c800300460122009c0530035002e0058029002600c2014c00f005e00b4005802900a601c401d80030092030c05a8041008500a6007802f03ce00b4014899d0037015c162400b801e00bc00e800b00a6006c2bd802d0a6e0b64049803503720fac8644035805e002c00d800303ce014c90a401b8016014c00e8013152601545ec400b806a00bc00980030a6e009c00d858d0016475400780cf199a1bda01ac003005e00d4042802700ca010629b80630b1a054c37b4035800600d4017802d004e14dc061808500ca018c423893a806b00d4017403b811e267201ac003010a00ce01380650dba) (q (ReplayFast.packedGroup 3 0x14000802f000e016c012804d098e2df2000c00517ae001c00e800900360144006804b0dbe1d4405291eb22f24ecc0a584e7021e105400040078006001400c801d003600240058083030600c45e1828100be000a002c02d0007004400a80290af2000c0298027007a002c0f380050042001c01c8061008a047c00740118052009c01e800b0022011c01b4011802200a40018013002a018c00f8029004e00f400580171371007e008800300a600a40058068802f00a4004801d0022092c013803d00164d3c5be86c30c5a00aa008c029003a092c0018053002a009c01e800b0af2005c01c8011071200140308045001f) (ReplayFast.packedGroup 0 0x180830016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36486 : (runProg 6 (evenMask 217) (s36486,get4 s36486 0) p36486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h87 h90 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s36486 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4777,(R Z7725 u52 52),(R u1 Z4 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5368 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1963,Z5986,Z1963,Z1963⟩,⟨(R u126 Z3200 126),Z6713,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z270,(R (R (R Z4900 u63 63) u117 117) u127 127),Z270,Z270⟩,⟨(R Z1363 u28 28),Z5486,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6176 u80 80),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3475,Z6889,Z3475,Z3475⟩⟩,⟨⟨Z550,(R Z5141 u84 84),Z550,Z550⟩,⟨Z1637,(R (R Z5607 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z6368,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,(R Z7194 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),Z5256,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1793 107),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2825,(R Z6544 u28 28),Z2825,Z2825⟩,⟨Z4025,Z7514,Z4025,Z4025⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4802,(R (R Z7768 u28 28) u52 52),(R u65 Z32 65)⟩,⟨Z1124,(R Z5397 u90 90),Z1124,Z1124⟩,⟨(R u7 Z1997 7),Z6020,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,(R Z6779 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5073 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,Z5511,Z1393,Z1393⟩,⟨(R Z2263 u43 43),(R Z6226 u52 52),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3521,Z6931,Z3521,Z3521⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5173 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1689 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2592,Z6418,Z2592,Z2592⟩,⟨Z3729,Z7247,Z3729,Z3729⟩⟩,⟨⟨Z882,Z5287,Z882,Z882⟩,⟨(R Z1839 u52 52),(R (R Z5778 u63 63) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2947 57),Z6592,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7563 u108 108),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4832,(R Z7845 u108 108),(R u65 Z64 65)⟩,⟨Z1182,(R Z5427 u117 117),Z1182,Z1182⟩,⟨(R u57 Z2091 57),Z6068,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3372,(R Z6825 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R Z5094 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,Z5544,Z1485,Z1485⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6286 u52 52),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3566,(R Z6990 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z5198 u90 90),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1732,(R Z5689 u117 117),Z1732,Z1732⟩,⟨Z2642,(R Z6456 u28 28),Z2642,Z2642⟩,⟨Z3789,Z7312,Z3789,Z3789⟩⟩,⟨⟨(R Z942 u23 23),(R Z5314 u90 90),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1869 u108 108),(R (R Z5837 u63 63) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2963 121),Z6632,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4467 u63 63) u127 127),(R Z7594 u28 28),(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z163,Z4860,Z163,Z163⟩,⟨(R u121 Z1274 121),Z5457,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2147 46),Z6128,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3422,Z6857,Z3422,Z3422⟩⟩,⟨⟨(R Z490 u90 90),(R Z5117 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1559,(R (R Z5580 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u46 Z2465 46),(R Z6328 u80 80),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3616,Z7062,Z3616,Z3616⟩⟩,⟨⟨Z778,Z5228,Z778,Z778⟩,⟨Z1756,Z5725,Z1756,Z1756⟩,⟨Z2706,Z6506,Z2706,Z2706⟩,⟨Z3858,(R (R Z7444 u28 28) u80 80),Z3858,Z3858⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5342 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6672,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R (R Z4647 u63 63) u127 127),(R Z7684 u108 108),(R (R Z4647 u63 63) u127 127),(R (R Z4647 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4782,(R (R Z7737 u28 28) u108 108),(R u1 Z9 1)⟩,⟨Z1106,(R Z5374 u90 90),Z1106,Z1106⟩,⟨(R Z1974 u110 110),Z5994,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3206 126),Z6731,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z293 78),(R Z5059 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1369,(R Z5490 u117 117),Z1369,Z1369⟩,⟨(R (R u107 Z2240 107) u108 108),Z6184,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3498,Z6893,Z3498,Z3498⟩⟩,⟨⟨Z557,(R Z5149 u84 84),Z557,Z557⟩,⟨Z1650,Z5612,Z1650,Z1650⟩,⟨(R u121 Z2548 121),Z6382,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R Z7201 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z856 65),(R Z5264 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5763,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2837,(R Z6560 u28 28),Z2837,Z2837⟩,⟨(R Z4139 u84 84),(R Z7518 u108 108),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4809 u117 117),(R Z7796 u52 52),(R u1 Z36 1)⟩,⟨Z1128,(R Z5403 u90 90),Z1128,Z1128⟩,⟨(R u56 Z2042 56),Z6028,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3328,(R (R Z6789 u80 80) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5077 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1439,Z5521,Z1439,Z1439⟩,⟨(R u46 Z2300 46),Z6240,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3527,(R (R Z6944 u52 52) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z621 u14 14),(R Z5178 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1698 65),(R (R Z5652 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6426,Z2602,Z2602⟩,⟨Z3754,Z7257,Z3754,Z3754⟩⟩,⟨⟨Z909,Z5292,Z909,Z909⟩,⟨Z1847,(R (R Z5788 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u121 Z2951 121),Z6602,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),Z7579,(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4839,(R (R Z7851 u52 52) u108 108),(R u65 Z68 65)⟩,⟨Z1199,Z5433,Z1199,Z1199⟩,⟨(R u121 Z2115 121),Z6082,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3378,Z6832,Z3378,Z3378⟩⟩,⟨⟨Z436,(R (R (R Z5101 u63 63) u84 84) u127 127),Z436,Z436⟩,⟨Z1497,Z5549,Z1497,Z1497⟩,⟨Z2401,(R Z6298 u80 80),Z2401,Z2401⟩,⟨Z3574,Z7003,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R Z5203 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1739,(R (R Z5697 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2647,Z6472,Z2647,Z2647⟩,⟨Z3806,(R Z7398 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R u87 Z961 87),(R Z5320 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1885,(R (R Z5842 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6640 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4509 u63 63) u127 127),(R Z7623 u108 108),(R (R Z4509 u63 63) u127 127),(R (R Z4509 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R Z4864 u117 117),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u121 Z1280 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2160 u58 58),Z6138,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3428,(R Z6870 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z515 u43 43),(R Z5122 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1579 u23 23) u63 63),Z5588,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2488,(R (R Z6336 u80 80) u108 108),Z2488,Z2488⟩,⟨Z3632,(R Z7097 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z782 u14 14),Z5235,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1760,Z5730,Z1760,Z1760⟩,⟨(R Z2716 u84 84),Z6516,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3862,(R (R Z7481 u52 52) u80 80),Z3862,Z3862⟩⟩,⟨⟨(R u87 Z1050 87),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z1931,Z5960,Z1931,Z1931⟩,⟨Z3102,(R Z6684 u52 52),Z3102,Z3102⟩,⟨(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z7693 u28 28) u108 108),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4788 u90 90),(R (R Z7752 u28 28) u52 52),(R u1 Z15 1)⟩,⟨Z1113,(R (R Z5378 u90 90) u117 117),Z1113,Z1113⟩,⟨(R u7 Z1984 7),Z6002,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3303 126),(R Z6749 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5063 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1374,(R Z5495 u117 117),Z1374,Z1374⟩,⟨Z2255,Z6198,Z2255,Z2255⟩,⟨Z3505,(R Z6897 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z574,(R (R Z5153 u84 84) u117 117),Z574,Z574⟩,⟨(R Z1656 u80 80),Z5625,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6400,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3691,(R Z7217 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z873,Z5270,Z873,Z873⟩,⟨Z1822,Z5768,Z1822,Z1822⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6568 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨(R (R Z4175 u84 84) u117 117),(R (R Z7529 u28 28) u52 52),(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4818,(R Z7825 u52 52),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2052,Z6040,Z2052,Z2052⟩,⟨Z3339,(R Z6802 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5082 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5527,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2334,(R Z6256 u28 28),Z2334,Z2334⟩,⟨Z3534,(R Z6961 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1704 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,(R Z6434 u108 108),Z2610,Z2610⟩,⟨Z3775,(R Z7263 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5298,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1854,(R (R Z5822 u63 63) u127 127),Z1854,Z1854⟩,⟨(R u121 Z2955 121),Z6612,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4367 u63 63) u127 127),(R Z7584 u108 108),(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4847,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1203 u23 23),(R Z5439 u117 117),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6100,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3385,Z6838,Z3385,Z3385⟩⟩,⟨⟨(R Z462 u14 14),(R Z5107 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u126 Z1535 126),(R Z5562 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6308 u80 80),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3593,(R Z7014 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),Z5211,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R (R Z5707 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2659,(R Z6486 u52 52),Z2659,Z2659⟩,⟨Z3827,(R (R Z7409 u52 52) u80 80),Z3827,Z3827⟩⟩,⟨⟨Z976,(R Z5327 u90 90),Z976,Z976⟩,⟨Z1895,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1895,Z1895⟩,⟨(R u57 Z3033 57),Z6652,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4539 u117 117),(R Z7632 u52 52),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R Z4879 u117 117),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5468,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2187 u110 110),Z6150,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3445,(R (R Z6879 u52 52) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z522,(R Z5127 u84 84),Z522,Z522⟩,⟨(R u87 Z1590 87),(R Z5594 u117 117),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z6344 u52 52) u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3641,Z7123,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),Z5241,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,(R Z5734 u117 117),Z1764,Z1764⟩,⟨Z2735,(R Z6526 u52 52),Z2735,Z2735⟩,⟨Z3868,Z7490,Z3868,Z3868⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5356 u90 90),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u46 Z1939 46),Z5968,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z3120 u108 108),(R (R Z6694 u52 52) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨(R Z4754 u84 84),Z7697,(R Z4754 u84 84),(R Z4754 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4793 u90 90),(R (R Z7759 u28 28) u108 108),(R u65 Z21 65)⟩,⟨Z1118,(R Z5391 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1992 7),Z6010,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,(R Z6754 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),(R Z5068 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1384,Z1384⟩,⟨Z2259,Z6214,Z2259,Z2259⟩,⟨Z3512,Z6919,Z3512,Z3512⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5168 u84 84) u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u1 Z1663 1),Z5636,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6410 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3713,Z7241,Z3713,Z3713⟩⟩,⟨⟨Z878,Z5275,Z878,Z878⟩,⟨Z1829,(R (R Z5773 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u57 Z2939 57),Z6580,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4215,(R Z7544 u52 52),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4826,(R (R Z7838 u52 52) u108 108),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5421,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6052,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3353,(R Z6814 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R Z5088 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z5535,Z1461,Z1461⟩,⟨(R Z2344 u110 110),Z6272,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3548,(R Z6980 u52 52),Z3548,Z3548⟩⟩,⟨⟨(R u78 Z684 78),(R Z5193 u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1723,(R (R Z5671 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2632,Z6446,Z2632,Z2632⟩,⟨Z3783,(R (R Z7288 u52 52) u108 108),Z3783,Z3783⟩⟩,⟨⟨Z926,(R (R Z5306 u63 63) u127 127),Z926,Z926⟩,⟨Z1863,(R Z5828 u117 117),Z1863,Z1863⟩,⟨(R u121 Z2959 121),(R Z6622 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4419 u63 63) u127 127),(R Z7590 u28 28),(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z4853,Z141,Z141⟩,⟨(R u57 Z1239 57),(R Z5450 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨Z3412,(R (R Z6844 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z5111 u84 84) u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5570,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u46 Z2458 46),(R Z6318 u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3611,Z7042,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z725 7),(R Z5218 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1752,Z5712,Z1752,Z1752⟩,⟨Z2665,(R Z6496 u28 28),Z2665,Z2665⟩,⟨Z3832,(R Z7428 u80 80),Z3832,Z3832⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5334 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6664,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨Z4567,Z7661,Z4567,Z4567⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4888 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1352,Z5481,Z1352,Z1352⟩,⟨(R u107 Z2230 107),Z6166,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3470,Z6885,Z3470,Z3470⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5134 u84 84) u117 117),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5600,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6358,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,(R (R Z7168 u52 52) u108 108),Z3647,Z3647⟩⟩,⟨⟨Z833,(R (R Z5246 u63 63) u127 127),Z833,Z833⟩,⟨Z1788,Z5741,Z1788,Z1788⟩,⟨(R u126 Z2815 126),(R Z6534 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3979 u84 84),(R Z7502 u28 28),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩,⟨⟨Z1082,(R Z5363 u90 90),Z1082,Z1082⟩,⟨Z1956,Z5976,Z1956,Z1956⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6702 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4768 u90 90),(R Z7710 u52 52),(R Z4768 u90 90),(R Z4768 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4778,(R (R Z7728 u52 52) u108 108),(R u1 Z5 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5369 u90 90) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1966,Z5988,Z1966,Z1966⟩,⟨(R u126 Z3201 126),Z6720,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4903 u63 63) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1364 u28 28),(R (R Z5487 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6178,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3477,Z6890,Z3477,Z3477⟩⟩,⟨⟨Z551,(R Z5142 u84 84),Z551,Z551⟩,⟨Z1639,Z5609,Z1639,Z1639⟩,⟨(R u121 Z2541 121),Z6370,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3658,(R Z7197 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5257 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R (R Z5752 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u56 Z2826 56),(R Z6550 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z4027,Z7515,Z4027,Z4027⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4803,(R Z7789 u52 52),(R u65 Z33 65)⟩,⟨Z1125,(R Z5398 u90 90),Z1125,Z1125⟩,⟨Z2030,(R Z6022 u52 52),Z2030,Z2030⟩,⟨Z3323,(R Z6780 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5074 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1426,Z5513,Z1426,Z1426⟩,⟨(R Z2264 u43 43),(R Z6228 u52 52),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3522,(R (R Z6936 u28 28) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z599,(R (R Z5174 u84 84) u117 117),Z599,Z599⟩,⟨(R u65 Z1692 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6420,Z2596,Z2596⟩,⟨Z3732,(R Z7248 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z885,(R Z5288 u117 117),Z885,Z885⟩,⟨(R Z1842 u52 52),(R (R Z5782 u63 63) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6594 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4289 u90 90),(R Z7566 u52 52),(R Z4289 u90 90),(R Z4289 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4833,(R Z7846 u52 52),(R u65 Z65 65)⟩,⟨Z1193,Z5429,Z1193,Z1193⟩,⟨(R u57 Z2093 57),Z6074,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3373,(R Z6829 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R Z5095 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,Z5545,Z1490,Z1490⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6288 u52 52),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3568,(R Z6993 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5200 u90 90),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1734,Z5691,Z1734,Z1734⟩,⟨Z2643,Z6460,Z2643,Z2643⟩,⟨Z3801,(R Z7322 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z943 u23 23),(R Z5316 u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1870 u108 108),Z5838,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2964 121),Z6634,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4471,(R (R Z7595 u28 28) u52 52),Z4471,Z4471⟩⟩⟩,⟨⟨⟨Z164,Z4861,Z164,Z164⟩,⟨(R u121 Z1276 121),Z5458,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2149 46),(R Z6130 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3424,(R Z6859 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z493,(R Z5119 u84 84),Z493,Z493⟩,⟨(R Z1574 u23 23),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u46 Z2467 46),(R Z6330 u80 80),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3617,(R (R Z7078 u80 80) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R Z779 u14 14),Z5229,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1757,Z5726,Z1757,Z1757⟩,⟨(R Z2713 u120 120),Z6508,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3859,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3859,Z3859⟩⟩,⟨⟨(R Z1046 u23 23),(R Z5345 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6678,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4671 u63 63) u127 127),(R Z7689 u28 28),(R (R Z4671 u63 63) u127 127),(R (R Z4671 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4783 u63 63) u127 127),(R (R Z7744 u28 28) u108 108),(R u1 Z12 1)⟩,⟨Z1108,(R Z5375 u90 90),Z1108,Z1108⟩,⟨(R Z1975 u110 110),Z5996,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3208 126),(R Z6733 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5060 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1370,Z5492,Z1370,Z1370⟩,⟨(R u107 Z2241 107),Z6188,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3500,Z6894,Z3500,Z3500⟩⟩,⟨⟨Z559,(R Z5150 u84 84),Z559,Z559⟩,⟨(R Z1653 u80 80),(R Z5613 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2556 u117 117),(R Z6386 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3668,Z7204,Z3668,Z3668⟩⟩,⟨⟨Z859,Z5266,Z859,Z859⟩,⟨Z1818,(R Z5764 u117 117),Z1818,Z1818⟩,⟨(R (R Z2851 u23 23) u63 63),(R (R Z6562 u28 28) u52 52),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,⟨(R Z4149 u84 84),(R Z7520 u52 52),(R Z4149 u84 84),(R Z4149 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4812 u63 63) u127 127),(R Z7808 u108 108),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5406 u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u56 Z2044 56),Z6030,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3333,(R (R Z6791 u52 52) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5078 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5522,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u46 Z2302 46),Z6244,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3528,Z6948,Z3528,Z3528⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z5179 u84 84) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1700 65),Z5653,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,Z6428,Z2605,Z2605⟩,⟨Z3756,Z7258,Z3756,Z3756⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5294 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1848,Z5817,Z1848,Z1848⟩,⟨(R u121 Z2952 121),Z6604,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4313,Z7580,Z4313,Z4313⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4842,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1200 56),Z5436,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2117 121),Z6092,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3380,Z6834,Z3380,Z3380⟩⟩,⟨⟨Z440,(R Z5102 u84 84),Z440,Z440⟩,⟨Z1498,(R (R Z5550 u63 63) u127 127),Z1498,Z1498⟩,⟨(R Z2423 u43 43),(R Z6300 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3579,Z7009,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z713 7),(R Z5206 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1740,(R (R Z5701 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2649,Z6476,Z2649,Z2649⟩,⟨Z3823,(R Z7400 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5321 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1888,(R Z5843 u117 117),Z1888,Z1888⟩,⟨Z3018,Z6644,Z3018,Z3018⟩,⟨(R (R Z4511 u63 63) u127 127),(R Z7625 u52 52),(R (R Z4511 u63 63) u127 127),(R (R Z4511 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4866,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1282 u90 90),Z5465,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2171,Z6142,Z2171,Z2171⟩,⟨Z3430,(R Z6872 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z5123 u84 84) u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1580,Z5590,Z1580,Z1580⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6338 u80 80),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3633,Z7112,Z3633,Z3633⟩⟩,⟨⟨Z783,Z5237,Z783,Z783⟩,⟨Z1761,(R (R Z5731 u63 63) u127 127),Z1761,Z1761⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6518 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3863,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3863,Z3863⟩⟩,⟨⟨(R u87 Z1051 87),(R Z5352 u90 90),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u46 Z1933 46),Z5962,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3115,Z6686,Z3115,Z3115⟩,⟨(R (R Z4731 u63 63) u127 127),(R Z7694 u28 28),(R (R Z4731 u63 63) u127 127),(R (R Z4731 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4789 u90 90),(R Z7753 u28 28),(R u1 Z16 1)⟩,⟨Z1114,(R Z5380 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6004,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3306 126),Z6750,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z5065 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1375,(R (R Z5498 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2256,Z6200,Z2256,Z2256⟩,⟨Z3506,Z6898,Z3506,Z3506⟩⟩,⟨⟨Z575,(R Z5155 u84 84),Z575,Z575⟩,⟨(R Z1657 u80 80),(R Z5628 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6404,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3696,Z7227,Z3696,Z3696⟩⟩,⟨⟨Z875,Z5271,Z875,Z875⟩,⟨Z1823,Z5769,Z1823,Z1823⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6572,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨(R (R (R Z4185 u63 63) u84 84) u127 127),Z7539,(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4819,(R (R Z7828 u52 52) u108 108),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2067,(R Z6044 u80 80),Z2067,Z2067⟩,⟨Z3341,(R Z6804 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5083 u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1445 u84 84),(R (R Z5531 u63 63) u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2336,Z6260,Z2336,Z2336⟩,⟨Z3545,Z6965,Z3545,Z3545⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5188 u84 84) u117 117),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1706,Z5665,Z1706,Z1706⟩,⟨Z2611,(R Z6436 u108 108),Z2611,Z2611⟩,⟨Z3776,Z7264,Z3776,Z3776⟩⟩,⟨⟨(R Z915 u90 90),(R Z5299 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1856,(R Z5824 u117 117),Z1856,Z1856⟩,⟨(R u121 Z2956 121),(R Z6614 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4369,(R Z7586 u52 52),Z4369,Z4369⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4848 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 Z1210 87),(R (R Z5442 u63 63) u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6102,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3386,(R Z6839 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z467 78),(R Z5108 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5565 u63 63) u127 127),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u107 Z2428 107),(R (R Z6310 u28 28) u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3594,(R Z7023 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),Z5212,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z5709,Z1746,Z1746⟩,⟨Z2660,(R Z6488 u52 52),Z2660,Z2660⟩,⟨Z3828,(R Z7412 u80 80),Z3828,Z3828⟩⟩,⟨⟨Z982,(R Z5328 u90 90),Z982,Z982⟩,⟨Z1897,(R (R Z5852 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u121 Z3046 121),Z6654,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4549 u63 63) u127 127),(R Z7633 u28 28),(R (R Z4549 u63 63) u127 127),(R (R Z4549 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4882 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5469 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6152,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3446,(R Z6880 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u107 Z523 107),(R Z5128 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5596,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6348 u80 80),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3642,(R Z7124 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),Z5242,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6528 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,(R Z7491 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z1076,(R Z5358 u90 90),Z1076,Z1076⟩,⟨Z1951,(R Z5970 u80 80),Z1951,Z1951⟩,⟨(R Z3121 u108 108),(R (R Z6696 u52 52) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨(R Z4758 u84 84),Z7698,(R Z4758 u84 84),(R Z4758 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4795 u90 90) u117 117),(R (R Z7761 u28 28) u52 52),(R u65 Z22 65)⟩,⟨Z1119,(R (R Z5393 u90 90) u117 117),Z1119,Z1119⟩,⟨(R u7 Z1993 7),Z6012,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,Z6756,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5069 u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,(R (R Z5508 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2260,Z6216,Z2260,Z2260⟩,⟨Z3515,Z6920,Z3515,Z3515⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5170 u84 84),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u1 Z1666 1),(R (R Z5637 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2587,(R Z6412 u28 28),Z2587,Z2587⟩,⟨Z3715,Z7243,Z3715,Z3715⟩⟩,⟨⟨Z879,(R (R Z5276 u63 63) u127 127),Z879,Z879⟩,⟨Z1831,Z5774,Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z6582,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4229,(R Z7553 u108 108),Z4229,Z4229⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4828,(R Z7842 u52 52),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5423,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6056,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3355,(R Z6816 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),(R Z5089 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5536,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2346 u110 110),Z6276,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3550,(R Z6982 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z695 78),(R Z5195 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1724,(R Z5683 u117 117),Z1724,Z1724⟩,⟨(R Z2634 u52 52),Z6448,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3784,(R Z7292 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R Z938 u23 23),(R Z5308 u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1866 u108 108),(R (R Z5831 u63 63) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2960 121),(R Z6624 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4427,(R Z7591 u28 28),Z4427,Z4427⟩⟩⟩,⟨⟨⟨Z160,Z4854,Z160,Z160⟩,⟨(R u57 Z1242 57),Z5452,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2141 46),Z6120,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3413,(R (R Z6846 u28 28) u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1553,(R (R Z5571 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2459,(R Z6320 u80 80),Z2459,Z2459⟩,⟨Z3613,Z7044,Z3613,Z3613⟩⟩,⟨⟨Z764,(R (R Z5221 u63 63) u127 127),Z764,Z764⟩,⟨Z1753,(R Z5713 u117 117),Z1753,Z1753⟩,⟨Z2694,Z6500,Z2694,Z2694⟩,⟨Z3833,(R (R Z7434 u28 28) u80 80),Z3833,Z3833⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5335 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z5862 u63 63) u127 127),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3059 121),(R Z6666 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4575 u117 117),(R Z7674 u108 108),(R Z4575 u117 117),(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4893 u63 63) u127 127),Z247,Z247⟩,⟨Z1358,Z5482,Z1358,Z1358⟩,⟨(R u107 Z2232 107),Z6168,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3471,(R Z6886 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z546,(R (R (R Z5137 u63 63) u84 84) u127 127),Z546,Z546⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5601,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6360,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3649,(R Z7169 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),Z5248,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u43 43),(R (R Z5742 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2816 126),(R Z6536 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3983,(R Z7508 u108 108),Z3983,Z3983⟩⟩,⟨⟨Z1088,(R Z5365 u90 90),Z1088,Z1088⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R u126 Z3195 126),Z6708,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨Z4772,Z7717,Z4772,Z4772⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4779,(R Z7729 u108 108),(R u1 Z6 1)⟩,⟨Z1103,(R Z5371 u90 90),Z1103,Z1103⟩,⟨Z1969,(R Z5990 u28 28),Z1969,Z1969⟩,⟨(R u126 Z3203 126),Z6725,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z5057 u84 84) u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1365 u28 28),Z5488,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6180,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3489,(R Z6891 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z553,(R Z5146 u84 84),Z553,Z553⟩,⟨Z1641,Z5610,Z1641,Z1641⟩,⟨(R u121 Z2542 121),Z6374,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R (R Z7198 u80 80) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z853 65),Z5258,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1799 107),Z5761,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2828 56),(R Z6552 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R (R Z4047 u63 63) u127 127),Z7516,(R (R Z4047 u63 63) u127 127),(R (R Z4047 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4805,(R (R Z7792 u52 52) u108 108),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1126,(R Z5401 u90 90),Z1126,Z1126⟩,⟨(R u56 Z2036 56),(R Z6024 u52 52),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3325,(R Z6782 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5075 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1427,(R Z5517 u117 117),Z1427,Z1427⟩,⟨Z2295,Z6232,Z2295,Z2295⟩,⟨Z3524,(R Z6938 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z615,(R Z5176 u84 84),Z615,Z615⟩,⟨(R u65 Z1694 65),(R Z5648 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,Z6422,Z2598,Z2598⟩,⟨Z3750,(R Z7252 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z887,Z5290,Z887,Z887⟩,⟨(R Z1844 u52 52),(R Z5784 u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2949 121),(R Z6596 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4291 u90 90),(R Z7568 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4837 u63 63) u127 127),(R Z7848 u52 52),(R u65 Z66 65)⟩,⟨(R u56 Z1195 56),(R (R Z5430 u63 63) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2105 u43 43),Z6076,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3375,Z6830,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R Z5096 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,Z5546,Z1495,Z1495⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6292,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3570,(R (R Z6997 u28 28) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5201 u90 90),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1735,(R (R Z5692 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2645,Z6464,Z2645,Z2645⟩,⟨Z3803,Z7337,Z3803,Z3803⟩⟩,⟨⟨(R u87 Z956 87),(R Z5317 u90 90),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1871,(R Z5839 u117 117),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6636,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4473,(R Z7596 u28 28),Z4473,Z4473⟩⟩⟩,⟨⟨⟨Z166,Z4862,Z166,Z166⟩,⟨(R u121 Z1277 121),Z5459,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,(R Z6132 u28 28),Z2151,Z2151⟩,⟨Z3425,(R Z6861 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z499,(R Z5120 u84 84),Z499,Z499⟩,⟨(R (R Z1577 u23 23) u63 63),(R (R Z5586 u63 63) u127 127),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R u46 Z2469 46),(R Z6332 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3619,Z7084,Z3619,Z3619⟩⟩,⟨⟨(R Z780 u14 14),(R Z5231 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1758,Z5727,Z1758,Z1758⟩,⟨(R (R Z2714 u84 84) u120 120),Z6512,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3860,(R (R Z7464 u80 80) u108 108),Z3860,Z3860⟩⟩,⟨⟨(R Z1047 u23 23),(R Z5346 u90 90),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1925,Z5956,Z1925,Z1925⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6680,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4691 u63 63) u127 127),(R Z7690 u28 28),(R (R Z4691 u63 63) u127 127),(R (R Z4691 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4786 u90 90),(R Z7749 u28 28),(R u1 Z13 1)⟩,⟨Z1109,(R Z5376 u90 90),Z1109,Z1109⟩,⟨(R Z1976 u110 110),Z5998,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6737,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z5061 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1372,(R (R Z5493 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2253,Z6190,Z2253,Z2253⟩,⟨Z3501,Z6895,Z3501,Z3501⟩⟩,⟨⟨Z561,(R Z5151 u84 84),Z561,Z561⟩,⟨Z1654,Z5615,Z1654,Z1654⟩,⟨Z2560,(R Z6394 u52 52),Z2560,Z2560⟩,⟨Z3670,(R Z7211 u108 108),Z3670,Z3670⟩⟩,⟨⟨Z864,(R (R Z5267 u63 63) u127 127),Z864,Z864⟩,⟨Z1819,Z5766,Z1819,Z1819⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z6564 u28 28) u52 52),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨(R Z4151 u84 84),(R Z7522 u28 28),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4815,(R (R Z7813 u52 52) u108 108),(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u56 Z2047 56),Z6032,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3335,Z6795,Z3335,Z3335⟩⟩,⟨⟨Z387,(R (R Z5080 u84 84) u90 90),Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),Z5524,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u46 Z2304 46),Z6248,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3530,Z6953,Z3530,Z3530⟩⟩,⟨⟨Z625,(R Z5181 u84 84),Z625,Z625⟩,⟨(R u65 Z1701 65),Z5656,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2607,Z6430,Z2607,Z2607⟩,⟨Z3757,Z7260,Z3757,Z3757⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5296,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1850,(R Z5819 u117 117),Z1850,Z1850⟩,⟨(R u121 Z2953 121),Z6608,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4341,Z7581,Z4341,Z4341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4843,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 Z1201 56),Z5437,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 Z2119 121),(R Z6094 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,(R Z6835 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z456,(R Z5104 u84 84),Z456,Z456⟩,⟨Z1499,Z5559,Z1499,Z1499⟩,⟨(R Z2425 u63 63),(R Z6304 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3589,Z7010,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,(R Z5703 u117 117),Z1741,Z1741⟩,⟨Z2655,(R Z6480 u108 108),Z2655,Z2655⟩,⟨Z3824,(R Z7403 u80 80),Z3824,Z3824⟩⟩,⟨⟨Z971,(R (R Z5323 u90 90) u117 117),Z971,Z971⟩,⟨Z1893,(R (R Z5846 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u57 Z3020 57),(R Z6646 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4515,(R (R Z7628 u52 52) u108 108),Z4515,Z4515⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4867 u63 63) u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5466,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6144,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3441,(R Z6874 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z518 u43 43),(R Z5125 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u87 Z1581 87),Z5591,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6340 u80 80),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3635,Z7120,Z3635,Z3635⟩⟩,⟨⟨(R Z784 u14 14),Z5239,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1762,Z5732,Z1762,Z1762⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6520 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3864,(R (R Z7486 u52 52) u80 80),Z3864,Z3864⟩⟩,⟨⟨Z1054,(R Z5353 u90 90),Z1054,Z1054⟩,⟨(R u46 Z1935 46),Z5964,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z3118 u108 108),Z6688,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R Z4751 u84 84),(R (R Z7695 u28 28) u52 52),(R Z4751 u84 84),(R Z4751 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4791 u90 90),(R (R Z7757 u28 28) u52 52),(R u1 Z17 1)⟩,⟨Z1115,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z6006,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6751,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5066 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1378,(R Z5499 u117 117),Z1378,Z1378⟩,⟨Z2257,Z6208,Z2257,Z2257⟩,⟨Z3509,(R Z6899 u52 52),Z3509,Z3509⟩⟩,⟨⟨Z580,(R (R (R Z5156 u63 63) u84 84) u127 127),Z580,Z580⟩,⟨(R Z1658 u80 80),(R (R Z5631 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6406,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3703,Z7239,Z3703,Z3703⟩⟩,⟨⟨Z876,Z5272,Z876,Z876⟩,⟨Z1825,(R Z5770 u117 117),Z1825,Z1825⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6574,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),Z7540,(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4820,(R Z7829 u108 108),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6046,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3351,Z6807,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5086 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5532,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2339,Z6264,Z2339,Z2339⟩,⟨Z3546,(R Z6972 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1712,(R Z5668 u117 117),Z1712,Z1712⟩,⟨Z2612,Z6440,Z2612,Z2612⟩,⟨Z3778,(R Z7270 u52 52),Z3778,Z3778⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5301,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1857,Z5826,Z1857,Z1857⟩,⟨(R u121 Z2957 121),(R Z6616 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4371,(R Z7588 u28 28),Z4371,Z4371⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4849,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5444,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z6108,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,(R Z6841 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z470,(R Z5109 u84 84),Z470,Z470⟩,⟨(R u126 Z1541 126),Z5566,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z6312 u28 28) u80 80),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3609,(R (R Z7032 u52 52) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z722 7),Z5215,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1749,Z5710,Z1749,Z1749⟩,⟨Z2661,Z6492,Z2661,Z2661⟩,⟨Z3829,(R (R Z7413 u28 28) u80 80),Z3829,Z3829⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5330 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1902,(R Z5853 u117 117),Z1902,Z1902⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6656,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R (R Z4551 u63 63) u127 127),(R Z7641 u52 52),(R (R Z4551 u63 63) u127 127),(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4883,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5471,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),(R Z6162 u52 52),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3447,(R Z6883 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u107 Z529 107),(R Z5131 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1606,(R (R Z5597 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2507,Z6350,Z2507,Z2507⟩,⟨Z3644,(R Z7126 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R Z5243 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,(R (R Z5737 u63 63) u127 127),Z1771,Z1771⟩,⟨(R (R Z2741 u54 54) u61 61),Z6530,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,(R Z7497 u108 108),Z3881,Z3881⟩⟩,⟨⟨Z1077,(R Z5361 u90 90),Z1077,Z1077⟩,⟨Z1953,(R Z5972 u80 80),Z1953,Z1953⟩,⟨(R Z3123 u108 108),(R Z6698 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨(R Z4762 u84 84),(R Z7701 u108 108),(R Z4762 u84 84),(R Z4762 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4798 u63 63) u90 90) u127 127),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u65 Z23 65)⟩,⟨Z1121,(R Z5395 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1995 7),(R Z6014 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3320,(R Z6760 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z337 7),(R Z5071 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,Z5509,Z1390,Z1390⟩,⟨Z2261,(R Z6220 u108 108),Z2261,Z2261⟩,⟨Z3517,Z6925,Z3517,Z3517⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u1 Z1668 1),Z5638,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2589,Z6414,Z2589,Z2589⟩,⟨Z3725,(R Z7244 u108 108),Z3725,Z3725⟩⟩,⟨⟨Z880,Z5285,Z880,Z880⟩,⟨Z1833,(R Z5775 u117 117),Z1833,Z1833⟩,⟨(R u57 Z2945 57),Z6584,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4231,(R Z7555 u52 52),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4830,(R Z7843 u108 108),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5424,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6058,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3357,Z6817,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),(R Z5091 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5538 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6280 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3563,Z6983,Z3563,Z3563⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5196 u90 90),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1726,(R (R Z5686 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2635 u52 52),Z6450,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3786,(R Z7301 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1867,(R Z5833 u117 117),Z1867,Z1867⟩,⟨(R u121 Z2961 121),Z6626,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4437,(R Z7592 u28 28),Z4437,Z4437⟩⟩⟩,⟨⟨⟨Z161,Z4857,Z161,Z161⟩,⟨(R u57 Z1245 57),(R (R Z5453 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2143 46),Z6124,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3415,(R Z6847 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z481,(R Z5115 u84 84),Z481,Z481⟩,⟨Z1554,(R (R Z5576 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2461,(R Z6322 u80 80),Z2461,Z2461⟩,⟨Z3614,(R Z7049 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z775,Z5225,Z775,Z775⟩,⟨Z1754,Z5715,Z1754,Z1754⟩,⟨Z2695,Z6502,Z2695,Z2695⟩,⟨Z3835,(R Z7436 u80 80),Z3835,Z3835⟩⟩,⟨⟨Z1023,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1023,Z1023⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6668 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R (R Z4587 u63 63) u127 127),(R Z7680 u52 52),(R (R Z4587 u63 63) u127 127),(R (R Z4587 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4897 u63 63) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1359,Z5483,Z1359,Z1359⟩,⟨(R u107 Z2233 107),Z6172,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3472,Z6887,Z3472,Z3472⟩⟩,⟨⟨Z547,(R Z5138 u84 84),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5603,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),(R Z6362 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3651,(R Z7188 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),Z5250,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u43 43),(R (R Z5746 u63 63) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2818 126),(R Z6538 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3995,(R Z7510 u52 52),Z3995,Z3995⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5366 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1960,Z5980,Z1960,Z1960⟩,⟨(R u126 Z3197 126),(R Z6710 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4774,(R Z7721 u52 52),Z4774,Z4774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4780 u117 117),(R Z7732 u52 52),(R u1 Z7 1)⟩,⟨Z1105,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1105,Z1105⟩,⟨(R Z1971 u110 110),(R Z5992 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3204 126),(R Z6727 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z292,(R Z5058 u84 84),Z292,Z292⟩,⟨Z1368,Z5489,Z1368,Z1368⟩,⟨(R (R u107 Z2239 107) u108 108),Z6182,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3491,Z6892,Z3491,Z3491⟩⟩,⟨⟨Z555,(R (R (R Z5147 u63 63) u84 84) u127 127),Z555,Z555⟩,⟨Z1643,Z5611,Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z6376,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R (R Z7200 u52 52) u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z854 65),Z5261,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),Z5762,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2831 56),(R (R Z6554 u28 28) u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R (R Z4127 u84 84) u90 90),Z7517,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z35,Z4806,(R Z7793 u108 108),Z35⟩,⟨Z1127,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1127,Z1127⟩,⟨Z2041,Z6026,Z2041,Z2041⟩,⟨Z3326,(R Z6785 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5076 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1430,(R (R Z5520 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u46 Z2299 46),(R Z6236 u80 80),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3525,(R Z6940 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1695 65),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2599,Z6424,Z2599,Z2599⟩,⟨Z3752,(R (R Z7255 u28 28) u52 52),Z3752,Z3752⟩⟩,⟨⟨Z897,(R (R Z5291 u63 63) u127 127),Z897,Z897⟩,⟨Z1845,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1845,Z1845⟩,⟨(R u121 Z2950 121),Z6600,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7578 u28 28),(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R (R Z4309 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4838,(R (R Z7849 u52 52) u108 108),(R u65 Z67 65)⟩,⟨(R u56 Z1197 56),Z5431,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6080,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3376,Z6831,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),(R Z5100 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,(R Z5547 u117 117),Z1496,Z1496⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6294 u80 80),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3572,(R Z7000 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R Z5202 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,Z5696,Z1736,Z1736⟩,⟨Z2646,Z6468,Z2646,Z2646⟩,⟨Z3805,(R Z7384 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z958,(R Z5319 u90 90),Z958,Z958⟩,⟨Z1879,Z5841,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6638 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4475,(R Z7621 u52 52),Z4475,Z4475⟩⟩⟩,⟨⟨⟨Z182,Z4863,Z182,Z182⟩,⟨(R u121 Z1279 121),(R Z5460 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2154 46),Z6136,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3427,(R Z6867 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z514,(R Z5121 u84 84),Z514,Z514⟩,⟨(R (R Z1578 u23 23) u63 63),Z5587,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2472,(R (R Z6334 u80 80) u108 108),Z2472,Z2472⟩,⟨Z3620,Z7096,Z3620,Z3620⟩⟩,⟨⟨(R Z781 u14 14),(R (R Z5234 u63 63) u127 127),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1759,(R Z5728 u117 117),Z1759,Z1759⟩,⟨(R (R Z2715 u84 84) u120 120),Z6514,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3861,(R (R Z7466 u52 52) u80 80),Z3861,Z3861⟩⟩,⟨⟨(R Z1049 u23 23),(R Z5350 u90 90),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1928,Z5958,Z1928,Z1928⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6682 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4707 u63 63) u127 127),(R Z7692 u28 28),(R (R Z4707 u63 63) u127 127),(R (R Z4707 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4787 u90 90),(R (R Z7750 u28 28) u108 108),(R u1 Z14 1)⟩,⟨Z1112,(R Z5377 u90 90),Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z6000,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3302 126),(R Z6744 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5062 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1373,Z5494,Z1373,Z1373⟩,⟨Z2254,Z6192,Z2254,Z2254⟩,⟨Z3503,Z6896,Z3503,Z3503⟩⟩,⟨⟨Z564,(R Z5152 u84 84),Z564,Z564⟩,⟨(R Z1655 u80 80),(R (R Z5616 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2570,Z6398,Z2570,Z2570⟩,⟨Z3689,Z7216,Z3689,Z3689⟩⟩,⟨⟨Z869,Z5269,Z869,Z869⟩,⟨Z1820,(R (R Z5767 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u56 Z2888 56),(R Z6566 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R Z4165 u84 84),(R (R Z7527 u28 28) u108 108),(R Z4165 u84 84),(R Z4165 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4816,(R Z7821 u52 52),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5408 u90 90) u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u56 Z2049 56),Z6036,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3337,(R Z6796 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5081 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1443 u90 90),Z5525,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2310,Z6252,Z2310,Z2310⟩,⟨Z3531,(R Z6957 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1703 65),Z5661,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6432,Z2608,Z2608⟩,⟨Z3763,(R Z7261 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5297 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1851,Z5821,Z1851,Z1851⟩,⟨(R u121 Z2954 121),Z6610,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4343,Z7583,Z4343,Z4343⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4845 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1202 56),Z5438,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6098,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3384,(R Z6837 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z461 u14 14),(R Z5105 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u126 Z1530 126),Z5561,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6306 u80 80),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3591,(R Z7012 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),Z5209,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1743,Z1743⟩,⟨Z2658,Z6484,Z2658,Z2658⟩,⟨Z3826,(R (R Z7407 u80 80) u108 108),Z3826,Z3826⟩⟩,⟨⟨Z973,(R (R (R Z5326 u63 63) u90 90) u127 127),Z973,Z973⟩,⟨Z1894,(R Z5848 u117 117),Z1894,Z1894⟩,⟨(R u57 Z3022 57),Z6650,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4531,(R Z7629 u108 108),Z4531,Z4531⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4877,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5467,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6148,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3443,(R Z6876 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u87 Z1584 87),Z5593,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z6342 u52 52) u80 80),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3637,Z7121,Z3637,Z3637⟩⟩,⟨⟨Z811,Z5240,Z811,Z811⟩,⟨Z1763,Z5733,Z1763,Z1763⟩,⟨Z2732,Z6524,Z2732,Z2732⟩,⟨Z3866,(R (R Z7488 u52 52) u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u87 Z1060 87),(R Z5355 u90 90),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z1937,Z5966,Z1937,Z1937⟩,⟨Z3119,(R Z6690 u108 108),Z3119,Z3119⟩,⟨(R (R Z4752 u84 84) u90 90),(R Z7696 u28 28),(R (R Z4752 u84 84) u90 90),(R (R Z4752 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4792 u90 90),(R Z7758 u28 28),(R u1 Z18 1)⟩,⟨Z1116,(R Z5390 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1990 7),Z6008,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,Z6753,Z3317,Z3317⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5067 u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1381,(R (R Z5502 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2258,Z6212,Z2258,Z2258⟩,⟨Z3510,Z6900,Z3510,Z3510⟩⟩,⟨⟨Z586,(R Z5165 u84 84),Z586,Z586⟩,⟨Z1659,Z5632,Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z6408,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3712,Z7240,Z3712,Z3712⟩⟩,⟨⟨Z877,(R Z5273 u117 117),Z877,Z877⟩,⟨Z1827,Z5772,Z1827,Z1827⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6576,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨Z4211,(R Z7542 u108 108),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4825 u63 63) u127 127),(R Z7835 u52 52),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5420,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6050,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3352,(R Z6808 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z5534,Z1447,Z1447⟩,⟨(R Z2342 u110 110),Z6268,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3547,Z6976,Z3547,Z3547⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1720,Z5670,Z1720,Z1720⟩,⟨Z2613,(R Z6442 u52 52),Z2613,Z2613⟩,⟨Z3780,(R Z7285 u52 52),Z3780,Z3780⟩⟩,⟨⟨Z917,(R (R Z5302 u63 63) u127 127),Z917,Z917⟩,⟨Z1860,(R (R Z5827 u63 63) u127 127),Z1860,Z1860⟩,⟨(R u121 Z2958 121),Z6620,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4407 u117 117),(R Z7589 u28 28),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4852,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z5447,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z6112 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,(R Z6843 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z473 78),(R Z5110 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5568 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2454,(R Z6316 u80 80),Z2454,Z2454⟩,⟨Z3610,(R Z7038 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),Z5216,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,Z5711,Z1750,Z1750⟩,⟨Z2663,(R Z6494 u28 28),Z2663,Z2663⟩,⟨Z3830,(R Z7422 u80 80),Z3830,Z3830⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5333 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1918 u103 103) u117 117),(R (R Z5856 u63 63) u127 127),(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨(R u121 Z3048 121),(R Z6660 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4559,(R (R Z7650 u28 28) u52 52),Z4559,Z4559⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4887,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,(R (R Z5472 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u107 Z2228 107),(R Z6164 u52 52),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3469,Z6884,Z3469,Z3469⟩⟩,⟨⟨(R u107 Z535 107),(R Z5132 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1614,Z5598,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6352,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,(R Z7150 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z825 1),Z5245,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1787 u43 43),Z5738,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6532,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z3977 u84 84),(R Z7499 u52 52),(R Z3977 u84 84),(R Z3977 u84 84)⟩⟩,⟨⟨Z1079,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1079,Z1079⟩,⟨Z1954,Z5974,Z1954,Z1954⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6700 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R (R (R Z4767 u63 63) u84 84) u127 127),(R Z7708 u108 108),(R (R (R Z4767 u63 63) u84 84) u127 127),(R (R (R Z4767 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4801,(R (R Z7765 u28 28) u108 108),(R u65 Z31 65)⟩,⟨Z1123,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1996 7),(R Z6016 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,Z6773,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,Z5510,Z1391,Z1391⟩,⟨Z2262,Z6224,Z2262,Z2262⟩,⟨Z3519,(R Z6930 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5172 u84 84),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u1 Z1672 1),(R Z5639 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,Z6416,Z2590,Z2590⟩,⟨Z3727,(R Z7246 u52 52),Z3727,Z3727⟩⟩,⟨⟨Z881,Z5286,Z881,Z881⟩,⟨Z1836,Z5777,Z1836,Z1836⟩,⟨(R u57 Z2946 57),(R Z6588 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4239 u117 117),(R (R Z7562 u52 52) u108 108),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4831,(R (R Z7844 u52 52) u108 108),(R u65 Z63 65)⟩,⟨(R u87 Z1177 87),Z5425,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨Z3359,Z6823,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R Z5092 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5541 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6284,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3564,Z6986,Z3564,Z3564⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z5197 u90 90),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1729,Z5687,Z1729,Z1729⟩,⟨(R Z2637 u52 52),Z6452,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3787,Z7309,Z3787,Z3787⟩⟩,⟨⟨Z941,(R (R Z5312 u63 63) u127 127),Z941,Z941⟩,⟨(R Z1868 u108 108),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2962 121),Z6628,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4453 u117 117),(R (R Z7593 u28 28) u108 108),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4858 u63 63) u127 127),Z162,Z162⟩,⟨(R u57 Z1248 57),Z5456,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z6126,Z2145,Z2145⟩,⟨Z3417,Z6856,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z484 78),(R Z5116 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1556,(R Z5577 u117 117),Z1556,Z1556⟩,⟨Z2463,(R Z6324 u80 80),Z2463,Z2463⟩,⟨Z3615,(R Z7051 u52 52),Z3615,Z3615⟩⟩,⟨⟨Z777,Z5227,Z777,Z777⟩,⟨Z1755,(R (R Z5716 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2700,Z6504,Z2700,Z2700⟩,⟨Z3854,(R (R Z7442 u52 52) u80 80),Z3854,Z3854⟩⟩,⟨⟨Z1032,(R Z5341 u90 90),Z1032,Z1032⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5868 u63 63) u127 127),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3071,Z6670,Z3071,Z3071⟩,⟨(R Z4635 u117 117),(R (R Z7683 u52 52) u108 108),(R Z4635 u117 117),(R Z4635 u117 117)⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4899 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1360,(R Z5484 u117 117),Z1360,Z1360⟩,⟨(R u107 Z2234 107),(R Z6174 u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3473,Z6888,Z3473,Z3473⟩⟩,⟨⟨Z548,(R Z5140 u84 84),Z548,Z548⟩,⟨Z1634,(R Z5604 u117 117),Z1634,Z1634⟩,⟨(R u57 Z2518 57),(R Z6364 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3654,(R Z7191 u80 80),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z845 65),Z5251,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),(R Z5748 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6542 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3999,(R Z7512 u28 28),Z3999,Z3999⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5367 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1962,Z5984,Z1962,Z1962⟩,⟨(R u126 Z3199 126),(R Z6712 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4776,(R Z7723 u108 108),Z4776,Z4776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36486 ok36486)
